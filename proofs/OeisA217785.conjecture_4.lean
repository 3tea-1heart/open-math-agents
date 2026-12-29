import FormalConjectures.OEIS.«217785»
import Mathlib

/-!
# Sun's fourth conjecture on the derivative of a geometric sum

For positive n write S_n = 1 + 2X + ... + (n+1)X^n. We prove that S_n has
no irreducible reduction modulo a prime precisely when n = 8k(k+1), k > 0.
In every other case there are infinitely many primes of irreducible reduction.

The final statements are SunSolved.conjecture_four and SunSolved.infinite_iff.
The proof below is organized around the Galois action on the reciprocal roots,
which satisfy x^(n+2) = (n+2)x - (n+1).

* Prime ideals and cycles. We pass from a transitive cyclic subgroup of the
  Galois group to infinitely many primes by counting prime ideals.
* Inertia. The Newton polygon at 1 produces large orbits and determines their
  lengths. Other residues constrain possible block systems.
* Rational irreducibility. The product across a cut in the roots is bounded
  above by the local counts and below by a Vandermonde estimate. The trace
  bounds the product of relevant primes. Only a finite sieve remains.
* Cycles for prime n+1. We use inertia and small supports in place of an
  assumption about the classification of permutation groups. The last cases
  have n+2 divisible by 8 and supported at 2 and 3. In these cases a labeling
  by roots of unity controls a power or a commutator of inertia elements.

Credits: the forward implication adapts the proof by ppleskov in #26624.
The full-cycle reduction and the resultant identities draw on earlier
open-math-agents work, including that of MrSeizy. The rational irreducibility
argument is based on the mathematical proof by TheSil in mse_3218248,
proof.tex at 33580502795daaa3a29e382db60e3093c2c64bf0. The local estimates,
determinant comparison and finite check are formalized here separately.
-/

/- SunPowers -/
section
namespace SunBasic
open Finset Polynomial OeisA217785

private theorem closed_form {R : Type*} [CommRing R] (n : ℕ) :
    (1-X)^2 * (∑ k ∈ range (n+1), C ((k+1 : ℕ) : R) * X^k) =
      1 - C ((n+2 : ℕ) : R) * X^(n+1) + C ((n+1 : ℕ) : R) * X^(n+2) := by
  induction n with
  | zero =>
    simp [pow_succ, C_ofNat]
    ring
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add,
      map_one, map_ofNat, pow_succ]
    ring

private theorem rational_form (n : ℕ) :
    (OeisA217785.polyS n).map (Int.castRingHom ℚ) =
    ∑ k ∈ range (n+1), C ((k+1 : ℕ) : ℚ) * X^k := by
  simp [OeisA217785.polyS, Polynomial.map_sum]

private theorem top_coefficient (n : ℕ) : (OeisA217785.polyS n).coeff n = (n+1 : ℤ) := by
  rw [OeisA217785.polyS, Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp
  · intro b _ hb
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [Ne.symm hb]
  · intro hn
    exact (hn (mem_range.mpr n.lt_succ_self)).elim

private theorem exact_degree (n : ℕ) : (OeisA217785.polyS n).natDegree = n := by
  apply le_antisymm
  · rw [OeisA217785.polyS]
    exact natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [top_coefficient]
    positivity

private theorem nonzero_at_zero (n : ℕ) :
    aeval (0 : ℂ) ((OeisA217785.polyS n).map (Int.castRingHom ℚ)) ≠ 0 := by
  rw [rational_form, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [zero_pow hb]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

private theorem nonzero_at_one (n : ℕ) :
    aeval (1 : ℂ) ((OeisA217785.polyS n).map (Int.castRingHom ℚ)) ≠ 0 := by
  rw [rational_form, map_sum]
  simp only [map_mul, aeval_C, map_pow, aeval_X, one_pow, mul_one]
  have h : 0 < ∑ k ∈ range (n+1), (k+1 : ℕ) := by
    exact Finset.sum_pos (fun k _ => Nat.succ_pos k) ⟨0,mem_range.mpr (by omega)⟩
  exact_mod_cast h.ne'

private theorem separable (n : ℕ) : ((OeisA217785.polyS n).map (Int.castRingHom ℚ)).Separable := by
  let p := (OeisA217785.polyS n).map (Int.castRingHom ℚ)
  have h := closed_form (R := ℚ) n
  rw [← rational_form] at h
  change (1-X)^2*p = 1-C ((n+2 : ℕ) : ℚ)*X^(n+1)+C ((n+1 : ℕ):ℚ)*X^(n+2) at h
  have hd : derivative ((1-X)^2*p) =
      C ((n+1 : ℕ) : ℚ) * C ((n+2 : ℕ) : ℚ) * X^n * (X-1) := by
    rw [h, derivative_add, derivative_sub, derivative_one, derivative_C_mul, derivative_C_mul,
      derivative_X_pow_succ, show n+2 = (n+1)+1 by omega, derivative_X_pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, pow_succ]
    ring
  rw [Polynomial.separable_def]
  change IsCoprime p (derivative p)
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ p (derivative p)).mpr
  intro z
  by_contra! hz
  have hzP : aeval z p = 0 := hz.1
  have hzD : aeval z (derivative p) = 0 := hz.2
  have he := congrArg (fun f : ℚ[X] => aeval z f) hd
  rw [derivative_mul] at he
  simp only [map_add, map_mul, hzP, hzD, mul_zero, add_zero,
    aeval_C, map_pow, aeval_X, map_sub, map_one] at he
  have hn1 : algebraMap ℚ ℂ ((n+1 : ℕ) : ℚ) ≠ 0 := by
    simpa only [map_zero] using (algebraMap ℚ ℂ).injective.ne (show ((n+1 : ℕ) : ℚ) ≠ 0 by positivity)
  have hn2 : algebraMap ℚ ℂ ((n+2 : ℕ) : ℚ) ≠ 0 := by
    simpa only [map_zero] using (algebraMap ℚ ℂ).injective.ne (show ((n+2 : ℕ) : ℚ) ≠ 0 by positivity)
  rcases (mul_eq_zero.mp he.symm) with hpow | hOne
  · have hzn : z^n = 0 := (mul_eq_zero.mp hpow).resolve_left (mul_ne_zero hn1 hn2)
    have hz0 : z = 0 := eq_zero_of_pow_eq_zero hzn
    exact nonzero_at_zero n (hz0 ▸ hzP)
  · exact nonzero_at_one n (sub_eq_zero.mp hOne ▸ hzP)
end SunBasic
namespace SunPrimeIdeal
open IsDedekindDomain NumberField Filter
open scoped nonZeroDivisors Topology
variable (K : Type) [Field K] [NumberField K]

private abbrev Ideals := (Ideal (𝓞 K))⁰

private abbrev Places := HeightOneSpectrum (𝓞 K)

private lemma norm_pos (I : Ideals K) : 0 < I.val.absNorm :=
  Nat.pos_of_ne_zero (fun h => (nonZeroDivisors.ne_zero I.prop) (Ideal.absNorm_eq_zero_iff.mp h))

theorem not_summable_ideals : ¬ Summable (fun I : Ideals K => (I.val.absNorm : ℝ)⁻¹) := by
  classical
  intro hs
  let f (n : ℕ) (I : Ideals K) : ℝ := if I.val.absNorm ≤ n then (n : ℝ)⁻¹ else 0
  have ht : Tendsto (fun n : ℕ => ∑' I, f n I) atTop (𝓝 0) := by
    have ht := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun _ : Ideals K => (0 : ℝ))
      (f := f) hs (fun I => ?_) (Eventually.of_forall fun n I => ?_)
    · simpa using ht
    · apply Tendsto.congr' _ (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop I.val.absNorm] with n hn
      simp [f, hn]
    · dsimp [f]
      split
      next h => simpa using inv_anti₀ (by exact_mod_cast norm_pos K I) (by exact_mod_cast h)
      next => simp
  have he (n : ℕ) :
      (∑' I, f n I) = (Nat.card {I : Ideals K // I.val.absNorm ≤ (n : ℝ)} : ℝ) / n := by
    let T := (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) n).toFinset
    rw [tsum_eq_sum (s := T) (fun I hI => ?_)]
    · have he : (∑ I ∈ T, f n I) = T.card * (n : ℝ)⁻¹ := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun I hI => if_pos (by simpa [T] using hI)
      rw [he, div_eq_mul_inv]
      congr 2
      simp only [Nat.cast_le]
      exact (Set.ncard_eq_toFinset_card _ _).symm
    · exact if_neg (by simpa [T] using hI)
  have hlim := (NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop
  have heq := tendsto_nhds_unique ht (hlim.congr fun n => (he n).symm)
  exact (dedekindZeta_residue_ne_zero K) heq.symm

lemma prime_norm_gt_one (P : Places K) : 1 < P.asIdeal.absNorm := by
  have h0 := (Ideal.absNorm_eq_zero_iff (I := P.asIdeal)).not.mpr P.ne_bot
  have h1 := (Ideal.absNorm_eq_one_iff (I := P.asIdeal)).not.mpr P.isPrime.ne_top
  omega

lemma encode (I : Ideals K) : ∃ S : Finset (Places K × ℕ),
    ∏ z ∈ S, z.1.asIdeal^(z.2+1) = I.val := by
  classical
  let m := UniqueFactorizationMonoid.normalizedFactors I.val
  let D := m.toFinset
  have hm (P : D) : Prime P.val :=
    UniqueFactorizationMonoid.prime_of_normalized_factor _ (Multiset.mem_toFinset.mp P.prop)
  let c (P : D) : Places K × ℕ :=
    (⟨P.val, Ideal.isPrime_of_prime (hm P), (hm P).ne_zero⟩, m.count P.val - 1)
  refine ⟨D.attach.image c, ?_⟩
  rw [Finset.prod_image (by intro P _ Q _ he; exact Subtype.ext (congrArg (fun z : Places K × ℕ => z.1.asIdeal) he))]
  have he (P : D) : (c P).1.asIdeal^((c P).2+1) = P.val^(m.count P.val) := by
    change P.val^(m.count P.val - 1 + 1) = _
    rw [Nat.sub_add_cancel (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp P.prop))]
  simp_rw [he, Finset.prod_attach D (fun P => P ^ m.count P)]
  rw [← Finset.prod_multiset_count]
  exact Ideal.prod_normalizedFactors_eq_self (nonZeroDivisors.ne_zero I.prop)

lemma power_summability {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hhalf : ∀ i, w i ≤ 1/2) (hs : Summable w) :
    Summable (fun z : ι × ℕ => w z.1 ^ (z.2+1)) := by
  have hgeo (i : ι) : HasSum (fun j : ℕ => w i ^ j) (1-w i)⁻¹ :=
    hasSum_geometric_of_lt_one (hw i) (lt_of_le_of_lt (hhalf i) (by norm_num))
  apply (summable_prod_of_nonneg (fun z => pow_nonneg (hw z.1) _)).mpr
  constructor
  · intro i
    simpa only [pow_succ] using (hgeo i).summable.mul_right (w i)
  · apply (hs.mul_left 2).of_nonneg_of_le (fun i => tsum_nonneg (fun j => pow_nonneg (hw i) _))
    intro i
    change (∑' j : ℕ, w i ^ (j+1)) ≤ 2 * w i
    simp only [pow_succ, ((hgeo i).mul_right (w i)).tsum_eq]
    have hh : (1-w i)⁻¹ ≤ 2 := by
      have h : (1/2 : ℝ) ≤ 1-w i := by linarith [hhalf i]
      simpa using inv_anti₀ (by norm_num : (0:ℝ) < 1/2) h
    exact mul_le_mul_of_nonneg_right hh (hw i)

theorem not_summable_primes : ¬ Summable (fun P : Places K => (P.asIdeal.absNorm : ℝ)⁻¹) := by
  classical
  intro hs
  let w (P : Places K) := (P.asIdeal.absNorm : ℝ)⁻¹
  let v (z : Places K × ℕ) := w z.1 ^ (z.2+1)
  have hw (P) : 0 ≤ w P := by dsimp [w]; positivity
  have hhalf (P) : w P ≤ 1/2 := by
    have h : (2 : ℝ) ≤ P.asIdeal.absNorm := by exact_mod_cast (show 2 ≤ P.asIdeal.absNorm from prime_norm_gt_one K P)
    dsimp [w]; rw [one_div]; exact inv_anti₀ (by norm_num) h
  have hv : Summable v := power_summability w hw hhalf hs
  choose code hcode using encode K
  have hinj : Function.Injective code := fun I J he => Subtype.ext
    ((hcode I).symm.trans ((congrArg (fun S : Finset (Places K × ℕ) => ∏ z ∈ S, z.1.asIdeal^(z.2+1)) he).trans (hcode J)))
  have hprod : Summable (fun S : Finset (Places K × ℕ) => ∏ z ∈ S, v z) :=
    summable_finsetProd_of_summable_nonneg (fun z => pow_nonneg (hw z.1) _) hv
  apply not_summable_ideals K
  apply (hprod.comp_injective hinj).congr
  intro I
  change (∏ z ∈ code I, w z.1 ^ (z.2+1)) = _
  rw [← hcode I, map_prod]
  simp [w, map_pow, Finset.prod_inv_distrib, inv_pow]
end SunPrimeIdeal
namespace SunDegreeOne
open NumberField

private noncomputable def rationalPrime {K : Type} [Field K] [NumberField K] (P : Ideal (𝓞 K)) :=
  (P.under ℤ).absNorm

private theorem square_le_norm {K : Type} [Field K] [NumberField K] (P : Ideal (𝓞 K))
    [P.IsMaximal] (hn : ¬ P.absNorm.Prime) :
    (rationalPrime P).Prime ∧ (rationalPrime P)^2 ≤ P.absNorm := by
  let q := rationalPrime P
  let : NeZero P := ⟨Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
  have hq : q.Prime := Nat.absNorm_under_prime P
  let : P.LiesOver (Ideal.span {(q : ℤ)}) := Int.liesOver_span_absNorm P
  have he : q^(P.inertiaDeg ℤ) = P.absNorm := Ideal.pow_inertiaDeg q P
  have hepos := Ideal.inertiaDeg_pos P ℤ
  have htwo : 2 ≤ P.inertiaDeg ℤ := by
    by_contra! h
    have h1 : P.inertiaDeg ℤ = 1 := by omega
    exact hn (by simpa [← he, h1] using hq)
  exact ⟨hq, he ▸ Nat.pow_le_pow_right hq.pos htwo⟩

private theorem fiber_bound {K : Type} [Field K] [NumberField K] (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ P ∈ T, P.IsMaximal) (q : ℕ) (hq : q.Prime) :
    (T.filter (fun P => rationalPrime P = q)).card ≤ Module.finrank ℚ K := by
  classical
  let B : Ideal ℤ := Ideal.span {(q : ℤ)}
  let : Fact q.Prime := ⟨hq⟩
  have hB : B ≠ ⊥ := by simpa [B] using hq.ne_zero
  apply le_trans (Finset.card_le_card (t := IsDedekindDomain.primesOverFinset B (𝓞 K)) ?_)
  · rw [← NumberField.RingOfIntegers.rank, ← Ideal.sum_ramification_inertia_eq_finrank B (𝓞 K)]
    have hc : (IsDedekindDomain.primesOverFinset B (𝓞 K)).card = Fintype.card (B.primesOver (𝓞 K)) := by
      rw [← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hB, Set.fintypeCard_eq_ncard]
    rw [hc, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun P _ => Nat.mul_pos (Ideal.ramificationIdx_pos P.val ℤ) (Ideal.inertiaDeg_pos P.val ℤ)
  · intro P hP
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp hP
    let : P.IsMaximal := hT P ht
    apply (IsDedekindDomain.mem_primesOverFinset_iff hB _).mpr
    refine ⟨inferInstance, ?_⟩
    change P.LiesOver (Ideal.span {(q : ℤ)})
    rw [← he]
    exact Int.liesOver_span_absNorm P

private theorem summable_of_majorant (K : Type) [Field K] [NumberField K]
    (w : Ideal (𝓞 K) → ℝ) (v : ℕ → ℝ) (hw : ∀ P, 0 ≤ w P)
    (hv : ∀ q, 0 ≤ v q) (hs : Summable v)
    (major : ∀ (P : Ideal (𝓞 K)) [P.IsMaximal], w P ≤ v (rationalPrime P)) :
    Summable (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => w P.asIdeal) := by
  classical
  let D : ℝ := Module.finrank ℚ K
  apply summable_of_sum_le (c := D * ∑' q, v q) (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => hw P.asIdeal)
  intro U
  let T := U.image IsDedekindDomain.HeightOneSpectrum.asIdeal
  have hT (P) (hP : P ∈ T) : P.IsMaximal := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hP
    infer_instance
  have him : ∑ P ∈ U, w P.asIdeal = ∑ P ∈ T, w P := by
    rw [Finset.sum_image IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn]
  change ∑ P ∈ U, w P.asIdeal ≤ _
  rw [him]
  let qs := T.image rationalPrime
  calc
    ∑ P ∈ T, w P = ∑ q ∈ qs, ∑ P ∈ T with rationalPrime P = q, w P :=
      (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem rationalPrime) w).symm
    _ ≤ ∑ q ∈ qs, D * v q := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hq
      let : P.IsMaximal := hT P hP
      let : NeZero P := ⟨Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
      let q := rationalPrime P
      let F := T.filter (fun J => rationalPrime J = q)
      calc
        ∑ J ∈ F, w J ≤ ∑ _J ∈ F, v q := by
          apply Finset.sum_le_sum
          intro J hJ
          obtain ⟨hj, he⟩ := Finset.mem_filter.mp hJ
          let : J.IsMaximal := hT J hj
          exact he ▸ major J
        _ = (F.card : ℝ) * v q := by simp
        _ ≤ D * v q := by
          apply mul_le_mul_of_nonneg_right _ (hv q)
          dsimp only [D, F]
          exact_mod_cast fiber_bound T hT q (Nat.absNorm_under_prime P)
    _ = D * ∑ q ∈ qs, v q := (Finset.mul_sum ..).symm
    _ ≤ D * ∑' q, v q := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
      exact hs.sum_le_tsum qs (fun q _ => hv q)

theorem summable_norm_rpow (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (P.asIdeal.absNorm : ℝ)^(-s)) := by
  apply summable_of_majorant K (fun P => (P.absNorm : ℝ)^(-s)) (fun q => (q : ℝ)^(-s))
    (by intro P; positivity) (by intro q; positivity) (Real.summable_nat_rpow.mpr (by linarith))
  intro P hP
  let q := rationalPrime P
  let : NeZero P := ⟨Ideal.IsMaximal.ne_bot_of_isIntegral_int P⟩
  have hq : q.Prime := Nat.absNorm_under_prime P
  let : P.LiesOver (Ideal.span {(q : ℤ)}) := Int.liesOver_span_absNorm P
  have he := Ideal.pow_inertiaDeg q P
  have hd : q ∣ P.absNorm := he ▸ dvd_pow_self q (Ideal.inertiaDeg_pos P ℤ).ne'
  apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hq.pos) _ (by linarith)
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (NeZero.ne P))) hd

theorem composite_bound : ∀ (K : Type) [Field K] [NumberField K], ∃ C : ℝ,
    ∀ T : Finset (Ideal (𝓞 K)), (∀ P ∈ T, P.IsMaximal ∧ ¬ P.absNorm.Prime) →
      ∑ P ∈ T, (P.absNorm : ℝ)⁻¹ ≤ C := by
  intro K _ _
  classical
  let D : ℝ := Module.finrank ℚ K
  let v (n : ℕ) := ((n : ℝ)^2)⁻¹
  have hs : Summable v := Real.summable_nat_pow_inv.mpr (by decide)
  refine ⟨D * ∑' n, v n, fun T hT => ?_⟩
  let w (P : Ideal (𝓞 K)) := (P.absNorm : ℝ)⁻¹
  let qs := T.image rationalPrime
  have hi (P) (hP : P ∈ T) : (rationalPrime P).Prime ∧ (rationalPrime P)^2 ≤ P.absNorm := by
    let : P.IsMaximal := (hT P hP).1
    exact square_le_norm P (hT P hP).2
  calc
    ∑ P ∈ T, w P = ∑ q ∈ qs, ∑ P ∈ T with rationalPrime P = q, w P :=
      (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem rationalPrime) w).symm
    _ ≤ ∑ q ∈ qs, D * v q := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hq
      let q := rationalPrime P
      have hqp : q.Prime := (hi P hP).1
      let F := T.filter (fun J => rationalPrime J = q)
      calc
        ∑ J ∈ F, w J ≤ ∑ _J ∈ F, v q := by
          apply Finset.sum_le_sum
          intro J hJ
          obtain ⟨hj, he⟩ := Finset.mem_filter.mp hJ
          have hle : q^2 ≤ J.absNorm := he ▸ (hi J hj).2
          apply inv_anti₀ (by exact_mod_cast pow_pos hqp.pos 2)
          exact_mod_cast hle
        _ = (F.card : ℝ) * v q := by simp
        _ ≤ D * v q := by
          apply mul_le_mul_of_nonneg_right _ (by dsimp [v]; positivity)
          dsimp only [D, F]
          exact_mod_cast fiber_bound T (fun J h => (hT J h).1) q hqp
    _ = D * ∑ q ∈ qs, v q := (Finset.mul_sum ..).symm
    _ ≤ D * ∑' n, v n := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
      exact hs.sum_le_tsum qs (fun _ _ => by dsimp [v]; positivity)
end SunDegreeOne
namespace SunIdealZeta
open IsDedekindDomain NumberField Filter
open scoped nonZeroDivisors Topology
variable (K : Type) [Field K] [NumberField K]

private abbrev Ideals := (Ideal (𝓞 K))⁰

private abbrev Places := HeightOneSpectrum (𝓞 K)

noncomputable def idealSum (s : ℝ) := ∑' I : Ideals K, (I.val.absNorm : ℝ)^(-s)

noncomputable def primeSum (s : ℝ) := ∑' P : Places K, (P.asIdeal.absNorm : ℝ)^(-s)
open SunPrimeIdeal (prime_norm_gt_one encode power_summability)

private lemma half_bound {s : ℝ} (hs : 1 ≤ s) (P : Places K) : (P.asIdeal.absNorm : ℝ)^(-s) ≤ 1/2 := by
  have hn : (2 : ℝ) ≤ P.asIdeal.absNorm := by exact_mod_cast prime_norm_gt_one K P
  calc
    _ ≤ (P.asIdeal.absNorm : ℝ)^(-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)
    _ ≤ 1/2 := by rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hn

private lemma factor_weights (S : Finset (Places K × ℕ)) (s : ℝ) :
    (∏ z ∈ S, ((z.1.asIdeal.absNorm : ℝ)^(-s))^(z.2+1)) =
    (((∏ z ∈ S, z.1.asIdeal^(z.2+1)).absNorm : ℕ) : ℝ)^(-s) := by
  rw [map_prod, Nat.cast_prod, ← Real.finsetProd_rpow _ _ (by intros; positivity)]
  apply Finset.prod_congr rfl
  intro z _
  rw [map_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity)]
  rw [mul_comm]

private lemma sum_finset_products_le {ι : Type} (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (h : Summable v) :
    (∑' S : Finset ι, ∏ z ∈ S, v z) ≤ Real.exp (∑' z, v z) := by
  classical
  apply Real.tsum_le_of_sum_le (fun S => Finset.prod_nonneg (fun i _ => hv i))
  intro T
  calc
    _ ≤ ∑ S ∈ (T.biUnion id).powerset, ∏ z ∈ S, v z :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => Finset.mem_powerset.mpr
        (Finset.subset_biUnion_of_mem id hS)) (fun S _ _ => Finset.prod_nonneg fun i _ => hv i)
    _ = ∏ i ∈ T.biUnion id, (1 + v i) := (Finset.prod_one_add _).symm
    _ ≤ _ := (Real.prod_one_add_le_exp_sum _ hv).trans
      (Real.exp_le_exp.mpr (h.sum_le_tsum _ (fun i _ => hv i)))

private lemma ideal_majorant {s : ℝ} (hs : 1 < s) :
    Summable (fun I : Ideals K => (I.val.absNorm : ℝ)^(-s)) ∧
    idealSum K s ≤ Real.exp (∑' z : Places K × ℕ, ((z.1.asIdeal.absNorm : ℝ)^(-s))^(z.2+1)) := by
  let w (P : Places K) := (P.asIdeal.absNorm : ℝ)^(-s)
  let v (z : Places K × ℕ) := w z.1 ^ (z.2+1)
  have hw (P) : 0 ≤ w P := by dsimp [w]; positivity
  have hv (z) : 0 ≤ v z := pow_nonneg (hw _) _
  have hs' := power_summability w hw (half_bound K hs.le) (SunDegreeOne.summable_norm_rpow K hs)
  have hf := summable_finsetProd_of_summable_nonneg hv hs'
  choose code hcode using encode K
  have hi : Function.Injective code := fun I J he => Subtype.ext
    ((hcode I).symm.trans ((congrArg (fun S : Finset (Places K × ℕ) => ∏ z ∈ S, z.1.asIdeal^(z.2+1)) he).trans (hcode J)))
  have he (I) : (∏ z ∈ code I, v z) = (I.val.absNorm : ℝ)^(-s) := by
    rw [← hcode I]; exact factor_weights K _ s
  have ha := (hf.comp_injective hi).congr he
  refine ⟨ha, le_trans ?_ (sum_finset_products_le v hv hs')⟩
  exact Summable.tsum_le_tsum_of_inj (g := fun S : Finset (Places K × ℕ) => ∏ i ∈ S, v i) code hi
    (fun S _ => Finset.prod_nonneg fun i _ => hv i) (fun I => (he I).ge) ha hf

private noncomputable def squarefreeIdeal (S : Finset (Places K)) : Ideals K :=
  ⟨∏ P ∈ S, P.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun P _ => P.ne_bot)⟩

private lemma squarefree_injective : Function.Injective (squarefreeIdeal K) := by
  have hd (S : Finset (Places K)) (P : Places K) : P.asIdeal ∣ (squarefreeIdeal K S).val ↔ P ∈ S := by
    constructor
    · intro h
      obtain ⟨Q, hQ, hd⟩ := (P.prime.dvd_finsetProd_iff _).mp h
      have he := P.prime.associated_of_dvd Q.prime hd
      rw [associated_eq_eq] at he
      exact (HeightOneSpectrum.asIdeal_injective he) ▸ hQ
    · exact Finset.dvd_prod_of_mem _
  intro S T he
  ext P
  rw [← hd, ← hd, he]

private lemma squarefree_bound {s : ℝ} (hs : 1 < s) (T : Finset (Places K)) :
    ∏ P ∈ T, (1 + (P.asIdeal.absNorm : ℝ)^(-s)) ≤ idealSum K s := by
  classical
  rw [Finset.prod_one_add]
  let w (I : Ideals K) := (I.val.absNorm : ℝ)^(-s)
  have hw (S : Finset (Places K)) :
      (∏ P ∈ S, (P.asIdeal.absNorm : ℝ)^(-s)) = w (squarefreeIdeal K S) := by
    dsimp [w, squarefreeIdeal]
    rw [map_prod, Nat.cast_prod]
    exact Real.finsetProd_rpow _ _ (by intros; positivity) _
  simp_rw [hw]
  rw [← Finset.sum_image (squarefree_injective K).injOn]
  exact (ideal_majorant K hs).1.sum_le_tsum _ (by intros; dsimp [w]; positivity)

private lemma square_bound {s : ℝ} (hs : 1 ≤ s) (P : Places K) :
    ((P.asIdeal.absNorm : ℝ)^(-s))^2 ≤ (P.asIdeal.absNorm : ℝ)^(-(2:ℝ)) := by
  rw [← Real.rpow_mul_natCast (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (prime_norm_gt_one K P).le
  · push_cast; linarith

private lemma ideal_pos {s : ℝ} (hs : 1 < s) : 0 < idealSum K s :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (by simpa using squarefree_bound K hs ∅)

theorem primeSum_le_log_add {s : ℝ} (hs : 1 < s) :
    primeSum K s ≤ Real.log (idealSum K s) + primeSum K 2 := by
  apply (SunDegreeOne.summable_norm_rpow K hs).tsum_le_of_sum_le
  intro T
  let w (P : Places K) := (P.asIdeal.absNorm : ℝ)^(-s)
  have hw (P) : 0 ≤ w P := by dsimp [w]; positivity
  have ht (P) : w P ≤ Real.log (1+w P) + (P.asIdeal.absNorm : ℝ)^(-(2:ℝ)) := by
    have hl := Real.le_log_one_add_of_nonneg (hw P)
    have hq : w P - (w P)^2 ≤ 2*w P/(w P+2) := by
      apply (le_div_iff₀ (by linarith [hw P])).mpr
      nlinarith [sq_nonneg (w P), pow_nonneg (hw P) 3]
    linarith [square_bound K hs.le P]
  have hlog := Real.log_le_log (Finset.prod_pos (f := fun P => 1 + w P) (fun P _ => by linarith [hw P]))
    (squarefree_bound K hs T)
  rw [Real.log_prod (fun P _ => by linarith [hw P])] at hlog
  have hsum := Finset.sum_le_sum (s := T) (fun P _ => ht P)
  rw [Finset.sum_add_distrib] at hsum
  have hsq := (SunDegreeOne.summable_norm_rpow K (by norm_num : (1:ℝ) < 2)).sum_le_tsum T (by intros; positivity)
  exact hsum.trans (add_le_add hlog hsq)

theorem log_le_primeSum_add {s : ℝ} (hs : 1 < s) :
    Real.log (idealSum K s) ≤ primeSum K s + 2 * primeSum K 2 := by
  let w (P : Places K) := (P.asIdeal.absNorm : ℝ)^(-s)
  have hw (P) : 0 ≤ w P := by dsimp [w]; positivity
  have half := half_bound K hs.le
  have hpower := power_summability w hw half (SunDegreeOne.summable_norm_rpow K hs)
  have hh := Real.log_le_log (ideal_pos K hs) (ideal_majorant K hs).2
  rw [Real.log_exp, hpower.tsum_prod] at hh
  apply hh.trans
  have hsq := SunDegreeOne.summable_norm_rpow K (by norm_num : (1:ℝ) < 2)
  have hmajor := (SunDegreeOne.summable_norm_rpow K hs).add (hsq.mul_left 2)
  change _ ≤ (∑' P, w P) + 2 * (∑' P : Places K, (P.asIdeal.absNorm : ℝ)^(-(2:ℝ)))
  rw [← tsum_mul_left, ← Summable.tsum_add (SunDegreeOne.summable_norm_rpow K hs) (hsq.mul_left 2)]
  apply hpower.prod.tsum_le_tsum _ hmajor
  intro P
  have hp : w P ≤ 1/2 := half P
  have hgeo := (hasSum_geometric_of_lt_one (hw P) (lt_of_le_of_lt hp (by norm_num : (1:ℝ)/2 < 1))).mul_right (w P)
  change (∑' n : ℕ, w P ^ (n+1)) ≤ _
  simp only [pow_succ, hgeo.tsum_eq]
  have hadd : (1-w P)⁻¹*w P ≤ w P + 2*(w P)^2 := by
    rw [← div_eq_inv_mul, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg (w P)) (show 0 ≤ 1-2*w P by linarith)]
  exact hadd.trans (by gcongr; exact square_bound K hs.le P)

theorem ofReal_idealSum {s : ℝ} (hs : 1 < s) :
    (idealSum K s : ℂ) = NumberField.dedekindZeta K s := by
  classical
  let ν (I : Ideals K) := I.val.absNorm
  let w (I : Ideals K) := (ν I : ℝ)^(-s)
  have hgroup := ((ideal_majorant K hs).1.hasSum.tsum_fiberwise ν).tsum_eq
  change (∑' n, ∑' I : ν ⁻¹' {n}, w I.val) = idealSum K s at hgroup
  rw [← hgroup, Complex.ofReal_tsum]
  unfold NumberField.dedekindZeta LSeries
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    have : IsEmpty (ν ⁻¹' {0}) := ⟨fun I =>
      (nonZeroDivisors.ne_zero I.val.prop) (Ideal.absNorm_eq_zero_iff.mp I.prop)⟩
    simp
  · let e : (ν ⁻¹' {n}) ≃ {P : Ideal (𝓞 K) // P.absNorm = n} :=
      { toFun := fun I => ⟨I.val.val, I.prop⟩
        invFun := fun P => ⟨⟨P.val, mem_nonZeroDivisors_iff_ne_zero.mpr (fun h =>
          hn (P.prop ▸ (by rw [h, map_zero] : P.val.absNorm = 0)))⟩, P.prop⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have he (I : ν ⁻¹' {n}) : w I.val = (n : ℝ)^(-s) := by
      change (ν I.val : ℝ)^(-s) = _
      rw [show ν I.val = n from I.prop]
    simp_rw [he]
    rw [tsum_const, nsmul_eq_mul, Nat.card_congr e, LSeries.term_of_ne_zero hn,
      Real.rpow_neg (Nat.cast_nonneg _), Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_cpow (Nat.cast_nonneg _), div_eq_mul_inv]
    push_cast
    rfl

theorem tendsto_log_idealSum_add_log :
    Tendsto (fun s : ℝ => Real.log (idealSum K s) + Real.log (s-1)) (𝓝[>] 1)
      (𝓝 (Real.log (NumberField.dedekindZeta_residue K))) := by
  have hc := Complex.continuous_re.continuousAt.tendsto.comp
    (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  have ha : Tendsto (fun s : ℝ => (s-1)*idealSum K s) (𝓝[>] 1)
      (𝓝 (NumberField.dedekindZeta_residue K)) := by
    apply hc.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    change ((s-1 : ℂ) * NumberField.dedekindZeta K s).re = _
    rw [← ofReal_idealSum K hs]
    simp
  apply (ha.log (NumberField.dedekindZeta_residue_ne_zero K)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.log_mul (sub_pos.mpr hs).ne' (ideal_pos K hs).ne', add_comm]

theorem bounded_primeSum_add_log :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, |primeSum K s + Real.log (s-1)| ≤ C := by
  let r := Real.log (NumberField.dedekindZeta_residue K)
  have hl := tendsto_log_idealSum_add_log K
  have hu := hl.eventually_lt_const (show Real.log (NumberField.dedekindZeta_residue K) < r+1 by dsimp [r]; linarith)
  have hd := hl.eventually_const_lt (show r-1 < Real.log (NumberField.dedekindZeta_residue K) by dsimp [r]; linarith)
  refine ⟨|r|+1+2*primeSum K 2, ?_⟩
  filter_upwards [hu, hd, self_mem_nhdsWithin] with s hu hd hs
  apply abs_le.mpr
  have h₁ := primeSum_le_log_add K hs
  have h₂ := log_le_primeSum_add K hs
  have hp : 0 ≤ primeSum K 2 := tsum_nonneg (by intro P; positivity)
  exact ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩
end SunIdealZeta
namespace SunPrimeDensity
open NumberField IsDedekindDomain Filter Set
open scoped Topology
variable (K : Type) [Field K] [NumberField K]

private abbrev Places := HeightOneSpectrum (𝓞 K)

private theorem norm_pos (P : Places K) : 0 < (P.asIdeal.absNorm : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot)

theorem tendsto_primeIdealZetaSum_atTop :
    Tendsto (fun s => (univ : Set (Places K)).primeIdealZetaSum s) (𝓝[>] 1) atTop := by
  classical
  apply tendsto_atTop.2
  intro C
  have hex : ∃ T : Finset (Places K), C < ∑ P ∈ T, (P.asIdeal.absNorm : ℝ)⁻¹ := by
    by_contra! h
    exact SunPrimeIdeal.not_summable_primes K (summable_of_sum_le (by intro P; positivity) h)
  obtain ⟨T, hT⟩ := hex
  have hlim : Tendsto (fun s : ℝ => ∑ P ∈ T, (P.asIdeal.absNorm : ℝ)^(-s))
      (𝓝[>] 1) (𝓝 (∑ P ∈ T, (P.asIdeal.absNorm : ℝ)⁻¹)) := by
    apply tendsto_finsetSum
    intro P _
    have h := ((Real.continuousAt_const_rpow (norm_pos K P).ne').comp (continuous_neg.continuousAt (x := (1 : ℝ)))).tendsto
    simpa only [Function.comp_def, Real.rpow_neg_one] using h.mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually (lt_mem_nhds hT), self_mem_nhdsWithin] with s h hs
  rw [Set.primeIdealZetaSum_def, tsum_univ (fun P : Places K => (P.asIdeal.absNorm : ℝ)^(-s))]
  exact h.le.trans ((SunDegreeOne.summable_norm_rpow K hs).sum_le_tsum T (by intros; positivity))

theorem not_summable_of_pos_density (S : Set (Places K)) {δ : ℝ}
    (hδ : 0 < δ) (hS : S.HasDirichletDensity δ) :
    ¬ Summable (fun P : S => (P.val.asIdeal.absNorm : ℝ)⁻¹) := by
  intro h
  have hc : ∀ᶠ s in 𝓝[>] (1 : ℝ), S.primeIdealZetaSum s ≤ ∑' P : S, (P.val.asIdeal.absNorm : ℝ)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hle (P : S) : (P.val.asIdeal.absNorm : ℝ)^(-s) ≤ (P.val.asIdeal.absNorm : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one]
      apply Real.rpow_le_rpow_of_exponent_le
      · exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.val.ne_bot))
      · exact neg_le_neg (le_of_lt hs)
    exact ((SunDegreeOne.summable_norm_rpow K hs).subtype S).tsum_le_tsum hle h
  have ht := (tendsto_primeIdealZetaSum_atTop K).atTop_mul_pos hδ hS
  have hden := (tendsto_primeIdealZetaSum_atTop K).eventually_gt_atTop 0
  have hc' : Tendsto S.primeIdealZetaSum (𝓝[>] 1) atTop := by
    apply ht.congr'
    filter_upwards [hden] with s hs
    exact mul_div_cancel₀ _ hs.ne'
  obtain ⟨_, hbig, hsmall⟩ := (hc'.eventually_gt_atTop (∑' P : S, (P.val.asIdeal.absNorm : ℝ)⁻¹) |>.and hc).exists
  exact hbig.not_ge hsmall
end SunPrimeDensity
namespace SunRelativeDensity
open NumberField IsDedekindDomain Filter Set
open scoped Topology
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

private abbrev Places (F : Type) [Field F] [NumberField F] := HeightOneSpectrum (𝓞 F)

private abbrev below (P : Places L) := P.under (𝓞 K)

def splitPrimes : Set (Places K) := {q | q.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧
    q.asIdeal.inertiaDegIn (𝓞 L) = 1}

omit [IsGalois K L] in
private lemma lies_of_below (P : Places L) (q : Places K) (h : below K L P = q) :
    P.asIdeal.LiesOver q.asIdeal := h ▸ (inferInstance : P.asIdeal.LiesOver (P.asIdeal.under (𝓞 K)))

private noncomputable def fibreEquiv (q : Places K) :
    ((below K L) ⁻¹' {q}) ≃ q.asIdeal.primesOver (𝓞 L) where
  toFun P := ⟨P.val.asIdeal, P.val.isPrime, lies_of_below K L P.val q P.prop⟩
  invFun Q := ⟨⟨Q.val, Q.prop.1, Ideal.ne_bot_of_mem_primesOver q.ne_bot Q.prop⟩, by
    let : Q.val.LiesOver q.asIdeal := Q.prop.2
    exact HeightOneSpectrum.ext (Q.val.over_def q.asIdeal).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def fibreSum (q : Places K) (s : ℝ) : ℝ :=
  ∑' P : (below K L) ⁻¹' {q}, (P.val.asIdeal.absNorm : ℝ)^(-s)

private lemma fibre_eq (q : Places K) (s : ℝ) :
    fibreSum K L q s = (q.asIdeal.primesOver (𝓞 L)).ncard *
      (((q.asIdeal.absNorm^(q.asIdeal.inertiaDegIn (𝓞 L)) : ℕ) : ℝ)^(-s)) := by
  have hnorm (P : (below K L) ⁻¹' {q}) :
      P.val.asIdeal.absNorm = q.asIdeal.absNorm^(q.asIdeal.inertiaDegIn (𝓞 L)) := by
    let : P.val.asIdeal.LiesOver q.asIdeal := lies_of_below K L P.val q P.prop
    rw [Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal P.val.asIdeal Gal(L/K),
      ← Ideal.absNorm_relNorm (𝓞 K) (𝓞 L) P.val.asIdeal, Ideal.relNorm_eq_pow_of_isMaximal P.val.asIdeal q.asIdeal, map_pow]
  unfold fibreSum
  simp_rw [hnorm]
  rw [tsum_const, nsmul_eq_mul, Nat.card_congr (fibreEquiv K L q), Nat.card_coe_set_eq]

lemma fundamental (q : Places K) :
    (q.asIdeal.primesOver (𝓞 L)).ncard *
      (q.asIdeal.ramificationIdxIn (𝓞 L) * q.asIdeal.inertiaDegIn (𝓞 L)) = Module.finrank K L := by
  rw [← IsGalois.card_aut_eq_finrank K L]
  exact Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn _ _ Gal(L/K)

noncomputable def ramified : Set (Places K) := below K L ''
  {P : Places L | P.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 L)}

omit [IsGalois K L] in
lemma ramified_finite : (ramified K L).Finite :=
  (Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 K) (B := 𝓞 L))).image _

lemma unramified (q : Places K) (h : q ∉ ramified K L) :
    q.asIdeal.ramificationIdxIn (𝓞 L) = 1 := by
  obtain ⟨P, hP, hlo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) q.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx q.asIdeal P Gal(L/K), Ideal.ramificationIdx_eq_one_iff]
  apply not_dvd_differentIdeal_iff.mp
  intro hd
  apply h
  let v : Places L := ⟨P, hP.isPrime, Ideal.ne_bot_of_mem_primesOver q.ne_bot ⟨hP.isPrime, hlo⟩⟩
  exact ⟨v, hd, HeightOneSpectrum.ext (P.over_def q.asIdeal).symm⟩

private noncomputable def term (s : ℝ) := (splitPrimes K L).indicator (fun q : Places K => (q.asIdeal.absNorm : ℝ)^(-s))

private noncomputable def error (q : Places K) : ℝ :=
  (Module.finrank K L : ℝ) * ((q.asIdeal.absNorm : ℝ)^(-(2:ℝ)) +
    (ramified K L).indicator (fun _ => (1:ℝ)) q)

omit [IsGalois K L] in
private lemma error_nonneg (q : Places K) : 0 ≤ error K L q :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) (Set.indicator_nonneg (by intros; norm_num) _))

omit [IsGalois K L] in
private lemma error_summable : Summable (error K L) := by
  have hfin : Summable ((ramified K L).indicator (fun _ => (1:ℝ))) := by
    apply summable_of_ne_finset_zero (s := (ramified_finite K L).toFinset)
    exact fun n hn => Set.indicator_of_notMem (by simpa using hn) _
  exact ((SunDegreeOne.summable_norm_rpow K (by norm_num : (1:ℝ) < 2)).add hfin).mul_left _

private lemma local_bounds (q : Places K) {s : ℝ} (hs : 1 < s) :
    (Module.finrank K L : ℝ) * term K L s q ≤ fibreSum K L q s ∧
    fibreSum K L q s ≤ (Module.finrank K L : ℝ) * term K L s q + error K L q := by
  classical
  let D : ℝ := Module.finrank K L
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hq : 0 < q.asIdeal.absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr q.ne_bot)
  let c := (q.asIdeal.primesOver (𝓞 L)).ncard
  let e := q.asIdeal.ramificationIdxIn (𝓞 L)
  let f := q.asIdeal.inertiaDegIn (𝓞 L)
  have he : c*(e*f) = Module.finrank K L := fundamental K L q
  have hpos : 0 < c*(e*f) := he ▸ Module.finrank_pos
  have hc : 0 < c := Nat.pos_of_mul_pos_right hpos
  have hef : 0 < e*f := Nat.pos_of_mul_pos_left hpos
  have hf : 0 < f := Nat.pos_of_mul_pos_left hef
  have hcd : (c : ℝ) ≤ D := by
    change (c : ℝ) ≤ (Module.finrank K L : ℝ)
    exact_mod_cast (he ▸ Nat.le_mul_of_pos_right c hef : c ≤ Module.finrank K L)
  rw [fibre_eq K L q]
  change D * term K L s q ≤ (c : ℝ) * ((q.asIdeal.absNorm^f : ℕ) : ℝ)^(-s) ∧ _
  by_cases hsplit : q ∈ splitPrimes K L
  · have he1 : e = 1 := hsplit.1
    have hf1 : f = 1 := hsplit.2
    have hce : (c : ℝ) = D := by
      dsimp only [D]
      exact_mod_cast (by simpa [he1, hf1] using he : c = Module.finrank K L)
    have ht : term K L s q = (q.asIdeal.absNorm : ℝ)^(-s) := Set.indicator_of_mem hsplit _
    change _ ∧ (c : ℝ)*((q.asIdeal.absNorm^f : ℕ) : ℝ)^(-s) ≤ D*term K L s q + error K L q
    rw [ht, hf1, pow_one, hce]
    exact ⟨le_rfl, le_add_of_nonneg_right (error_nonneg K L q)⟩
  · have ht : term K L s q = 0 := Set.indicator_of_notMem hsplit _
    change _ ∧ (c : ℝ)*((q.asIdeal.absNorm^f : ℕ) : ℝ)^(-s) ≤ D*term K L s q + error K L q
    rw [ht, mul_zero, zero_add]
    refine ⟨by positivity, ?_⟩
    apply (mul_le_mul_of_nonneg_right hcd (by positivity)).trans
    apply mul_le_mul_of_nonneg_left _ hD
    by_cases hb : q ∈ ramified K L
    · rw [Set.indicator_of_mem (show q ∈ (ramified K L) from hb)]
      apply le_trans _ (le_add_of_nonneg_left (by positivity))
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · exact_mod_cast Nat.one_le_pow _ _ hq
      · linarith
    · rw [Set.indicator_of_notMem (show q ∉ (ramified K L) from hb), add_zero]
      have h2 : 2 ≤ f := by
        by_contra! hn
        exact hsplit ⟨unramified K L q hb, (by omega : f = 1)⟩
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
      have hf2 : (2:ℝ) ≤ f := by exact_mod_cast h2
      nlinarith [mul_nonneg (show 0 ≤ (f:ℝ)-2 by linarith) (show 0 ≤ s-1 by linarith)]

noncomputable def splitSum (s : ℝ) := ∑' q, term K L s q

private lemma compare {s : ℝ} (hs : 1 < s) :
    (Module.finrank K L : ℝ)*splitSum K L s ≤ SunIdealZeta.primeSum L s ∧
      SunIdealZeta.primeSum L s ≤ (Module.finrank K L : ℝ)*splitSum K L s + ∑' q, error K L q := by
  have hg := (SunDegreeOne.summable_norm_rpow L hs).hasSum.tsum_fiberwise (below K L)
  change HasSum (fun q => fibreSum K L q s) (SunIdealZeta.primeSum L s) at hg
  have ht : Summable (term K L s) := by
    apply (SunDegreeOne.summable_norm_rpow K hs).of_nonneg_of_le
    · exact Set.indicator_nonneg (by intros; positivity)
    · exact fun q => Set.indicator_le_self' (fun _ _ => by positivity) q
  have hd := ht.mul_left (Module.finrank K L : ℝ)
  rw [← hg.tsum_eq]
  unfold splitSum
  rw [← tsum_mul_left, ← hd.tsum_add (error_summable K L)]
  exact ⟨hd.tsum_le_tsum (fun q => (local_bounds K L q hs).1) hg.summable,
    hg.summable.tsum_le_tsum (fun q => (local_bounds K L q hs).2) (hd.add (error_summable K L))⟩

private lemma univ_sum (s : ℝ) :
    (univ : Set (Places K)).primeIdealZetaSum s = SunIdealZeta.primeSum K s := by
  exact tsum_univ (fun P : Places K => (P.asIdeal.absNorm : ℝ)^(-s))

theorem split_density : (splitPrimes K L).HasDirichletDensity (Module.finrank K L : ℝ)⁻¹ := by
  obtain ⟨A, hA⟩ := SunIdealZeta.bounded_primeSum_add_log K
  obtain ⟨B, hB⟩ := SunIdealZeta.bounded_primeSum_add_log L
  let D : ℝ := Module.finrank K L
  let E := ∑' q, error K L q
  let V (s : ℝ) := D*splitSum K L s - SunIdealZeta.primeSum K s
  have hbound : ∀ᶠ s : ℝ in 𝓝[>] 1, -A-B-E ≤ V s ∧ V s ≤ A+B := by
    filter_upwards [hA, hB, self_mem_nhdsWithin] with s ha hb hs
    obtain ⟨h₁,h₂⟩ := compare K L hs
    change D*splitSum K L s ≤ _ at h₁
    change _ ≤ D*splitSum K L s + E at h₂
    dsimp only [V]
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
    constructor <;> linarith
  have hden : Tendsto (SunIdealZeta.primeSum K) (𝓝[>] 1) atTop := by
    exact (SunPrimeDensity.tendsto_primeIdealZetaSum_atTop K).congr (fun s => univ_sum K s)
  have ht := tendsto_bdd_div_atTop_nhds_zero (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) hden
  have hd : D ≠ 0 := by dsimp [D]; exact_mod_cast (Module.finrank_pos (R := K) (M := L)).ne'
  have ht' := (ht.add_const 1).div_const D
  apply (show Tendsto _ _ (𝓝 D⁻¹) from by simpa using ht').congr'
  filter_upwards [hden.eventually_gt_atTop 0] with s hs
  rw [univ_sum, Set.primeIdealZetaSum_def, tsum_subtype (splitPrimes K L) (fun P : Places K => (P.asIdeal.absNorm : ℝ)^(-s))]
  change (V s / SunIdealZeta.primeSum K s + 1) / D = splitSum K L s / _
  dsimp [V]
  field_simp [hs.ne']
  ring

theorem density_sdiff_finite (S F : Set (Places K)) {δ : ℝ} (hS : S.HasDirichletDensity δ)
    (hF : F.Finite) : (S \ F).HasDirichletDensity δ := by
  classical
  let A := S \ F
  let B := S ∩ F
  have hB : B.Finite := hF.subset (by exact Set.inter_subset_right)
  have hd : Disjoint A B := by dsimp [A, B]; exact Set.disjoint_left.mpr (by rintro p ⟨_,h⟩ ⟨_,hf⟩; exact h hf)
  have hu : A ∪ B = S := by dsimp [A, B]; ext p; simp only [mem_union, Set.mem_sdiff, mem_inter_iff]; tauto
  have he {s : ℝ} (hs : 1 < s) : A.primeIdealZetaSum s + B.primeIdealZetaSum s = S.primeIdealZetaSum s := by
    let w (P : Places K) := (P.asIdeal.absNorm : ℝ)^(-s)
    have ha (T : Set (Places K)) : Summable (T.indicator w) :=
      summable_subtype_iff_indicator.mp ((SunDegreeOne.summable_norm_rpow K hs).subtype T)
    have hsum (T : Set (Places K)) : T.primeIdealZetaSum s = ∑' P, T.indicator w P := tsum_subtype T w
    rw [hsum, hsum, hsum, ← (ha A).tsum_add (ha B), ← hu, Set.indicator_union_of_disjoint hd]
  have hden := SunPrimeDensity.tendsto_primeIdealZetaSum_atTop K
  have hb := tendsto_bdd_div_atTop_nhds_zero (b := (0:ℝ)) (B := (B.ncard : ℝ))
    (Eventually.of_forall (fun s => B.primeIdealZetaSum_nonneg s))
    (show ∀ᶠ s in 𝓝[>] (1:ℝ), B.primeIdealZetaSum s ≤ B.ncard from by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact B.primeIdealZetaSum_le_card_of_finite hB (by change 1 < s at hs; linarith)) hden
  apply (show Tendsto _ _ (𝓝 δ) from by simpa only [sub_zero] using hS.sub hb).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change S.primeIdealZetaSum s / _ - B.primeIdealZetaSum s / _ = A.primeIdealZetaSum s / _
  rw [← sub_div, ← he hs, add_sub_cancel_right]

theorem inertiaDeg_dvd_orderOf (p : Places K) (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver p.asIdeal]
    (σ : L ≃ₐ[K] L) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Q.inertiaDeg (𝓞 K) ∣ orderOf σ := by
  classical
  let k := 𝓞 K ⧸ p.asIdeal
  let E := 𝓞 L ⧸ Q
  let : Field k := Ideal.Quotient.field p.asIdeal
  let : Field E := Ideal.Quotient.field Q
  let : Fintype k := Fintype.ofFinite _
  let F := FiniteField.frobeniusAlgHom k E
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = Fintype.card k := by
    rw [← Q.over_def p.asIdeal]; exact Nat.card_eq_fintype_card
  have hstep (x : 𝓞 L) : Ideal.Quotient.mk Q (σ • x) = F (Ideal.Quotient.mk Q x) := by
    have h := hσ.mk_apply x
    rw [hcard] at h
    exact h
  have iter (n : ℕ) (x : 𝓞 L) :
      Ideal.Quotient.mk Q ((σ^n) • x) = (F^n) (Ideal.Quotient.mk Q x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, hstep, ih, pow_succ']; rfl
  rw [Ideal.inertiaDeg_eq_of_isMaximal p.asIdeal Q, ← FiniteField.orderOf_frobeniusAlgHom k E]
  apply orderOf_dvd_of_pow_eq_one
  ext x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  simpa using (iter (orderOf σ) y).symm
end SunRelativeDensity
namespace SunCyclic
open NumberField IsDedekindDomain SunRelativeDensity
open scoped Pointwise
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsAbelianGalois K L]

private abbrev Place (F : Type) [Field F] [NumberField F] := HeightOneSpectrum (𝓞 F)

private lemma stabilizer_le_iff_card {G : Type} [Group G] [Finite G] (D H : Subgroup G) :
    D ≤ H ↔ Nat.card D = Nat.card (D.subgroupOf H) := by
  constructor
  · exact fun h => (Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv).symm
  · intro h
    have hle : D ⊓ H ≤ D := inf_le_left
    have hc : Nat.card (D.subgroupOf H) = Nat.card (D ⊓ H : Subgroup G) := by
      let e : D.subgroupOf H ≃ (D ⊓ H : Subgroup G) :=
        ⟨fun x => ⟨x.val.val, x.prop, x.val.prop⟩,
          fun x => ⟨⟨x.val, x.prop.2⟩, x.prop.1⟩, fun _ => rfl, fun _ => rfl⟩
      exact Nat.card_congr e
    exact inf_eq_left.mp (Subgroup.eq_of_le_of_card_ge hle (h.trans hc).le)

private lemma stab_card (p : Place K) (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver p.asIdeal] :
    Nat.card (MulAction.stabilizer Gal(L/K) Q) =
      Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K) := by
  let : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field _
  rw [Ideal.card_stabilizer_eq p.asIdeal Q (G := Gal(L/K)),
    Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q Gal(L/K),
    Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal Q Gal(L/K)]

omit [IsAbelianGalois K L] in
private lemma card_restrict (H : Subgroup Gal(L/K)) (Q : Ideal (𝓞 L)) :
    Nat.card ((MulAction.stabilizer Gal(L/K) Q).subgroupOf H) =
      Nat.card (MulAction.stabilizer Gal(L/IntermediateField.fixedField H) Q) := by
  let e := IntermediateField.subgroupEquivAlgEquiv H
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e.toEquiv
  intro g
  change g.val ∈ MulAction.stabilizer Gal(L/K) Q ↔ e g ∈ MulAction.stabilizer _ Q
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
  rfl

theorem split_iff (H : Subgroup Gal(L/K)) (p : Place K)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver p.asIdeal] :
    MulAction.stabilizer Gal(L/K) Q ≤ H ↔ p ∈ splitPrimes K (IntermediateField.fixedField H) := by
  let M := IntermediateField.fixedField H
  let q : Ideal (𝓞 M) := Q.under (𝓞 M)
  let : q.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot Q q p.asIdeal
  let : q.IsMaximal := Ideal.IsMaximal.under _ Q
  let v : Place M := ⟨q, inferInstance,
    Ideal.ne_bot_of_mem_primesOver p.ne_bot ⟨inferInstanceAs q.IsPrime, inferInstanceAs (q.LiesOver p.asIdeal)⟩⟩
  rw [stabilizer_le_iff_card, card_restrict K L, stab_card K L p Q, stab_card M L v Q,
    Ideal.ramificationIdx_tower q Q, Ideal.inertiaDeg_tower q Q]
  change _ ↔ p.asIdeal.ramificationIdxIn (𝓞 M) = 1 ∧ p.asIdeal.inertiaDegIn (𝓞 M) = 1
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal q Gal(M/K),
    Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal q Gal(M/K), mul_mul_mul_comm]
  have hpos := Nat.mul_pos (Q.ramificationIdx_pos (𝓞 M)) (Q.inertiaDeg_pos (𝓞 M))
  rw [mul_eq_right₀ hpos.ne']
  exact ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩,
    fun ⟨h, h'⟩ => by rw [h,h',mul_one]⟩
end SunCyclic
namespace SunDistribution
open Filter NumberField IsDedekindDomain Set
open scoped Topology

private theorem invert {A : Type} [PartialOrder A] [Fintype A] [DecidableLE A]
    (f : A → ℝ → ℝ) (d : A → ℝ)
    (h : ∀ a : A, Tendsto (fun s => ∑ b with b ≤ a, f b s) (𝓝[>] 1)
      (𝓝 (∑ b with b ≤ a, d b))) :
    ∀ a, Tendsto (f a) (𝓝[>] 1) (𝓝 (d a)) := by
  classical
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    let T := Finset.univ.filter (fun b => b ≤ a)
    have ha : a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    have hs : Tendsto (fun s => ∑ b ∈ T.erase a, f b s) (𝓝[>] 1)
        (𝓝 (∑ b ∈ T.erase a, d b)) := by
      apply tendsto_finsetSum
      intro b hb
      obtain ⟨hne, hle⟩ := Finset.mem_erase.mp hb
      exact ih b (lt_of_le_of_ne (Finset.mem_filter.mp hle).2 hne)
    have he (g : A → ℝ) : ∑ b ∈ T, g b - ∑ b ∈ T.erase a, g b = g a := by
      rw [← Finset.sum_erase_add _ g ha, add_sub_cancel_left]
    have ht := (h a).sub hs
    rw [he d] at ht
    exact ht.congr (fun s => he (fun b => f b s))
variable (K : Type) [Field K] [NumberField K]

private abbrev Place := HeightOneSpectrum (𝓞 K)

private theorem partition {A : Type} [Fintype A] [PartialOrder A] [DecidableLE A]
    (D : Place K → A) (a : A) {s : ℝ} (hs : 1 < s) :
    ∑ b with b ≤ a, primeIdealZetaSum {p : Place K | D p = b} s =
      primeIdealZetaSum {p : Place K | D p ≤ a} s := by
  classical
  let w (p : Place K) := (p.asIdeal.absNorm : ℝ)^(-s)
  have hid (S : Set (Place K)) : S.primeIdealZetaSum s = ∑' p, S.indicator w p :=
    tsum_subtype S w
  let F (b : A) := {p : Place K | D p = b}.indicator w
  have hsum (b : A) : Summable (F b) :=
    summable_subtype_iff_indicator.mp ((SunDegreeOne.summable_norm_rpow K hs).subtype _)
  simp_rw [hid]
  rw [← Summable.tsum_finsetSum (f := F) (fun b _ => hsum b)]
  apply tsum_congr
  intro p
  simp only [F, Set.indicator, Set.mem_ofPred_eq]
  rw [Finset.sum_ite_eq]
  simp

theorem exact_density {G : Type} [Group G] [Finite G]
    (D : Place K → Subgroup G)
    (h : ∀ H : Subgroup G, HasDirichletDensity {p : Place K | D p ≤ H}
      ((Nat.card H : ℝ) / Nat.card G)) (H : Subgroup G) :
    HasDirichletDensity {p : Place K | D p = H}
      ((Nat.card {g : G // Subgroup.zpowers g = H} : ℝ) / Nat.card G) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let d (J : Subgroup G) := (Nat.card {g : G // Subgroup.zpowers g = J} : ℝ) / Nat.card G
  let f (J : Subgroup G) (s : ℝ) := primeIdealZetaSum {p : Place K | D p = J} s /
    (Set.univ : Set (Place K)).primeIdealZetaSum s
  apply invert f d _ H
  intro J
  have hc : ∑ I with I ≤ J, d I = (Nat.card J : ℝ) / Nat.card G := by
    unfold d
    rw [← Finset.sum_div, ← Nat.cast_sum]
    congr 2
    let S := Finset.univ.filter (fun g : G => g ∈ J)
    have he := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ.filter (· ≤ J))
      (g := Subgroup.zpowers) (fun g hg => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Subgroup.zpowers_le.mpr (Finset.mem_filter.mp hg).2⟩) (fun _ => (1 : ℕ))
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    change _ = S.card
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro I hI
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext g
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hg => ⟨Subgroup.zpowers_le.mp (hg ▸ (Finset.mem_filter.mp hI).2), hg⟩, And.right⟩
  rw [hc]
  apply (h J).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  dsimp only [f]
  rw [← Finset.sum_div, partition K D J hs]
end SunDistribution
namespace SunCyclic
open NumberField IsDedekindDomain SunRelativeDensity
open scoped Pointwise
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [IsCyclic Gal(L/K)]

theorem full_order_density :
    ∃ (A : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ), 0 < δ ∧ A.HasDirichletDensity δ ∧
      ∀ p ∈ A, ∃ (Q : Ideal (𝓞 L)) (σ : L ≃ₐ[K] L), Q.IsMaximal ∧ Q.LiesOver p.asIdeal ∧
        IsArithFrobAt (𝓞 K) σ Q ∧ orderOf σ = Module.finrank K L := by
  classical
  let : IsAbelianGalois K L := IsAbelianGalois.of_isCyclic K L
  let P := HeightOneSpectrum (𝓞 K)
  choose Q hQ hQP using fun p : P =>
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p.asIdeal
  let D (p : P) := MulAction.stabilizer Gal(L/K) (Q p)
  have cumulative (H : Subgroup Gal(L/K)) :
      Set.HasDirichletDensity {p : P | D p ≤ H} ((Nat.card H : ℝ) / Nat.card Gal(L/K)) := by
    let M := IntermediateField.fixedField H
    have hset : {p : P | D p ≤ H} = splitPrimes K M := by
      ext p
      let : (Q p).IsMaximal := hQ p
      let : (Q p).LiesOver p.asIdeal := hQP p
      exact split_iff K L H p (Q p)
    have hd : Nat.card Gal(L/K) = Module.finrank K M * Nat.card H := by
      rw [IsGalois.card_aut_eq_finrank, ← IntermediateField.finrank_fixedField_eq_card H]
      exact (Module.finrank_mul_finrank K M L).symm
    have hh : 0 < Nat.card H := Nat.card_pos
    have hr : (Nat.card H : ℝ) / Nat.card Gal(L/K) = (Module.finrank K M : ℝ)⁻¹ := by
      rw [hd, Nat.cast_mul]
      field_simp
    rw [hset, hr]
    exact split_density K M
  let G := {g : Gal(L/K) // Subgroup.zpowers g = ⊤}
  have gen : Nonempty G := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
    exact ⟨⟨g, top_unique fun x _ => hg x⟩⟩
  let δ := (Nat.card G : ℝ) / Nat.card Gal(L/K)
  have hδ : 0 < δ := by
    have hg : 0 < Nat.card G := Nat.card_pos
    dsimp only [δ]
    exact div_pos (by exact_mod_cast hg) (by exact_mod_cast (Nat.card_pos (α := Gal(L/K))))
  refine ⟨{p : P | D p = ⊤} \ ramified K L, δ, hδ, density_sdiff_finite K _ _
    (SunDistribution.exact_density K D cumulative ⊤) (ramified_finite K L), ?_⟩
  intro p hp
  let : (Q p).IsMaximal := hQ p
  let : (Q p).LiesOver p.asIdeal := hQP p
  let t := arithFrobAt (𝓞 K) Gal(L/K) (Q p)
  have ht : IsArithFrobAt (𝓞 K) t (Q p) := IsArithFrobAt.arithFrobAt _ _ _
  refine ⟨Q p, t, hQ p, hQP p, ht, Nat.dvd_antisymm ?_ ?_⟩
  · rw [← IsGalois.card_aut_eq_finrank K L]
    exact orderOf_dvd_natCard t
  have he := unramified K L p hp.2
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal (Q p) Gal(L/K)] at he
  have hcard := stab_card K L p (Q p)
  rw [show MulAction.stabilizer Gal(L/K) (Q p) = ⊤ from hp.1, Subgroup.card_top,
    IsGalois.card_aut_eq_finrank K L, he, one_mul] at hcard
  rw [hcard]
  exact inertiaDeg_dvd_orderOf K L p (Q p) t ht
end SunCyclic
namespace SunGenerators
open NumberField

private lemma pick_prime {K : Type} [Field K] [NumberField K]
    (good : Ideal (𝓞 K) → Prop)
    (diverges : ∀ C : ℝ, ∃ S : Finset (Ideal (𝓞 K)), C < ∑ P ∈ S, (P.absNorm : ℝ)⁻¹ ∧
      ∀ P ∈ S, P.IsMaximal ∧ good P) (bad : Finset ℕ) :
    ∃ P : Ideal (𝓞 K), P.absNorm.Prime ∧ P.absNorm ∉ bad ∧ good P := by
  classical
  obtain ⟨C, hC⟩ := SunDegreeOne.composite_bound K
  let small := (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) (bad.sup id)).toFinset
  let wt (P : Ideal (𝓞 K)) := (P.absNorm : ℝ)⁻¹
  obtain ⟨S, hlarge, hg⟩ := diverges (C + ∑ P ∈ small, wt P)
  by_contra! h
  have h₁ : ∑ P ∈ S \ small, wt P ≤ C := by
    apply hC
    intro P hP
    obtain ⟨hS, hs⟩ := Finset.mem_sdiff.mp hP
    refine ⟨(hg P hS).1, fun hp => ?_⟩
    apply hs
    change P ∈ (Ideal.finite_setOfPred_absNorm_le _).toFinset
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact Finset.le_sup (f := id) (by
      by_contra hb
      exact h P hp hb (hg P hS).2)
  have h₂ : ∑ P ∈ S ∩ small, wt P ≤ ∑ P ∈ small, wt P :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by intros; positivity)
  have he := Finset.sum_inter_add_sum_sdiff S small wt
  change C + ∑ P ∈ small, wt P < ∑ P ∈ S, wt P at hlarge
  linarith

theorem generator_frobenius (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (σ : L ≃ₐ[ℚ] L) (bad : Finset ℕ) :
    ∃ g : L ≃ₐ[ℚ] L, g ∈ Subgroup.zpowers σ ∧ orderOf g = orderOf σ ∧
      ∃ (p : ℕ) (hp : p.Prime), p ∉ bad ∧
        letI : Fact p.Prime := ⟨hp⟩
        ∃ r : 𝓞 L →+* AlgebraicClosure (ZMod p), ∀ a : 𝓞 L, r (g • a) = r a ^ p := by
  classical
  let H := Subgroup.zpowers σ
  let K := IntermediateField.fixedField H
  let e := IntermediateField.subgroupEquivAlgEquiv H
  have hd : Module.finrank K L = orderOf σ := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]
  let : IsCyclic Gal(L/K) := isCyclic_of_surjective e e.surjective
  obtain ⟨A, δ, hδ, ha, hfull⟩ := SunCyclic.full_order_density K L
  have hn := SunPrimeDensity.not_summable_of_pos_density K A hδ ha
  let good (P : Ideal (𝓞 K)) := ∃ (Q : Ideal (𝓞 L)) (t : L ≃ₐ[K] L), Q.IsMaximal ∧
    Q.LiesOver P ∧ IsArithFrobAt (𝓞 K) t Q ∧ orderOf t = Module.finrank K L
  have big (C : ℝ) : ∃ S : Finset (Ideal (𝓞 K)), C < ∑ P ∈ S, (P.absNorm : ℝ)⁻¹ ∧
      ∀ P ∈ S, P.IsMaximal ∧ good P := by
    have hlarge : ∃ T : Finset A, C < ∑ P ∈ T, (P.val.asIdeal.absNorm : ℝ)⁻¹ := by
      by_contra! h
      exact hn (summable_of_sum_le (by intro P; positivity) h)
    obtain ⟨T, hT⟩ := hlarge
    let j (P : A) := P.val.asIdeal
    have hj : Function.Injective j := IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.comp Subtype.val_injective
    refine ⟨T.image j, ?_, ?_⟩
    · rwa [Finset.sum_image hj.injOn]
    · intro P hP
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hP
      exact ⟨inferInstanceAs x.val.asIdeal.IsMaximal, hfull x.val x.prop⟩
  obtain ⟨P, hp, hout, Q, t, hQ, hQP, ht, hord⟩ := pick_prime good big bad
  let g := e.symm t
  have heg : e g = t := e.apply_symm_apply t
  have hτ : IsArithFrobAt (𝓞 K) (e g) Q := heg ▸ ht
  have hgord : orderOf g.val = orderOf σ := by
    exact (orderOf_injective H.subtype Subtype.val_injective g).trans
      ((orderOf_injective e.toMonoidHom e.injective g).symm.trans ((congrArg orderOf heg).trans (hord.trans hd)))
  refine ⟨g.val, g.prop, hgord, P.absNorm, hp, hout, ?_⟩
  let : Fact P.absNorm.Prime := ⟨hp⟩
  have hnorm : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = P.absNorm := by
    rw [← Q.over_def P]; rfl
  have hmem : (P.absNorm : 𝓞 L) ∈ Q := by
    have hm : (P.absNorm : 𝓞 K) ∈ Q.under (𝓞 K) := (Q.over_def P) ▸ P.absNorm_mem
    change algebraMap (𝓞 K) (𝓞 L) _ ∈ Q at hm
    simpa using hm
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let : CharP (𝓞 L ⧸ Q) P.absNorm := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hmem))
  let : Algebra (ZMod P.absNorm) (𝓞 L ⧸ Q) := (ZMod.castHom (dvd_refl _) _).toAlgebra
  let j : (𝓞 L ⧸ Q) →ₐ[ZMod P.absNorm] AlgebraicClosure (ZMod P.absNorm) := IsAlgClosed.lift
  refine ⟨j.toRingHom.comp (Ideal.Quotient.mk Q), fun a => ?_⟩
  have hx := hτ.mk_apply a
  rw [hnorm] at hx
  have hsame : e g • a = g.val • a := by
    apply Subtype.ext
    rfl
  change Ideal.Quotient.mk Q (e g • a) = _ at hx
  rw [hsame] at hx
  exact (congrArg j hx).trans (map_pow j _ _)
end SunGenerators
namespace SunPrimeSpecialization
open NumberField Polynomial

def GoodReduction : Prop := ∀ (L : Type) [Field L] [NumberField L] (A : Type) [Fintype A]
    (u : A ↪ L), ∃ (d : ℤ) (a : A → 𝓞 L) (bad : Finset ℕ),
    (∀ x, (a x : L) = d * u x) ∧ ∀ (p : ℕ) (hp : p.Prime), p ∉ bad →
    letI : Fact p.Prime := ⟨hp⟩
    ∀ r : 𝓞 L →+* AlgebraicClosure (ZMod p),
      (d : AlgebraicClosure (ZMod p)) ≠ 0 ∧ Function.Injective (r ∘ a)

private lemma reduce_root {L E : Type} [Field L] [NumberField L] [Field E]
    (r : 𝓞 L →+* E) (P : ℤ[X]) (d : ℤ) (x : L) (a : 𝓞 L)
    (ha : (a : L) = d * x) (hx : P.eval₂ (Int.castRingHom L) x = 0)
    (hd : (d : E) ≠ 0) : P.eval₂ (Int.castRingHom E) (r a / d) = 0 := by
  let T := P.scaleRoots d
  have ht : T.eval₂ (Int.castRingHom (𝓞 L)) a = 0 := by
    apply (FaithfulSMul.algebraMap_injective (𝓞 L) L)
    rw [map_zero, hom_eval₂]
    rw [RingHom.ext_int ((algebraMap (𝓞 L) L).comp (Int.castRingHom (𝓞 L))) (Int.castRingHom L)]
    change (P.scaleRoots d).eval₂ (Int.castRingHom L) (a : L) = 0
    rw [ha]
    exact
      (scaleRoots_eval₂_eq_zero (s := d) (Int.castRingHom L) hx)
  have h := congrArg r ht
  rw [map_zero, hom_eval₂, RingHom.ext_int (r.comp _) (Int.castRingHom E)] at h
  have he := P.scaleRoots_eval₂_mul (Int.castRingHom E) (r a / d) d
  simp [hd, mul_div_cancel₀] at he
  exact (mul_eq_zero.mp (he.symm.trans h)).resolve_left (pow_ne_zero _ hd)
end SunPrimeSpecialization
open NumberField
open scoped nonZeroDivisors
namespace SunPrimeSpecialization.Tools

private lemma clearFamily {L A : Type} [Field L] [NumberField L] [Finite A] (u : A → L) :
    ∃ (d : ℤ), d ≠ 0 ∧ ∃ a : A → 𝓞 L, ∀ x, (a x : L) = d * u x := by
  obtain ⟨⟨_, d, hd, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Algebra.algebraMapSubmonoid (𝓞 L) (nonZeroDivisors ℤ)) u
  choose a ha using h
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp hd, a, fun x => ?_⟩
  simpa [Algebra.smul_def] using ha x

private lemma cast_ne_zero_above {p : ℕ} [Fact p.Prime] {d : ℤ} (hd : d ≠ 0)
    (hp : d.natAbs < p) : (d : AlgebraicClosure (ZMod p)) ≠ 0 := by
  have h : (d : ZMod p) ≠ 0 := by
    intro hz
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hnat : p ∣ d.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hdiv
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hnat)
  simpa only [map_intCast, map_zero] using (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective.ne h
end SunPrimeSpecialization.Tools

private theorem specialize : SunPrimeSpecialization.GoodReduction := by
  classical
  intro L _ _ A _ u
  obtain ⟨d, hd, a, ha⟩ := SunPrimeSpecialization.Tools.clearFamily u
  have ha_inj : Function.Injective a := by
    intro x y h
    have he := congrArg (fun z : 𝓞 L => (z : L)) h
    simp only [ha] at he
    exact u.injective (mul_left_cancel₀ (Int.cast_ne_zero.mpr hd) he)


  obtain ⟨c, hc, b, hb⟩ := SunPrimeSpecialization.Tools.clearFamily
    (fun t : A × A => ((a t.1 : L) - (a t.2 : L))⁻¹)
  refine ⟨d, a, Finset.Iic (max d.natAbs c.natAbs), ha, ?_⟩
  intro p hp hgood
  let : Fact p.Prime := ⟨hp⟩
  intro r
  have hbound : max d.natAbs c.natAbs < p := lt_of_not_ge (fun h => hgood (Finset.mem_Iic.mpr h))
  refine ⟨SunPrimeSpecialization.Tools.cast_ne_zero_above hd ((le_max_left _ _).trans_lt hbound), ?_⟩
  intro x y hxy
  by_contra hne
  have hdiff : (a x : L) - (a y : L) ≠ 0 :=
    sub_ne_zero.mpr (fun he => hne (ha_inj (Subtype.ext he)))
  have heq : b (x,y) * (a x - a y) = (c : 𝓞 L) := by
    apply Subtype.ext
    change (b (x,y) : L) * ((a x : L) - (a y : L)) = c
    rw [hb]
    rw [mul_assoc, inv_mul_cancel₀ hdiff, mul_one]
  have he := congrArg r heq
  rw [map_mul, map_sub, show r (a x) = r (a y) from hxy, sub_self, mul_zero, map_intCast] at he
  exact SunPrimeSpecialization.Tools.cast_ne_zero_above hc ((le_max_right _ _).trans_lt hbound) he.symm
namespace SunPrimeSpecialization
open NumberField Polynomial

private lemma same_cyclic_group {G : Type} [Group G] [Finite G] {g t : G}
    (hg : g ∈ Subgroup.zpowers t) (ho : orderOf g = orderOf t) :
    Subgroup.zpowers g = Subgroup.zpowers t := by
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hg)
  rw [Nat.card_zpowers, Nat.card_zpowers, ho]

theorem cycle_irreducible_mod (P : ℤ[X]) (hpos : 0 < P.natDegree) (excluded : Finset ℕ) :
    let f := P.map (Int.castRingHom ℚ)
    f.Separable →
    (∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y) →
    ∃ p : ℕ, p.Prime ∧ p ∉ excluded ∧ ¬ (p : ℤ) ∣ P.leadingCoeff ∧
      Irreducible (P.map (Int.castRingHom (ZMod p))) := by
  classical
  intro f hsep hcycle
  obtain ⟨τ, hτ⟩ := hcycle
  let L := f.SplittingField
  let A := f.rootSet L
  have hgal : IsGalois ℚ f.SplittingField :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField)
      hsep
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L := hgal
  obtain ⟨d, a, bad, ha, good⟩ := specialize L A ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨g, hg, ho, p, hp, hout, r, hr⟩ := SunGenerators.generator_frobenius L τ
    ((bad ∪ Finset.Iic P.leadingCoeff.natAbs) ∪ excluded)
  have havoid := (Finset.notMem_union.mp hout).2
  replace hout := (Finset.notMem_union.mp hout).1
  let σ : f.Gal := g
  have hsame : Subgroup.zpowers σ = Subgroup.zpowers τ := same_cyclic_group hg ho
  have hσ (x y : A) : ∃ j : ℕ, (σ ^ j) • x = y := by
    obtain ⟨j, hj⟩ := hτ x y
    have hj' : τ^j ∈ Subgroup.zpowers σ := hsame.symm ▸ (Subgroup.zpowers τ).pow_mem
      (Subgroup.mem_zpowers τ) j
    obtain ⟨k, hk⟩ := (isOfFinOrder_of_finite σ).mem_powers_iff_mem_zpowers.mpr hj'
    exact ⟨k, (congrArg (fun t : f.Gal => t • x) hk).trans hj⟩
  let : Fact p.Prime := ⟨hp⟩
  let E := AlgebraicClosure (ZMod p)
  let g := P.map (Int.castRingHom (ZMod p))
  obtain ⟨hd, hinj⟩ := good p hp (fun h => hout (Finset.mem_union_left _ h)) r
  let v (x : A) : E := r (a x) / d
  have hv : Function.Injective v := by
    intro x y h
    exact hinj ((div_left_inj' hd).mp h)
  have hroot (x : A) : aeval (v x) g = 0 := by
    have hx := (mem_rootSet.mp x.2).2
    change (aeval (x : L)) (P.map (Int.castRingHom ℚ)) = 0 at hx
    rw [aeval_def, eval₂_map, RingHom.ext_int ((algebraMap ℚ L).comp _) (Int.castRingHom L)] at hx
    change aeval (v x) (P.map (Int.castRingHom (ZMod p))) = 0
    rw [aeval_def, eval₂_map, RingHom.ext_int ((algebraMap (ZMod p) E).comp _) (Int.castRingHom E)]
    exact reduce_root r P d x (a x) (ha x) hx hd
  have step (x : A) : v (σ • x) = (v x)^p := by
    have hax : a (σ • x) = σ • a x := by
      apply Subtype.ext
      change (a (σ • x) : L) = σ (a x : L)
      rw [ha, ha, map_mul, map_intCast]
      rfl
    have hdp : (d : E)^p = d := by
      simpa only [map_pow, map_intCast] using congrArg (algebraMap (ZMod p) E) (ZMod.pow_card (d : ZMod p))
    simp only [v, hax, div_pow, hdp]
    exact congrArg (fun t : E => t / d) (hr (a x))
  have cardA : Fintype.card A = P.natDegree :=
    (card_rootSet_eq_natDegree hsep (SplittingField.splits f)).trans
      (natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ)
        from Int.cast_injective) P)
  obtain ⟨x⟩ : Nonempty A := Fintype.card_pos_iff.mp (cardA ▸ hpos)
  let m := minpoly (ZMod p) (v x)
  have hm : Irreducible m := minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  have hz (y : A) : aeval (v y) m = 0 := by
    obtain ⟨i, rfl⟩ := hσ x y
    induction i with
    | zero => simpa only [pow_zero, one_smul] using minpoly.aeval (ZMod p) (v x)
    | succ i ih =>
      rw [pow_succ', mul_smul, step]
      let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) E
      have he (t : E) : φ t = t^p := by
        simp [φ]
      rw [← he, aeval_algHom_apply φ, ih, map_zero]
  let w (y : A) : m.rootSet E := ⟨v y, mem_rootSet.mpr ⟨hm.ne_zero, hz y⟩⟩
  have hw : Function.Injective w := fun _ _ h => hv (congrArg Subtype.val h)
  have hle := Fintype.card_le_of_injective w hw
  rw [cardA, Set.fintypeCard_eq_ncard] at hle
  have hmdeg := hle.trans (m.ncard_rootSet_le E)
  have hlc : ¬ (p : ℤ) ∣ P.leadingCoeff := by
    intro h
    have hP : P ≠ 0 := by rintro h; simp [h] at hpos
    have hn := Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)
    have hnat : p ∣ P.leadingCoeff.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
    exact hout (Finset.mem_union_right _ (Finset.mem_Iic.mpr
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hnat)))
  have hlc' : (Int.castRingHom (ZMod p)) P.leadingCoeff ≠ 0 :=
    fun h => hlc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have heq : g.natDegree = P.natDegree := natDegree_map_eq_iff.mpr (Or.inl hlc')
  have hg : g ≠ 0 := by intro h; rw [h, natDegree_zero] at heq; omega
  have hdiv := minpoly.dvd (ZMod p) (v x) (hroot x)
  exact ⟨p, hp, havoid, hlc,
    (associated_of_dvd_of_natDegree_le hdiv hg (heq ▸ hmdeg)).irreducible hm⟩
end SunPrimeSpecialization
namespace SunTame
open NumberField IsDedekindDomain
open scoped Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem unramified {p : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
    (p : 𝓞 M) ∉ (Q.under (𝓞 M)) ^ 2 := by
  let P := Ideal.span {(p : ℤ)}
  let I := Q.inertia Gal(L/ℚ)
  let M := IntermediateField.fixedField I
  let q := Q.under (𝓞 M)
  let : q.IsMaximal := Ideal.IsMaximal.under _ Q
  let : q.LiesOver P := Ideal.LiesOver.tower_bot Q q P
  let : Field (ℤ ⧸ P) := Ideal.Quotient.field _
  let : Field (𝓞 M ⧸ q) := Ideal.Quotient.field _
  have hI : Nat.card I = Q.ramificationIdx ℤ := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx P Q Gal(L/ℚ)]
    exact Ideal.card_inertia_eq_ramificationIdxIn P Q
  have htop : Q.inertia Gal(L/M) = ⊤ := by
    let e := IntermediateField.subgroupEquivAlgEquiv I
    apply top_unique
    intro g _
    obtain ⟨σ,rfl⟩ := e.surjective g
    intro x
    exact σ.prop x
  have hM : Nat.card I = Q.ramificationIdx (𝓞 M) := by
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx q Q Gal(L/M),
      ← Ideal.card_inertia_eq_ramificationIdxIn q Q (G := Gal(L/M)), htop, Subgroup.card_top]
    exact Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv I).toEquiv
  rw [Ideal.ramificationIdx_tower q Q, ← hM] at hI
  have he : q.ramificationIdx ℤ = 1 := (mul_eq_right₀ (Nat.card_pos (α := I)).ne').mp hI.symm
  have hP : P ≠ ⊥ := by simpa [P] using (Fact.out : p.Prime).ne_zero
  have hmap : P.map (algebraMap ℤ (𝓞 M)) ≤ q :=
    Ideal.map_le_iff_le_comap.mpr (le_of_eq (q.over_def P))
  change (p : 𝓞 M) ∉ q ^ 2
  intro hp
  refine (Ideal.ramificationIdx'_ne_one_iff hmap).mpr ?_ ((Ideal.ramificationIdx'_eq_ramificationIdx P q hP).trans he)
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  simpa only [map_natCast, map_intCast, Int.cast_natCast, algebraMap_int_eq, Int.coe_castRingHom] using hp
end SunTame
namespace SunTame
open Polynomial Finset OeisA217785
open SunBasic

lemma split_eval {L : Type} [Field L] [Algebra ℚ L] {f : ℚ[X]} (hs : f.Separable)
    (hsp : (f.map (algebraMap ℚ L)).Splits) (a : L) :
    aeval a f = (f.map (algebraMap ℚ L)).leadingCoeff * ∏ i : f.rootSet L, (a - i.val) := by
  classical
  rw [aeval_def, ← eval_map, hsp.eval_eq_prod_roots]
  congr 1
  rw [← Finset.prod_subtype (f.aroots L).toFinset
    (show ∀ i, i ∈ (f.aroots L).toFinset ↔ i ∈ f.rootSet L by simp [rootSet_def]) (fun i => a - i)]
  rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (show (f.aroots L).Nodup from nodup_roots hs.map)]

lemma series_values {L : Type} [Field L] [CharZero L] (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    aeval (0 : L) f = 1 ∧ 2 * aeval (1 : L) f = ((n : L)+1) * (n+2) := by
  dsimp only
  rw [rational_form, map_sum, map_sum]
  constructor
  · rw [sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [zero_pow hb]
    · simp
  · simp only [map_mul, aeval_C, map_pow, aeval_X, one_pow, mul_one,
      Nat.cast_add, Nat.cast_one]
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring

lemma translated_product {L : Type} [Field L] [CharZero L] (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    (f.map (algebraMap ℚ L)).Splits →
    2 * (∏ i : f.rootSet L, (1 - i.val⁻¹)) = ((n : L)+2) * (n+1) := by
  classical
  intro f hsp
  obtain ⟨hz,ho⟩ := series_values (L := L) n
  change aeval (0 : L) f = 1 at hz
  change 2 * aeval (1 : L) f = _ at ho
  have hs : f.Separable := separable n
  have he (i : f.rootSet L) : (1 - i.val⁻¹) * (0 - i.val) = 1 - i.val := by
    have hi : i.val ≠ 0 := by
      intro hi
      have hv := (mem_rootSet.mp i.prop).2
      rw [hi, hz] at hv
      exact one_ne_zero hv
    field_simp
    ring
  rw [split_eval hs hsp] at hz ho
  have hv := congrArg (fun t => 2 * ((∏ i : f.rootSet L, (1 - i.val⁻¹)) * t)) hz
  rw [mul_one, mul_left_comm (∏ i : f.rootSet L, (1 - i.val⁻¹)), ← prod_mul_distrib] at hv
  rw [← hv]
  simp_rw [he]
  rw [mul_comm ((n : L)+2)]
  exact ho
end SunTame
namespace SunTame
open Polynomial Finset NumberField OeisA217785
open SunBasic

lemma translated_equation {L : Type} [Field L] [CharZero L] {n : ℕ} (r : L)
    (hr : aeval r ((polyS n).map (Int.castRingHom ℚ)) = 0) :
    1 - r⁻¹ ≠ 0 ∧ (1 - (1 - r⁻¹))^(n+2) = 1 - ((n+2 : ℕ) : L)*(1 - r⁻¹) := by
  obtain ⟨hz,ho⟩ := series_values (L := L) n
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact one_ne_zero (hz.symm.trans hr)
  constructor
  · intro h
    have hr1 : r = 1 := inv_eq_one.mp (sub_eq_zero.mp h).symm
    rw [hr1] at hr
    rw [hr, mul_zero] at ho
    have h1 : (n : L) + 1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
    have h2 : (n : L) + 2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    exact mul_ne_zero h1 h2 ho.symm
  · have h := closed_form (R := ℚ) n
    rw [← rational_form] at h
    have hv := congrArg (aeval r) h
    simp only [map_mul, hr, mul_zero, map_add, map_sub, map_one, map_pow, aeval_X,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_ofNat, map_natCast] at hv
    rw [sub_sub_cancel, inv_pow]
    apply mul_left_cancel₀ (pow_ne_zero (n+2) hr0)
    rw [mul_inv_cancel₀ (pow_ne_zero _ hr0)]
    push_cast
    simp only [pow_succ] at hv ⊢
    field_simp
    linear_combination -hv
end SunTame
namespace SunCycles
open MulAction Equiv Equiv.Perm
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)}

lemma conjugate_mem {g : Perm A} (hg : g ∈ G)
    (hm : IsMultiplyPretransitive G A g.support.card) (s : Perm A) :
    s * g * s⁻¹ ∈ G := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe g.support)).symm
  let x := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ g.support))
  obtain ⟨h,he⟩ := exists_smul_eq G x (s • x)
  have hd : Disjoint (s⁻¹ * h.val) g := by
    intro a
    by_cases ha : g a = a
    · exact Or.inr ha
    left
    obtain ⟨i,hi⟩ := e.surjective ⟨a,mem_support.mpr ha⟩
    have hxi : x i = a := congrArg Subtype.val hi
    have hh : h.val (x i) = s (x i) :=
      congrArg (fun t : Fin g.support.card ↪ A => t i) he
    rw [mul_apply, ← hxi, hh]
    exact s.symm_apply_apply _
  have eq : s * g * s⁻¹ = h.val * g * h.val⁻¹ := by
    have hh := hd.commute.eq
    calc
      _ = s * (g * (s⁻¹ * h.val)) * h.val⁻¹ := by group
      _ = _ := by rw [← hh]; group
  rw [eq]
  exact G.mul_mem (G.mul_mem h.prop hg) (G.inv_mem h.prop)

lemma short_cycle {g : Perm A} (hG : IsPreprimitive G A) (hg : g ∈ G) (hc : g.IsCycle)
    (hp : g.support.card.Prime) (hs : 2 * g.support.card ≤ Nat.card A + 1) :
    alternatingGroup A ≤ G := by
  classical
  have hp2 := hp.two_le
  let k := Nat.card A - g.support.card - 1
  have hk : k + 1 + g.support.card = Nat.card A := by unfold k; omega
  have hm : IsMultiplyPretransitive G A (k+2) := by
    suffices IsMultiplyPreprimitive G A (k+2) from
      IsMultiplyPreprimitive.isMultiplyPretransitive ..
    apply hG.isMultiplyPreprimitive (s := (g.supportᶜ : Set A))
    · apply Nat.add_left_cancel (n := g.support.card)
      rw [← Set.ncard_coe_finset, Set.ncard_add_ncard_compl, Set.ncard_coe_finset]
      omega
    · omega
    have := isPretransitive_of_isCycle_mem hc hg
    apply IsPreprimitive.of_prime_card
    convert! hp
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply congr_arg
    ext x
    simp [SubMulAction.mem_ofFixingSubgroup_iff]
  have ht : IsMultiplyPretransitive G A g.support.card :=
    isMultiplyPretransitive_of_le (n := k+2) (by omega) (by omega)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hp.pos
  obtain ⟨b, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show g.support.card < (Finset.univ : Finset A).card by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega)
  have hb' := notMem_support.mp hb.2
  have hcj := G.mul_mem (conjugate_mem hg ht (swap b a)) (G.inv_mem hg)
  rw [swap_inv, mul_assoc _ g (swap b a), mul_swap_eq_swap_mul, hb', ← mul_assoc, mul_inv_cancel_right] at hcj
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG _ hcj
  apply isThreeCycle_swap_mul_swap_same
  · exact fun h => hb.2 (h.symm ▸ ha)
  · exact fun h => hb.2 (h.symm ▸ apply_mem_support.mpr ha)
  · exact (mem_support.mp ha).symm
end SunCycles
namespace SunCycles
open MulAction Equiv Equiv.Perm Polynomial
variable {A : Type} [Fintype A] [DecidableEq A]

lemma full_cycle {G : Subgroup (Perm A)} (ha : alternatingGroup A ≤ G)
    (hn : 2 ≤ Fintype.card A) (hs : Even (Fintype.card A) → ¬ G ≤ alternatingGroup A) :
    ∃ g ∈ G, g.IsCycleOn (Finset.univ : Finset A) := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨g,hg,_⟩ := Finset.exists_cycleOn (Finset.univ : Finset A)
  refine ⟨g, ?_, hg⟩
  by_cases he : Even (Fintype.card A)
  · by_cases h : g ∈ alternatingGroup A
    · exact ha h
    obtain ⟨s,hs',ho⟩ := Set.not_subset.mp (hs he)
    have hm : s⁻¹ * g ∈ alternatingGroup A := by
      rw [Subgroup.mul_mem_iff_of_index_two alternatingGroup.index_eq_two,
        Subgroup.inv_mem_iff]
      exact iff_of_false ho h
    exact (G.mul_mem_cancel_left (G.inv_mem hs')).mp (ha hm)
  · have hnt : (↑(Finset.univ : Finset A) : Set A).Nontrivial := by
      simpa using (Set.nontrivial_univ (α := A))
    have hm (a : A) : g a ≠ a := hg.apply_ne hnt (Finset.mem_univ _)
    have hc : g.IsCycle := by
      obtain ⟨a⟩ := (inferInstance : Nonempty A)
      exact ⟨a,hm a,fun b _ => hg.2 (Finset.mem_univ a) (Finset.mem_univ b)⟩
    have hsup : g.support = Finset.univ :=
      Finset.eq_univ_of_forall fun a => mem_support.mpr (hm a)
    apply ha
    rw [mem_alternatingGroup, hc.sign, hsup, Finset.card_univ,
      (Nat.not_even_iff_odd.mp he).neg_one_pow, neg_neg]

omit [DecidableEq A] in
lemma lift_cycle {B : Type} [Group B] [MulAction B A] {g : Perm A}
    (hg : g ∈ (MulAction.toPermHom B A).range) (hc : g.IsCycleOn (Finset.univ : Finset A)) :
    ∃ σ : B, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  obtain ⟨σ,rfl⟩ := hg
  refine ⟨σ, fun x y => ?_⟩
  obtain ⟨j, _, hj⟩ := hc.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
  rw [← map_pow] at hj
  exact ⟨j,hj⟩

lemma prime_cycle (f : ℚ[X]) (hi : Irreducible f) (hp : f.natDegree.Prime) :
    ∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y := by
  classical
  let A := f.rootSet f.SplittingField
  let : Fact f.natDegree.Prime := ⟨hp⟩
  obtain ⟨σ,hσ⟩ := exists_prime_orderOf_dvd_card' _ (Gal.prime_degree_dvd_card hi hp)
  let rep := MulAction.toPermHom f.Gal A
  have hrep : Function.Injective rep := by
    rw [injective_iff_map_eq_one]
    intro g he
    ext (x hx)
    exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp he ⟨x,hx⟩)
  let π := rep σ
  have hord : orderOf π = f.natDegree := (orderOf_injective rep hrep σ).trans hσ
  have hc : Fintype.card A = f.natDegree :=
    card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)
  have hcy := isCycle_of_prime_order'' (hc ▸ hp) (hord.trans hc.symm)
  have hsupp : π.support = Finset.univ :=
    Finset.eq_univ_of_card _ (hcy.orderOf.symm.trans (hord.trans hc.symm))
  have hset : {x | π x ≠ x} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact mem_support.mp (hsupp ▸ Finset.mem_univ x)
  apply lift_cycle (g := π) ⟨σ,rfl⟩
  simpa [hset] using hcy.isCycleOn
end SunCycles
namespace SunSign
open Polynomial Finset Matrix Equiv.Perm
variable {n : ℕ} {L : Type} [Field L]

lemma vandermonde_square (r : Fin n → L) :
    (vandermonde r).det ^ 2 = (-1 : L)^(n * (n-1) / 2) *
      ∏ i, ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (r i - r j) := by
  have hsum : ∑ i : Fin n, (Ioi i).card = n * (n-1) / 2 := by
    simp_rw [Fin.card_Ioi]
    rw [← Finset.sum_range (f := fun i => n - 1 - i), ← sum_range_id]
    exact sum_range_reflect (fun i => i) n
  rw [det_vandermonde, ← hsum, ← prod_pow_eq_pow_sum,
    ← prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j => r j - r i), ← prod_mul_distrib,
    ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_const, ← prod_mul_distrib, ← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  ring

lemma deriv_at_node (r : Fin n → L) (c : L) (i : Fin n) :
    (derivative (C c * ∏ j, (X - C (r j)))).eval (r i) =
      c * ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (r i - r j) := by
  rw [derivative_C_mul, derivative_prod_finset, eval_mul, eval_C, eval_finsetSum,
    sum_eq_single i]
  · simp only [derivative_X_sub_C, mul_one, eval_prod, eval_sub, eval_X, eval_C,
      Finset.compl_singleton]
  · intro j _ hj
    rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,mem_univ i⟩), zero_mul]
    simp
  · simp
open scoped Classical

lemma determinant_fixed [CharZero L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (f : ℚ[X]) (e : Fin n ≃ f.rootSet L)
    (he : ∀ σ : Gal(L/ℚ), sign (MulAction.toPermHom Gal(L/ℚ) (f.rootSet L) σ) = 1) :
    ∃ d : ℚ, algebraMap ℚ L d = (vandermonde fun i => (e i).val).det := by
  classical
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  let π := MulAction.toPermHom Gal(L/ℚ) (f.rootSet L) σ
  let τ := (e.trans π).trans e.symm
  have hτ (i : Fin n) : e (τ i) = π (e i) := e.apply_symm_apply _
  have hsign : sign τ = 1 := (sign_eq_sign_of_equiv τ π e hτ).trans (he σ)
  let M := vandermonde fun i => (e i).val
  have hmat : M.map σ = M.submatrix τ id := by
    ext i j
    simp only [M, Matrix.map_apply, vandermonde_apply, submatrix_apply, id_eq, hτ, map_pow]
    rfl
  change σ.toRingHom M.det = M.det
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  change (M.map σ).det = _
  rw [hmat, det_permute, hsign]
  simp
end SunSign
namespace SunSign
open Polynomial Finset OeisA217785
open SunBasic
variable {L : Type} [Field L] [CharZero L]

lemma sparse_derivative {n : ℕ} (r : L)
    (hr : aeval r ((polyS n).map (Int.castRingHom ℚ)) = 0) (hr1 : r ≠ 1) :
    (r-1) * aeval r (derivative ((polyS n).map (Int.castRingHom ℚ))) =
      ((n : L)+1) * (n+2) * r^n := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  have h := closed_form (R := ℚ) n
  rw [← rational_form] at h
  have hd : derivative ((1-X)^2*f) =
      C ((n+1 : ℕ) : ℚ) * C ((n+2 : ℕ) : ℚ) * X^n * (X-1) := by
    unfold f
    rw [h, derivative_add, derivative_sub, derivative_one, derivative_C_mul, derivative_C_mul,
      derivative_X_pow_succ, show n+2 = (n+1)+1 by omega, derivative_X_pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, pow_succ]
    ring
  have he := congrArg (aeval r) hd
  change aeval r f = 0 at hr
  rw [derivative_mul] at he
  simp only [map_add, map_mul, hr, mul_zero, zero_add, map_pow, aeval_X, map_sub, map_one,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_ofNat, map_natCast] at he
  apply mul_right_cancel₀ (sub_ne_zero.mpr hr1)
  change (r-1) * aeval r (derivative f) * (r-1) = _
  linear_combination he

lemma node_factorization (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    (f.map (algebraMap ℚ L)).Splits → ∀ e : Fin n ≃ f.rootSet L,
    f.map (algebraMap ℚ L) = C ((n : L)+1) * ∏ j, (X - C (e j).val) := by
  intro f hsp e
  have hc : (f.map (algebraMap ℚ L)).leadingCoeff = (n : L) + 1 := by
    rw [← coeff_natDegree, natDegree_map_eq_of_injective (algebraMap ℚ L).injective]
    unfold f
    rw [natDegree_map_eq_of_injective Int.cast_injective, exact_degree, coeff_map,
      coeff_map, top_coefficient]
    simp
  apply Polynomial.funext
  intro a
  rw [eval_map, ← aeval_def, SunTame.split_eval (separable n) hsp a, hc, eval_mul, eval_C,
    eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  exact congrArg _ (Fintype.prod_equiv e (fun i => a - (e i).val) (fun x => a - x.val)
    (fun _ => rfl)).symm
end SunSign
namespace SunSign
open Polynomial Finset Matrix OeisA217785
variable {L : Type} [Field L] [CharZero L]

set_option maxHeartbeats 800000 in
lemma discriminant_identity {n : ℕ} (hn : Even n) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    (f.map (algebraMap ℚ L)).Splits → ∀ e : Fin n ≃ f.rootSet L,
    ((n : L)+2)/2 * ((-1 : L)^(n * (n-1) / 2) *
      (vandermonde fun i => (e i).val).det^2) = (((n : L)+2)/(n+1))^n := by
  classical
  intro f hsp e
  let r (i : Fin n) := (e i).val
  have hfac : f.map (algebraMap ℚ L) = C ((n : L)+1) * ∏ j, (X - C (r j)) :=
    node_factorization n hsp e
  have hval (a : L) : aeval a f = ((n : L)+1) * ∏ j, (a - r j) := by
    rw [aeval_def, ← eval_map, hfac, eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
  have h₁ : (n : L)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have h₂ : (n : L)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  obtain ⟨hz,ho⟩ := SunTame.series_values (L := L) n
  change aeval (0 : L) f = 1 at hz
  change 2 * aeval (1 : L) f = _ at ho
  have hr (i : Fin n) : aeval (r i) f = 0 := (mem_rootSet.mp (e i).prop).2
  have hr1 (i : Fin n) : r i ≠ 1 := by
    intro hi
    have ht := hr i
    rw [hi] at ht
    rw [ht, mul_zero] at ho
    exact mul_ne_zero h₁ h₂ ho.symm
  have hv (i : Fin n) : (r i - 1) * (∏ j ∈ ({i}ᶜ : Finset (Fin n)), (r i - r j)) =
      ((n : L)+2) * (r i)^n := by
    have hd := sparse_derivative (n := n) (r i) (hr i) (hr1 i)
    change (r i - 1) * aeval (r i) (derivative f) = _ at hd
    rw [aeval_def, ← eval_map, ← derivative_map, hfac, deriv_at_node r] at hd
    apply mul_left_cancel₀ h₁
    linear_combination hd
  rw [hval] at hz ho
  have hneg (w : Fin n → L) : ∏ j, -w j = ∏ j, w j := by
    simp only [fun j => neg_eq_neg_one_mul (w j), prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      hn.neg_one_pow, one_mul]
  simp only [zero_sub, hneg r] at hz
  have hp : ∏ j, r j = ((n : L)+1)⁻¹ := eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans hz)
  have hq : ∏ j, (r j - 1) = ((n : L)+2) / 2 := by
    simp_rw [← neg_sub (1 : L) (r _)]
    rw [hneg (fun j => 1 - r j)]
    apply mul_left_cancel₀ h₁
    apply mul_left_cancel₀ (two_ne_zero (α := L))
    rw [ho]
    ring
  have ht := prod_congr (s₁ := univ) rfl fun i _ => hv i
  rw [prod_mul_distrib, prod_mul_distrib, hq, prod_const, card_univ, Fintype.card_fin,
    prod_pow, hp, ← mul_pow, ← div_eq_mul_inv] at ht
  rw [← ht, vandermonde_square, ← mul_assoc ((-1 : L) ^ _), ← pow_two, pow_right_comm,
    neg_one_sq, one_pow, one_mul]
end SunSign
namespace SunSign

lemma exceptional {n : ℕ} (hn : 0 < n) (he : Even n) (d : ℚ)
    (h : ((n : ℚ)+2)/2 * ((-1 : ℚ)^(n * (n-1) / 2) * d^2) =
      (((n : ℚ)+2)/(n+1))^n) :
    ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) := by
  obtain ⟨m,hm⟩ := he
  rw [← two_mul] at hm
  have hpos : 0 < (((n : ℚ)+2)/(n+1))^n := by positivity
  have hh : n * (n-1) / 2 = m * (n-1) := by
    conv_lhs => lhs; lhs; rw [hm]
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hodd : Odd (n-1) := ⟨m-1, by omega⟩
  rw [hh, pow_mul, pow_right_comm, hodd.neg_one_pow] at h
  have hem : Even m := by
    by_contra ho
    rw [(Nat.not_even_iff_odd.mp ho).neg_one_pow] at h
    have hle : ((n : ℚ)+2)/2 * (-1 * d^2) ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith [sq_nonneg d])
    exact hpos.not_ge (h ▸ hle)
  rw [hem.neg_one_pow, one_mul] at h
  have hd : d ≠ 0 := by
    intro hd
    rw [hd, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    exact hpos.ne h
  have hhalf : ((n : ℚ)+2)/2 = ↑(m+1 : ℕ) := by rw [hm]; push_cast; ring
  rw [hhalf] at h
  let a := ((n : ℚ)+2)/(n+1)
  have hs : IsSquare ((m+1 : ℕ) : ℚ) := by
    refine ⟨a^m / d, ?_⟩
    rw [← pow_two, div_pow, ← pow_mul, mul_comm m, ← hm]
    exact (eq_div_iff (pow_ne_zero 2 hd)).mpr h
  obtain ⟨k,hk⟩ := Rat.isSquare_natCast_iff.mp hs
  have hkodd : Odd k := by
    by_contra ho
    have hev := (Nat.not_odd_iff_even.mp ho).mul_right k
    rw [← hk] at hev
    exact (Nat.not_even_iff_odd.mpr (hem.add_odd odd_one)) hev
  obtain ⟨j,rfl⟩ := hkodd
  refine ⟨j, ?_, ?_⟩
  · by_contra! hj
    have : j = 0 := by omega
    rw [this] at hk
    omega
  · nlinarith
end SunSign
namespace SunBlocks
open NumberField
open scoped Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {A : Type}
    [Fintype A] [MulAction Gal(L/ℚ) A]

omit [IsGalois ℚ L] [Fintype A] in
lemma fixed_product (Q : Ideal (𝓞 L)) (x : A → 𝓞 L)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (s : Finset A)
    (hinv : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s) :
    let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
    ∃ y : 𝓞 M, algebraMap (𝓞 M) (𝓞 L) y = ∏ i ∈ s, x i := by
  classical
  let I := Q.inertia Gal(L/ℚ)
  let M := IntermediateField.fixedField I
  let b := ∏ i ∈ s, x i
  have hb : (b : L) ∈ M := by
    apply (IntermediateField.mem_fixedField_iff I _).mpr
    intro σ hσ
    suffices h : σ • b = b from congrArg (fun y : 𝓞 L => (y : L)) h
    unfold b
    rw [Finset.smul_prod']
    apply Finset.prod_bij (fun i _ => σ • i)
    · exact fun i hi => (hinv σ hσ i).mpr hi
    · exact fun _ _ _ _ hij => MulAction.injective σ hij
    · intro j hj
      exact ⟨σ⁻¹ • j, (hinv σ⁻¹ (I.inv_mem hσ) j).mpr hj, smul_inv_smul σ j⟩
    · intro i _
      exact (he σ i).symm
  let m : M := ⟨b,hb⟩
  have hm : IsIntegral ℤ m := by
    exact (isIntegral_algebraMap_iff (algebraMap M L).injective).mp b.prop
  let y : 𝓞 M := ⟨m,hm⟩
  exact ⟨y,rfl⟩

lemma order_equation {R : Type} [CommRing R] [IsDedekindDomain R] (P : Ideal R) [P.IsPrime]
    {p k : ℕ} (hp : (p : R) ∈ P) (hp2 : (p : R) ∉ P^2) (x y z : R)
    (hx : x ∉ P) (hz : z ∉ P) (he : x * y^p = (p : R)^k * z) : p ∣ k := by
  have hP : Prime P := Ideal.prime_of_isPrime (fun h => hp2 (by simpa [h] using hp)) inferInstance
  have hv : emultiplicity P (Ideal.span {(p : R)}) = ↑(1 : ℕ) := by
    rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
      Ideal.span_singleton_le_iff_mem, pow_one]
    exact ⟨hp,hp2⟩
  have hu (a : R) (ha : a ∉ P) : emultiplicity P (Ideal.span {a}) = 0 := by
    rwa [emultiplicity_eq_zero, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  have hm := congrArg (fun a : R => emultiplicity P (Ideal.span {a})) he
  simp only [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
    emultiplicity_mul hP, emultiplicity_pow hP, hu x hx, hv, hu z hz, Nat.cast_one,
    zero_add, add_zero, mul_one] at hm
  have hh := congrArg ENat.toNat hm
  rw [ENat.toNat_mul, ENat.toNat_natCast, ENat.toNat_natCast] at hh
  exact ⟨_,hh.symm⟩

omit [Fintype A] in
lemma orbit_divides {p : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (x y z : A → 𝓞 L)
    (hex : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hey : ∀ (σ : Gal(L/ℚ)) (i : A), y (σ • i) = σ • y i)
    (hez : ∀ (σ : Gal(L/ℚ)) (i : A), z (σ • i) = σ • z i)
    (s : Finset A) (hi : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s)
    (hc : ∀ i ∈ s, x i ∉ Q ∧ z i ∉ Q ∧ x i * y i ^ p = p * z i) :
    p ∣ s.card := by
  classical
  let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
  let P := Q.under (𝓞 M)
  let : P.IsMaximal := Ideal.IsMaximal.under _ Q
  have hp : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨a,ha⟩ := fixed_product Q x hex s hi
  obtain ⟨b,hb⟩ := fixed_product Q y hey s hi
  obtain ⟨c,hc'⟩ := fixed_product Q z hez s hi
  refine order_equation P ((Ideal.mem_under _ _).mpr (by simpa using hp))
    (SunTame.unramified (p := p) Q) a b c ?_ ?_ ?_
  · rw [Ideal.mem_under, ha]
    exact fun h => (Ideal.IsPrime.prod_mem_iff.mp h).elim fun i h => (hc i h.1).1 h.2
  · rw [Ideal.mem_under, hc']
    exact fun h => (Ideal.IsPrime.prod_mem_iff.mp h).elim fun i h => (hc i h.1).2.1 h.2
  · apply FaithfulSMul.algebraMap_injective (𝓞 M) (𝓞 L)
    rw [map_mul,map_pow,ha,hb,map_mul,map_pow,map_natCast,hc',← Finset.prod_pow,
      ← Finset.prod_mul_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i h => (hc i h).2.2
open scoped Classical

lemma one_side {p : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (x : A → 𝓞 L)
    (hex : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (s : Finset A) (hi : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s)
    (c d : ℕ) (hd : (d : 𝓞 L) ∉ Q)
    (he : (c : 𝓞 L) * (∏ i, x i) = (p : 𝓞 L) * d) :
    (∀ i ∈ s, x i ∉ Q) ∨ (∀ i ∈ sᶜ, x i ∉ Q) := by
  classical
  let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
  let P := Q.under (𝓞 M)
  let : P.IsMaximal := Ideal.IsMaximal.under _ Q
  have hp : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨a,ha⟩ := fixed_product Q x hex s hi
  obtain ⟨b,hb⟩ := fixed_product Q x hex sᶜ (by
    intro σ hσ i
    rw [Finset.mem_compl, Finset.mem_compl, hi σ hσ])
  have hab : (c : 𝓞 M) * (a*b) = (p : 𝓞 M) * d := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) (𝓞 L)
    rw [map_mul,map_natCast,map_mul,ha,hb,Finset.prod_mul_prod_compl,map_mul,map_natCast,
      map_natCast]
    exact he
  by_contra! hf
  obtain ⟨⟨i,hi',hx⟩,j,hj,hy⟩ := hf
  have hpa : a ∈ P := (Ideal.mem_under _ _).mpr (by
    rw [ha]; exact Q.mem_of_dvd (Finset.dvd_prod_of_mem x hi') hx)
  have hpb : b ∈ P := (Ideal.mem_under _ _).mpr (by
    rw [hb]; exact Q.mem_of_dvd (Finset.dvd_prod_of_mem x hj) hy)
  have hmem : (p : 𝓞 M) * d ∈ P^2 := by
    rw [← hab,sq]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hpa hpb)
  have hpP : (p : 𝓞 M) ∈ P := (Ideal.mem_under _ _).mpr (by simpa using hp)
  have hdP : (d : 𝓞 M) ∉ P := by rw [Ideal.mem_under,map_natCast]; exact hd
  have hP : Prime P := Ideal.prime_of_isPrime (by
    have hne := SunTame.unramified (p := p) Q
    change (p : 𝓞 M) ∉ P^2 at hne
    intro hh
    exact hne (by simpa [hh] using hpP)) inferInstance
  have hd' : ¬P ∣ Ideal.span {(d : 𝓞 M)} := by
    rwa [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  apply SunTame.unramified (p := p) Q
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
  apply hP.pow_dvd_of_dvd_mul_right _ hd'
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hmem
end SunBlocks
namespace SunBlocks
open Finset
variable {R : Type} [CommRing R]

lemma freshman {p : ℕ} (hp : p.Prime) (y : R) :
    ∃ t : R, (y+1)^p = y^p + 1 + p*(y*t) := by
  let b (k : ℕ) := p.choose (k+1) / p
  have hb (k : ℕ) (hk : k < p-1) : p * b k = p.choose (k+1) :=
    Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) (by omega))
  let t : R := ∑ k ∈ range (p-1), y^k * (b k : R)
  have ht : (p : R)*(y*t) = ∑ k ∈ range (p-1), y^(k+1) * (p.choose (k+1) : R) := by
    unfold t
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← hb k (mem_range.mp hk), Nat.cast_mul, pow_succ]
    ring
  refine ⟨t,?_⟩
  rw [ht,add_pow]
  simp only [one_pow, mul_one]
  conv_lhs => arg 1; rw [show p+1 = (p-1+1)+1 by have := hp.pos; omega]
  rw [sum_range_succ, sum_range_succ', Nat.sub_add_cancel hp.pos, Nat.choose_self,
    Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
  ring

lemma root_identity {p m : ℕ} (hp : p.Prime) (r u : R)
    (hr : r * ((r^m)^p - 1) = p * (u * (r - 1))) :
    ∃ z : R, r * (r^m - 1)^p = p * z ∧
      ∀ (Q : Ideal R), Q.IsPrime → (p : R) ∈ Q → u ∉ Q →
        r ∉ Q → r-1 ∉ Q → z ∉ Q := by
  obtain ⟨t,ht⟩ := freshman hp (r^m - 1)
  rw [sub_add_cancel] at ht
  let z := u*(r-1) - r*((r^m-1)*t)
  have he : r * (r^m-1)^p = p * z := by
    unfold z
    rw [ht] at hr
    linear_combination hr
  refine ⟨z,he,?_⟩
  intro Q hQ hqp hqm hqr hq1 hz
  have hmem : r * (r^m-1)^p ∈ Q := he.symm ▸ Ideal.mul_mem_right _ _ hqp
  have hpow := (hQ.mem_or_mem hmem).resolve_left hqr
  have hy := hQ.mem_of_pow_mem p hpow
  have hsum : z + r*((r^m-1)*t) ∈ Q :=
    Q.add_mem hz (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hy))
  rw [show z + r*((r^m-1)*t) = u*(r-1) by unfold z; ring] at hsum
  exact hq1 ((hQ.mem_or_mem hsum).resolve_left hqm)

lemma unique_zero [IsDomain R] (Q : Ideal R) [hQ : Q.IsPrime] {N : ℕ} (hn : 0 < N)
    (hN : (N : R) ∈ Q) (a b : R) (ha : a ∈ Q) (hb : b ∈ Q)
    (hea : a^(N+1) = ((N : R)+1)*a - N) (heb : b^(N+1) = ((N : R)+1)*b - N) :
    a = b := by
  by_contra h
  let s := ∑ i ∈ range (N+1), a^i * b^(N+1-1-i)
  have hs : s = (N : R)+1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    unfold s
    rw [geom_sum₂_mul, hea, heb]
    ring
  have ht : s ∈ Q := by
    apply Q.sum_mem
    intro i hi
    by_cases h0 : i = 0
    · subst i
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hb _ (by omega))
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ ha _ (by omega))
  rw [hs] at ht
  have h1 : (1 : R) ∈ Q := by simpa using Q.sub_mem ht hN
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h1)
end SunBlocks
namespace SunBlocks
open NumberField
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [MulAction Gal(L/ℚ) A]

lemma ordinary {p m : ℕ} [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] {u : A → 𝓞 L}
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hm : ∀ i, x i ∉ Q → u i ∉ Q)
    (hr : ∀ i, x i * ((x i ^ m)^p - 1) = p * (u i * (x i - 1)))
    (s : Finset A) (hi : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s)
    (hc : ∀ i ∈ s, x i ∉ Q ∧ 1-x i ∉ Q) : p ∣ s.card := by
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  choose z hz hu using fun i => root_identity hp.out (x i) (u i) (hr i)
  let y (i : A) := x i ^ m - 1
  have hey (σ : Gal(L/ℚ)) (i : A) : y (σ • i) = σ • y i := by
    unfold y
    rw [he]
    apply Subtype.ext
    change (σ (x i : L))^m - 1 = σ ((x i : L)^m - 1)
    simp
  have hez (σ : Gal(L/ℚ)) (i : A) : z (σ • i) = σ • z i := by
    apply mul_left_cancel₀ (show (p : 𝓞 L) ≠ 0 by exact_mod_cast hp.out.ne_zero)
    rw [← hz]
    change x (σ • i) * y (σ • i) ^ p = _
    rw [he, hey]
    have h : (x i : L) * (y i : L)^p = (p : L) * (z i : L) := by
      change ((x i * y i^p : 𝓞 L) : L) = _
      rw [show x i * y i^p = p * z i from hz i]
      simp
    apply Subtype.ext
    have t := congrArg σ h
    rw [map_mul, map_pow, map_mul, map_natCast] at t
    change σ (x i : L) * σ (y i : L)^p = (((p : 𝓞 L) : L) * σ (z i : L))
    simpa using t
  apply orbit_divides Q x y z he hey hez s hi
  intro i h
  obtain ⟨hx,h1⟩ := hc i h
  have h' : x i - 1 ∉ Q := by
    intro h'
    exact h1 (by simpa using Q.neg_mem h')
  exact ⟨hx,hu i Q hQ.isPrime hpQ (hm i hx) hx h',hz i⟩

omit [IsGalois ℚ L] in
lemma inertia_mem (Q : Ideal (𝓞 L)) (σ : Gal(L/ℚ)) (hσ : σ ∈ Q.inertia Gal(L/ℚ))
    (x : 𝓞 L) : σ • x ∈ Q ↔ x ∈ Q := by
  have h : σ • x - x ∈ Q := hσ x
  exact ⟨fun hy => by simpa using Q.sub_mem hy h,fun hx => by simpa using Q.add_mem h hx⟩
end SunBlocks
namespace SunBlocks
open Polynomial NumberField OeisA217785 Finset
open SunBasic

lemma reciprocal_eq {L : Type} [Field L] [CharZero L] {n : ℕ} (r : L)
    (hr : aeval r ((polyS n).map (Int.castRingHom ℚ)) = 0) :
    r⁻¹^(n+2) = (((n+1 : ℕ) : L)+1)*r⁻¹ - ((n+1 : ℕ) : L) := by
  have he := (SunTame.translated_equation r hr).2
  rw [sub_sub_cancel] at he
  push_cast at he ⊢
  linear_combination he

lemma integral_recip {L : Type} [Field L] (x : L) {N : ℕ} (hn : 0 < N)
    (hx : x^(N+1) = ((N : L)+1)*x - N) : IsIntegral ℤ x := by
  let g : ℤ[X] := C ((N : ℤ)+1) * X - C (N : ℤ)
  have hd : g.degree < ↑(N+1) := by
    apply degree_le_natDegree.trans_lt
    suffices g.natDegree ≤ 1 by exact_mod_cast (show g.natDegree < N+1 by omega)
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans natDegree_X.le
    · simp
  refine ⟨_, monic_X_pow_sub hd, ?_⟩
  simp [g,hx]

set_option maxHeartbeats 650000 in
lemma reciprocal_data (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let L := f.SplittingField
    let A := f.rootSet L
    ∃ x : A → 𝓞 L, Function.Injective x ∧
      (∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i) ∧
      (∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) ∧
      (∏ i, -x i) = ((n+1 : ℕ) : 𝓞 L) ∧
      2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) := by
  classical
  intro f L A
  have he (i : A) := reciprocal_eq (n := n) i.val (mem_rootSet.mp i.prop).2
  let x (i : A) : 𝓞 L := ⟨i.val⁻¹, integral_recip _ (Nat.succ_pos n) (he i)⟩
  refine ⟨x,fun i j h => Subtype.ext (inv_injective (congrArg Subtype.val h)),?_,?_,?_,?_⟩
  · intro σ i
    apply Subtype.ext
    change (σ i.val)⁻¹ = σ i.val⁻¹
    exact (map_inv₀ σ i.val).symm
  · intro i
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one]
    exact he i
  · have hlead : (f.map (algebraMap ℚ L)).leadingCoeff = ((n+1 : ℕ) : L) := by
      rw [← coeff_natDegree,natDegree_map_eq_of_injective (algebraMap ℚ L).injective]
      unfold f
      rw [natDegree_map_eq_of_injective Int.cast_injective, exact_degree, coeff_map,
        coeff_map, top_coefficient]
      simp
    have hz : aeval (0 : L) f = 1 := (SunTame.series_values n).1
    replace hz := (SunTame.split_eval (L := L) (f := f) (separable n)
      (SplittingField.splits f) 0).symm.trans hz
    erw [hlead] at hz
    simp only [zero_sub] at hz
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_prod,map_natCast]
    simp only [map_neg]
    change (∏ i : A, -i.val⁻¹) = _
    simp_rw [← inv_neg]
    rw [prod_inv_distrib]
    exact (eq_inv_of_mul_eq_one_left hz).symm
  · apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_mul,map_ofNat,map_prod,map_mul,map_natCast,map_natCast]
    simp only [map_sub,map_one]
    change 2 * (∏ i : A, (1 - i.val⁻¹)) = _
    rw [SunTame.translated_product n (SplittingField.splits f)]
    push_cast
    ring
end SunBlocks
namespace SunResidue
open NumberField IsDedekindDomain Finset
variable {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A] [Nontrivial A]

lemma rescale (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal] (hQ0 : Q ≠ ⊥)
    (x : A → 𝓞 L) (hx : Function.Injective x) :
    ∃ (a b : A) (d : 𝓞 L) (z : A → 𝓞 L), d ≠ 0 ∧ z a - z b ∉ Q ∧
      ∃ t : 𝓞 L, ∀ i j, d * (z i - z j) = t * (x i - x j) := by
  classical
  let v : HeightOneSpectrum (𝓞 L) := ⟨Q,hQ.isPrime,hQ0⟩
  obtain ⟨a,a',haa⟩ := exists_pair_ne A
  let y (i : A) := x i - x a
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun i => v.intValuation (y i)) univ_nonempty
  let d := y b
  have hmax (i : A) : v.intValuation (y i) ≤ v.intValuation d := hb i (mem_univ _)
  have hd : d ≠ 0 := by
    intro h
    have hle := hmax a'
    rw [h,map_zero] at hle
    exact v.intValuation_ne_zero _ (sub_ne_zero.mpr (hx.ne haa.symm)) (nonpos_iff_eq_zero.mp hle)
  let f := algebraMap (𝓞 L) L
  have hfd := (FaithfulSMul.algebraMap_injective (𝓞 L) L).ne hd
  have hlocal (i : A) : ∃ (u : 𝓞 L) (w : Q.primeCompl), d*u = w.val * y i := by
    have hval : v.valuation L (f (y i) / f d) ≤ 1 := by
      rw [map_div₀]
      unfold f
      rw [v.valuation_of_algebraMap,v.valuation_of_algebraMap]
      exact div_le_one_of_le₀ (hmax i) zero_le
    obtain ⟨u,w,hw⟩ := v.exists_primeCompl_mul_eq_of_integer (f (y i) / f d) hval
    refine ⟨u,w,?_⟩
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    change f _ = f _
    rw [map_mul,map_mul,← hw]
    change f d * (f (y i) / f d * f w.val) = _
    rw [map_zero] at hfd
    change f d ≠ 0 at hfd
    field_simp
  choose u w hw using hlocal
  let t := ∏ i, (w i).val
  let z (i : A) := u i * ∏ j ∈ univ.erase i, (w j).val
  have hz (i : A) : d*z i = t*y i := by
    unfold z t
    rw [← mul_assoc, hw, mul_right_comm, mul_prod_erase _ (fun j => (w j).val) (mem_univ i)]
  have hz' (i j : A) : d*(z i - z j) = t*(x i - x j) := by
    rw [mul_sub, hz, hz, ← mul_sub]
    simp [y]
  refine ⟨b,a,d,z,hd,?_,t,hz'⟩
  have he : z b - z a = t := mul_left_cancel₀ hd ((hz' b a).trans (mul_comm _ _))
  rw [he]
  exact fun h => (Ideal.IsPrime.prod_mem_iff.mp h).elim fun i hi => (w i).prop hi.2
end SunResidue
namespace SunResidue
open MulAction Finset
variable {A F G : Type} [Fintype A] [Field F] [Group G] [MulAction G A]

omit [Fintype A] in
lemma residue_injective (w : A → F) (ht : IsPreprimitive G A) (hne : ∃ a b, w a ≠ w b)
    (h : ∀ σ : G, ∃ c : F, c ≠ 0 ∧ ∀ i j, w (σ • i) - w (σ • j) = c * (w i - w j)) :
    Function.Injective w := by
  have hs (σ : G) (i j : A) : w (σ • i) = w (σ • j) ↔ w i = w j := by
    obtain ⟨c,hc,he⟩ := h σ
    rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right hc, sub_eq_zero]
  intro i j hij
  let B := {k | w i = w k}
  have hb : IsBlock G B := by
    rw [isBlock_iff_smul_eq_of_mem]
    intro σ a ha hσ
    ext b
    obtain ⟨b,rfl⟩ := MulAction.surjective σ b
    rw [Set.smul_mem_smul_set_iff]
    change w i = w b ↔ w i = w (σ • b)
    change w i = w a at ha
    change w i = w (σ • a) at hσ
    exact (ha.congr_left.trans (hs σ a b).symm).trans hσ.congr_left.symm
  rcases ht.isTrivialBlock_of_isBlock hb with hsub|hu
  · exact hsub (show i ∈ B from rfl) (show j ∈ B from hij)
  · have hall (k : A) : w i = w k := show k ∈ B by rw [hu]; trivial
    obtain ⟨a,b,hab⟩ := hne
    exact (hab ((hall a).symm.trans (hall b))).elim

lemma multiplier {w : A → F} (hw : Function.Injective w) (σ : G) (c : F)
    (h : ∀ i j, w (σ • i) - w (σ • j) = c * (w i - w j)) :
    c^(Fintype.card A * (Fintype.card A - 1)) = 1 := by
  classical
  let D (i : A) := ∏ j ∈ univ.erase i, (w i - w j)
  have hD (i : A) : D i ≠ 0 := prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (hw.ne (mem_erase.mp hj).1.symm)
  have he (i : A) : D (σ • i) = c^(Fintype.card A - 1)*D i := by
    calc
      _ = ∏ j ∈ univ.erase i, (w (σ • i) - w (σ • j)) := by
        symm
        exact prod_equiv (MulAction.toPerm σ)
          (by intro j; simp [MulAction.toPerm_apply, (MulAction.injective σ).eq_iff])
          (by intro j _; rfl)
      _ = _ := by
        simp_rw [h]
        rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i), card_univ]
  have ht : (∏ i, D (σ • i)) = ∏ i, D i := Equiv.prod_comp (MulAction.toPerm σ) D
  simp_rw [he] at ht
  rw [prod_mul_distrib, prod_const, card_univ, ← pow_mul, mul_comm (Fintype.card A - 1)] at ht
  exact (mul_eq_right₀ (prod_ne_zero_iff.mpr (fun i _ => hD i))).mp ht

lemma killed {p : ℕ} (hp : Fintype.card A = p) (hF : (p : F) = 0)
    {w : A → F} (hw : Function.Injective w) (σ : G) (c : F)
    (h : ∀ i j, w (σ • i) - w (σ • j) = c * (w i - w j)) :
    ∀ i : A, (σ^(p*(p-1)*p)) • i = i := by
  have hmul := multiplier hw σ c h
  rw [hp] at hmul
  have hk (k : ℕ) (i j : A) : w (σ^k • i) - w (σ^k • j) = c^k*(w i - w j) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_smul,mul_smul,h,ih,pow_succ',mul_assoc]
  let τ := σ^(p*(p-1))
  intro i
  let t := w (τ • i) - w i
  have ht (j : A) : w (τ • j) = w j + t := by
    have he := hk (p*(p-1)) j i
    rw [hmul, one_mul] at he
    unfold t τ
    linear_combination he
  have hi (k : ℕ) : w (τ^k • i) = w i + (k : F)*t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_smul,ht,ih,Nat.cast_succ]
      ring
  rw [pow_mul]
  apply hw
  change w (τ^p • i) = _
  rw [hi,hF,zero_mul,add_zero]
end SunResidue
namespace SunResidue
open NumberField MulAction
variable {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A]

set_option maxHeartbeats 700000 in
lemma inertia_power {p : ℕ} (hp : p.Prime) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hpQ : (p : 𝓞 L) ∈ Q)
    [MulAction (Q.inertia Gal(L/ℚ)) A] [ht : IsPretransitive (Q.inertia Gal(L/ℚ)) A]
    (hc : Fintype.card A = p) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), x (σ • i) = σ.val • x i) :
    ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), σ^(p*(p-1)*p) • i = i := by
  classical
  let I := Q.inertia Gal(L/ℚ)
  have hprim : IsPreprimitive I A := IsPreprimitive.of_prime_card (by
    rw [Nat.card_eq_fintype_card, hc]; exact hp)
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (hc.symm ▸ hp.two_le)
  have hQ0 : Q ≠ ⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at hpQ
    exact hp.ne_zero (by exact_mod_cast hpQ)
  obtain ⟨a,b,d,z,hd,hab,t,hz⟩ := rescale Q hQ0 x hx
  let F := 𝓞 L ⧸ Q
  let : Field F := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let w (i : A) := f (z i)
  have hw : w a ≠ w b := mt Ideal.Quotient.eq.mp hab
  have hdet (σ : I) (i j k l : A) :
      (w (σ • i) - w (σ • j)) * (w k - w l) =
        (w (σ • k) - w (σ • l)) * (w i - w j) := by
    let g := MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val
    have hfix (u : 𝓞 L) : f (g u) = f u := Ideal.Quotient.eq.mpr (σ.prop u)
    have hv (u v : A) : d * (z (σ • u) - z (σ • v)) = t * g (x u - x v) := by
      rw [hz, he, he, map_sub]; rfl
    have hgd : g d ≠ 0 := by
      change σ.val • d ≠ 0
      rw [← smul_zero σ.val]
      exact (MulAction.injective σ.val).ne hd
    have h : (z (σ • i) - z (σ • j)) * g (z k - z l) =
        (z (σ • k) - z (σ • l)) * g (z i - z j) := by
      apply mul_left_cancel₀ (mul_ne_zero hd hgd)
      rw [mul_mul_mul_comm, hv, ← map_mul, hz, mul_mul_mul_comm d, hv,
        ← map_mul g d, hz, map_mul, map_mul g t]
      ring
    have h' := congrArg f h
    rw [map_mul,map_mul,hfix,hfix,map_sub,map_sub,map_sub,map_sub] at h'
    exact h'
  have hf (σ : I) : ∃ c : F, c ≠ 0 ∧ ∀ i j, w (σ • i) - w (σ • j) = c * (w i - w j) := by
    have hσ : w (σ • a) - w (σ • b) ≠ 0 := by
      intro h
      have h' := hdet σ (σ⁻¹ • a) (σ⁻¹ • b) a b
      rw [smul_inv_smul,smul_inv_smul,h,zero_mul] at h'
      exact mul_ne_zero (sub_ne_zero.mpr hw) (sub_ne_zero.mpr hw) h'
    refine ⟨_,div_ne_zero hσ (sub_ne_zero.mpr hw),fun i j => ?_⟩
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff (sub_ne_zero.mpr hw)).mpr (hdet σ i j a b)
  have hinj := residue_injective w hprim ⟨a,b,hw⟩ hf
  have hpF : (p : F) = 0 := by
    have hv := (Ideal.Quotient.eq_zero_iff_mem (I := Q)).mpr hpQ
    rwa [map_natCast] at hv
  intro σ
  obtain ⟨c,_,h⟩ := hf σ
  exact killed hc hpF hinj σ c h
end SunResidue
namespace SunResidue
open Polynomial Finset
variable {A F : Type} [Fintype A] [Field F]

omit [Fintype A] in
lemma fiber_card [DecidableEq F] (x : A → F) (b : F) (s : Finset A) :
    rootMultiplicity b (∏ i ∈ s, (X - C (x i))) = (s.filter fun i => x i = b).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hn : (∏ i ∈ s, (X - C (x i))) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
    rw [prod_insert ha,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) hn),
      ih,rootMultiplicity_X_sub_C,filter_insert]
    by_cases h : x a = b
    · simp [h,ha, Nat.add_comm]
    · simp [h,Ne.symm h]

lemma power_count (b : F) {f : F[X]} (hf : f ≠ 0) (p : ℕ) :
    rootMultiplicity b (f^p) = p * rootMultiplicity b f := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hf) hf), ih, add_mul, one_mul]

lemma cluster_card [DecidableEq F] {p m d : ℕ} (hp : 2 < p) (hm : (m : F) ≠ 0)
    (x : A → F) (h : (∏ i, (X - C (x i))) * (X - 1)^2 =
      X^d * ((X : F[X])^m - 1)^p) (b : F) (hb : b ≠ 0) (hr : b^m = 1) :
    (univ.filter fun i => x i = b).card = if b = 1 then p-2 else p := by
  have hm0 : m ≠ 0 := by intro he; simp [he] at hm
  have hne : (X : F[X])^m - 1 ≠ 0 := by
    intro hz
    have ht := congrArg (eval 0) hz
    simp [zero_pow hm0] at ht
  have hsep : ((X : F[X])^m - 1).Separable := by
    simpa using separable_X_pow_sub_C (1 : F) hm one_ne_zero
  have hrt : IsRoot ((X : F[X])^m - 1) b := by simp [IsRoot.def,hr]
  have h1 : rootMultiplicity b ((X : F[X])^m - 1) = 1 :=
    (rootMultiplicity_le_one_of_separable hsep b).antisymm (rootMultiplicity_pos hne |>.mpr hrt)
  have hzero : rootMultiplicity b X = 0 := rootMultiplicity_eq_zero (by simpa [IsRoot.def])
  have hn : (∏ i, (X - C (x i))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
  have hx : (X : F[X])-1 ≠ 0 := by simpa using X_sub_C_ne_zero (1 : F)
  have hc := congrArg (rootMultiplicity b) h
  rw [rootMultiplicity_mul (mul_ne_zero hn (pow_ne_zero _ hx)),fiber_card,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero d X_ne_zero) (pow_ne_zero _ hne)),
    power_count b X_ne_zero,hzero,mul_zero,
    power_count b hne, h1, zero_add, mul_one, power_count b hx] at hc
  have hv : rootMultiplicity b (X - 1) = if b = 1 then 1 else 0 := by
    rw [← C_1, rootMultiplicity_X_sub_C]
  rw [hv] at hc
  by_cases he : b = 1
  · rw [if_pos he] at hc ⊢; omega
  · rw [if_neg he] at hc ⊢; omega
end SunResidue
namespace SunResidue
open Polynomial Finset
variable {R A : Type} [CommRing R] [IsDomain R] [Fintype A]

lemma sparse_factor {n : ℕ} (hc : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) :
    (∏ i, (X - C (x i))) * (X - 1)^2 =
      X^(n+2) + (C ((n+1 : ℕ) : R) - C ((n+2 : ℕ) : R)*X) := by
  classical
  let f : R[X] := X^(n+2) + (C ((n+1 : ℕ) : R) - C ((n+2 : ℕ) : R)*X)
  have hf : f.Monic := by
    apply monic_X_pow_add
    apply degree_le_natDegree.trans_lt
    have h : (C ((n+1 : ℕ) : R) - C ((n+2 : ℕ) : R)*X).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      exact max_le (by rw [natDegree_C]; omega) ((natDegree_C_mul_le _ _).trans natDegree_X.le)
    exact_mod_cast (h.trans_lt (by omega : 1 < n+2))
  have hd : f.natDegree ≤ n+2 := by
    apply (natDegree_add_le _ _).trans
    refine max_le (by simp) ((natDegree_sub_le _ _).trans (max_le (by rw [natDegree_C]; omega) ?_))
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hf1 : (X-1)^2 ∣ f := by
    have hv : IsRoot f 1 := by
      simp [f, IsRoot.def]
      ring
    have hw : (derivative f).eval 1 = 0 := by
      simp [f]
      ring
    obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr hv
    rw [hg,derivative_mul] at hw
    have hu : IsRoot g 1 := by simpa [IsRoot.def] using hw
    rw [hg, C_1, sq]
    exact mul_dvd_mul_left _ (by simpa using dvd_iff_isRoot.mpr hu)
  have hdiv (s : Finset A) : (∏ i ∈ s, (X - C (x i))) * (X-1)^2 ∣ f := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert i s hi ih =>
      obtain ⟨g,hg⟩ := ih
      have hv : eval (x i) f = 0 := by
        unfold f
        rw [eval_add,eval_pow,eval_X,hr,eval_sub,eval_C,eval_mul,eval_C,eval_X]
        push_cast
        ring
      have hn : eval (x i) (∏ j ∈ s, (X - C (x j))) ≠ 0 := by
        rw [eval_prod]
        apply prod_ne_zero_iff.mpr
        intro j hj
        rw [eval_sub,eval_X,eval_C]
        exact sub_ne_zero.mpr (hx.ne (by rintro rfl; contradiction))
      rw [hg,eval_mul,eval_mul,eval_pow,eval_sub,eval_X,eval_one] at hv
      have ht : IsRoot g (x i) :=
        (mul_eq_zero.mp hv).resolve_left (mul_ne_zero hn (pow_ne_zero _ (sub_ne_zero.mpr (hu i))))
      rw [prod_insert hi,mul_assoc, mul_comm (X - C (x i)),hg]
      exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr ht)
  have hmon : ((X : R[X]) - 1).Monic := by simpa using monic_X_sub_C (1 : R)
  have hm := monic_prod_X_sub_C x univ
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (hm.mul (hmon.pow _)) hf (hdiv univ)
  rw [natDegree_mul hm.ne_zero (hmon.pow _).ne_zero,natDegree_finsetProd_X_sub_C_eq_card,
    card_univ,hc,natDegree_pow]
  have hx1 : ((X : R[X])-1).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : R)
  rw [hx1,mul_one]
  exact hd

lemma mod_factor {F : Type} [Field F] {n p m : ℕ} [hp : Fact p.Prime] (q : R →+* F)
    (hpq : (p : F) = 0) (hN : n+1 = p*m ∨ n+2 = p*m) (hc : Fintype.card A = n)
    (x : A → R) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) :
    ∃ d : ℕ, (∏ i, (X - C (q (x i)))) * (X - 1)^2 = X^d * ((X : F[X])^m - 1)^p := by
  let : CharP F p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpq
  have hf := congrArg (Polynomial.map q) (sparse_factor hc x hx hu hr)
  rw [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul q,Polynomial.map_mul q,
    map_C,map_C,map_natCast q,map_natCast q] at hf
  simp only [Polynomial.map_sub,Polynomial.map_prod,Polynomial.map_pow,map_X,map_C,
    Polynomial.map_one] at hf
  rcases hN with hN|hN
  · refine ⟨1,?_⟩
    have h1 : ((n+1 : ℕ) : F) = 0 := by rw [hN, Nat.cast_mul, hpq, zero_mul]
    have h2 : ((n+2 : ℕ) : F) = 1 := by rw [Nat.cast_succ,h1,zero_add]
    rw [hf,h1,h2,C_1,C_0,one_mul,zero_sub,sub_pow_char,one_pow,← pow_mul,
      mul_comm m p,← hN,pow_one,mul_sub,← pow_succ',mul_one,sub_eq_add_neg]
  · refine ⟨0,?_⟩
    have h2 : ((n+2 : ℕ) : F) = 0 := by rw [hN,Nat.cast_mul,hpq,zero_mul]
    have h1 : ((n+1 : ℕ) : F) = -1 := by
      rw [Nat.cast_succ] at h2
      exact eq_neg_of_add_eq_zero_left h2
    rw [hf,h1,h2,map_neg,C_1,C_0,zero_mul,sub_zero,sub_pow_char,one_pow,← pow_mul,
      mul_comm m p,← hN,pow_zero,one_mul,sub_eq_add_neg]
end SunResidue
namespace SunResidue
open MulAction Finset
open scoped Classical
variable {A G F : Type} [Group G] [Fintype A] [MulAction G A] [Field F]

lemma orbit_invariant (a : A) (σ : G) (i : A) :
    σ • i ∈ (orbit G a).toFinset ↔ i ∈ (orbit G a).toFinset := by
  simp only [Set.mem_toFinset]
  constructor
  · intro h
    simpa using mapsTo_smul_orbit σ⁻¹ a h
  · exact fun h => mapsTo_smul_orbit σ a h

lemma configuration {p : ℕ} (hp : 2 < p) (r : A → F)
    (he : ∀ (σ : G) (i : A), r (σ • i) = r i)
    (hz : ∀ i j, r i = 0 → r j = 0 → i = j)
    (h1 : (univ.filter fun i => r i = 1).card = p-2)
    (h2 : ∀ i, r i ≠ 0 → r i ≠ 1 → (univ.filter fun j => r j = r i).card ≤ p)
    (hs : ∀ s : Finset A, (∀ (σ : G) (i : A), σ • i ∈ s ↔ i ∈ s) →
      (∀ i ∈ s, r i ≠ 1) ∨ (∀ i ∈ sᶜ, r i ≠ 1))
    (hd : ∀ s : Finset A, (∀ (σ : G) (i : A), σ • i ∈ s ↔ i ∈ s) →
      (∀ i ∈ s, r i ≠ 0 ∧ r i ≠ 1) → p ∣ s.card) :
    ∃ a : A, r a = 1 ∧ (orbit G a).ncard = p-2 ∧
      ∀ i ∉ orbit G a, (r i = 0 ∧ (orbit G i).ncard = 1) ∨ (orbit G i).ncard = p := by
  have heq (i j : A) (h : j ∈ (orbit G i).toFinset) : r j = r i := by
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp h
    exact he σ i
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (univ.filter fun i => r i = 1).card by omega)
  have ha' := (mem_filter.mp ha).2
  have hm (i : A) : i ∈ (orbit G i).toFinset := Set.mem_toFinset.mpr (mem_orbit_self _)
  have hmem (i : A) : i ∈ (orbit G a).toFinset ↔ r i = 1 := by
    refine ⟨fun hi => (heq a i hi).trans ha',?_⟩
    intro hi
    rcases hs _ (orbit_invariant a) with h|h
    · exact (h a (hm a) ha').elim
    · exact by_contra fun hh => h i (mem_compl.mpr hh) hi
  refine ⟨a,ha',?_,?_⟩
  · rw [Set.ncard_eq_toFinset_card',← h1]
    congr 1
    ext i
    simp only [hmem, mem_filter, mem_univ, true_and]
  · intro i hi
    have hi' : r i ≠ 1 := mt (hmem i).mpr (mt Set.mem_toFinset.mp hi)
    by_cases h0 : r i = 0
    · left
      refine ⟨h0,?_⟩
      rw [Set.ncard_eq_one]
      refine ⟨i,Set.eq_singleton_iff_unique_mem.mpr ⟨mem_orbit_self _,?_⟩⟩
      intro j hj
      exact hz _ _ ((heq i j (Set.mem_toFinset.mpr hj)).trans h0) h0
    · right
      have hsub : (orbit G i).toFinset ⊆ (univ.filter fun j => r j = r i) := by
        intro j hj
        exact mem_filter.mpr ⟨mem_univ _,heq _ _ hj⟩
      have hdv := hd _ (orbit_invariant i) (by
        intro j hj
        rw [heq i j hj]
        exact ⟨h0,hi'⟩)
      rw [Set.ncard_eq_toFinset_card']
      exact ((card_le_card hsub).trans (h2 i h0 hi')).antisymm
        (Nat.le_of_dvd (card_pos.mpr ⟨i,hm i⟩) hdv)
end SunResidue
namespace SunResidue
open NumberField SunBlocks
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {A : Type}
    [Fintype A] [MulAction Gal(L/ℚ) A]

omit [Fintype A] in
lemma ordinary_set {n p m : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (hm : (m : 𝓞 L) ∉ Q)
    (hN : n+1 = p*m ∨ n+2 = p*m)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (s : Finset A) (hi : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s)
    (hc : ∀ i ∈ s, x i ∉ Q ∧ 1-x i ∉ Q) : p ∣ s.card := by
  rcases hN with hN|hN
  · apply ordinary (m := m) (u := fun _ => (m : 𝓞 L)) Q x he (fun _ _ => hm) _ s hi hc
    intro i
    rw [← pow_mul,mul_comm m p,← hN,mul_sub,← pow_succ',hr,hN,Nat.cast_mul]
    ring
  · apply ordinary (m := m) (u := fun i => (m : 𝓞 L)*x i) Q x he _ _ s hi hc
    · intro i h
      exact fun h' => h ((Ideal.IsPrime.mem_or_mem (inferInstance : Q.IsPrime) h').resolve_left hm)
    · intro i
      have hv : ((n+1 : ℕ) : 𝓞 L)+1 = (p : 𝓞 L)*m := by
        rw [← Nat.cast_mul,← hN]
        push_cast
        ring
      rw [← pow_mul,mul_comm m p,← hN,hr]
      rw [hv,show ((n+1 : ℕ) : 𝓞 L) = (p : 𝓞 L)*m - 1 by rw [← hv]; ring]
      ring

lemma special_set {n p m : ℕ} [Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (hp : (p : 𝓞 L) ∈ Q) (hm : (m : 𝓞 L) ∉ Q)
    (hN : n+1 = p*m ∨ n+2 = p*m)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L))
    (s : Finset A) (hi : ∀ σ ∈ Q.inertia Gal(L/ℚ), ∀ i : A, σ • i ∈ s ↔ i ∈ s) :
    (∀ i ∈ s, 1-x i ∉ Q) ∨ (∀ i ∈ sᶜ, 1-x i ∉ Q) := by
  have h1 (σ : Gal(L/ℚ)) (i : A) : 1 - x (σ • i) = σ • (1 - x i) := by
    rw [he]
    apply Subtype.ext
    change 1 - σ (x i : L) = σ (1 - (x i : L))
    simp
  have hpm : (p : 𝓞 L)*m ∈ Q := Ideal.mul_mem_right _ _ hp
  have hu : ¬ (((n+1 : ℕ) : 𝓞 L) ∈ Q ∧ ((n+2 : ℕ) : 𝓞 L) ∈ Q) := by
    rintro ⟨h,h'⟩
    have h1 : (1 : 𝓞 L) ∈ Q := by simpa [Nat.cast_succ] using Q.sub_mem h' h
    exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one Q).mpr h1)
  rcases hN with hN|hN
  · apply one_side (p := p) Q (fun i => 1-x i) h1 s hi 2 (m*(n+2))
    · rw [Nat.cast_mul]
      intro h
      exact hu ⟨by rw [hN,Nat.cast_mul]; exact hpm, (hQ.isPrime.mem_or_mem h).resolve_left hm⟩
    · rw [Nat.cast_ofNat,ho,hN,Nat.cast_mul,Nat.cast_mul,mul_assoc]
  · apply one_side (p := p) Q (fun i => 1-x i) h1 s hi 2 (m*(n+1))
    · rw [Nat.cast_mul]
      intro h
      exact hu ⟨(hQ.isPrime.mem_or_mem h).resolve_left hm,by rw [hN,Nat.cast_mul]; exact hpm⟩
    · rw [Nat.cast_ofNat,ho,hN,Nat.cast_mul,Nat.cast_mul]
      ring
end SunResidue
namespace SunResidue
open NumberField SunBlocks MulAction Polynomial Finset
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {A : Type}
    [Fintype A] [MulAction Gal(L/ℚ) A]

set_option maxHeartbeats 900000 in
lemma clusters {n p m : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hm : ¬ p ∣ m) (hN : n+1 = p*m ∨ n+2 = p*m) (hc : Fintype.card A = n)
    (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L)) :
    let I := Q.inertia Gal(L/ℚ)
    ∃ a : A, (orbit I a).ncard = p-2 ∧ (∀ i ∈ orbit I a, x i ∉ Q) ∧
      ∀ i ∉ orbit I a, (x i ∈ Q ∧ (orbit I i).ncard = 1) ∨ (orbit I i).ncard = p := by
  intro I
  let F := 𝓞 L ⧸ Q
  let : Field F := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let r (i : A) := f (x i)
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  have hmQ : (m : 𝓞 L) ∉ Q := by
    intro h
    have h' : (m : ℤ) ∈ Ideal.span {(p : ℤ)} :=
      (Ideal.mem_of_liesOver Q _ (m : ℤ)).mpr (by simpa using h)
    exact hm (by exact_mod_cast Ideal.mem_span_singleton.mp h')
  have hpf : (p : F) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpQ
  have hmf : (m : F) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp hmQ
  have hx1 (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  obtain ⟨d,hd⟩ := mod_factor f hpf hN hc x hx hx1 hr
  have h0 (i : A) : r i = 0 ↔ x i ∈ Q := Ideal.Quotient.eq_zero_iff_mem
  have h1 (i : A) : r i = 1 ↔ 1-x i ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    exact eq_comm
  have hinv (σ : I) (i : A) : r (σ • i) = r i := by
    unfold r
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact Ideal.Quotient.eq.mpr (σ.prop _)
  have hz (i j : A) (hi : r i = 0) (hj : r j = 0) : i = j := by
    have hn : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
      have ht := congrArg f (hr i)
      rw [map_pow,map_sub,map_mul,show f (x i) = 0 from hi,zero_pow (by omega),mul_zero,
        zero_sub,eq_neg_iff_add_eq_zero,zero_add] at ht
      exact Ideal.Quotient.eq_zero_iff_mem.mp ht
    exact hx (unique_zero Q (Nat.succ_pos n) hn _ _ ((h0 i).mp hi) ((h0 j).mp hj) (hr i) (hr j))
  have ho1 : (univ.filter fun i => r i = 1).card = p-2 := by
    simpa using cluster_card hp2 hmf r hd 1 one_ne_zero (one_pow _)
  have ho2 (i : A) (hi : r i ≠ 0) (hi' : r i ≠ 1) :
      (univ.filter fun j => r j = r i).card ≤ p := by
    have hv : eval (r i) (∏ j, (X - C (r j))) = 0 := by
      rw [eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    change (∏ j, (X - C (r j))) * _ = _ at hd
    have ht := congrArg (eval (r i)) hd
    rw [eval_mul,hv,zero_mul,eval_mul,eval_pow,eval_X,eval_pow,eval_sub,
      eval_pow,eval_X,eval_one] at ht
    have hr' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero _ hi)))
    exact (cluster_card hp2 hmf r hd (r i) hi hr').trans_le (by simp [hi'])
  have hs (s : Finset A) (hi : ∀ (σ : I) (i : A), σ • i ∈ s ↔ i ∈ s) :
      (∀ i ∈ s, r i ≠ 1) ∨ (∀ i ∈ sᶜ, r i ≠ 1) := by
    simp only [ne_eq,h1]
    exact special_set Q hpQ hmQ hN x he ho s (fun σ hσ => hi ⟨σ,hσ⟩)
  have hv (s : Finset A) (hi : ∀ (σ : I) (i : A), σ • i ∈ s ↔ i ∈ s)
      (h : ∀ i ∈ s, r i ≠ 0 ∧ r i ≠ 1) : p ∣ s.card := by
    simp only [ne_eq,h1,h0] at h
    exact ordinary_set Q hmQ hN x he hr s (fun σ hσ => hi ⟨σ,hσ⟩) h
  obtain ⟨a,ha,hca,ho'⟩ := configuration hp2 r hinv hz ho1 ho2 hs hv
  refine ⟨a,hca,?_,?_⟩
  · rintro _ ⟨σ,rfl⟩ h
    exact one_ne_zero (ha.symm.trans ((hinv σ a).symm.trans ((h0 _).mpr h)))
  · simpa only [h0] using ho'
end SunResidue
namespace SunBlocks
open scoped Pointwise
open Polynomial NumberField MulAction OeisA217785
open SunBasic

lemma image_transitive {A G : Type} [Group G] [MulAction G A] (h : IsPretransitive G A) :
    IsPretransitive (MulAction.toPermHom G A).range A := by
  constructor
  intro a b
  obtain ⟨σ,hσ⟩ := h.exists_smul_eq a b
  exact ⟨⟨_,σ,rfl⟩,hσ⟩

lemma gal_transitive (f : ℚ[X]) (hi : Irreducible f) :
    IsPretransitive (MulAction.toPermHom f.Gal (f.rootSet f.SplittingField)).range
      (f.rootSet f.SplittingField) := by
  apply image_transitive (G := f.Gal)
  constructor
  intro a b
  let : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have ht := Gal.galAction_isPretransitive f f.SplittingField hi
  obtain ⟨σ,hσ⟩ := ht.exists_smul_eq ((Gal.rootsEquivRoots f f.SplittingField) a)
    ((Gal.rootsEquivRoots f f.SplittingField) b)
  erw [Gal.smul_def, Equiv.symm_apply_apply] at hσ
  exact ⟨σ,(Gal.rootsEquivRoots f f.SplittingField).injective hσ⟩
end SunBlocks
namespace SunLift
open NumberField IsDedekindDomain MulAction
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hq : Q.IsMaximal]

lemma uniform (h0 : Q ≠ ⊥) : ∃ a : R, a ∈ Q ∧ a ∉ Q^2 := by
  have hlt : Q^2 < Q := by
    rw [← Ideal.dvdNotUnit_iff_lt]
    exact ⟨h0,Q,Ideal.isUnit_iff.not.mpr hq.isPrime.ne_top,sq Q⟩
  exact SetLike.exists_of_lt hlt

lemma expansion {a : R} (ha : a ∈ Q) (ha2 : a ∉ Q^2) {b : R} (hb : b ∈ Q) :
    ∃ y : R, b - y*a ∈ Q^2 := by
  have h0 : Q ≠ ⊥ := by intro h; exact ha2 (by simpa [h] using ha)
  have ha0 : Ideal.span {a} ≠ ⊥ := by
    rw [Ne,Ideal.span_singleton_eq_bot]
    rintro rfl
    exact ha2 (Ideal.zero_mem _)
  have h : emultiplicity Q (Ideal.span {a}) = ↑(1 : ℕ) := by
    rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
      Ideal.span_singleton_le_iff_mem, pow_one]
    exact ⟨ha,ha2⟩
  have h' : multiplicity Q (Ideal.span {a}) = 1 := by
    unfold multiplicity
    rw [h]
    rfl
  have he := Ideal.irreducible_pow_sup_of_ge ha0 (Ideal.prime_of_isPrime h0 hq.isPrime).irreducible
    2 (by rw [h]; norm_num)
  rw [h',pow_one] at he
  rw [← he,Submodule.mem_sup] at hb
  obtain ⟨z,hz,w,hw,rfl⟩ := hb
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hw
  exact ⟨y,by simpa using hz⟩

omit [IsDedekindDomain R] in
lemma cancel {a b : R} (ha : a ∈ Q) (ha2 : a ∉ Q^2) (h : b*a ∈ Q^2) : b ∈ Q := by
  let : Field (R ⧸ Q) := Ideal.Quotient.field Q
  by_contra hb
  obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective ((Ideal.Quotient.mk Q b)⁻¹)
  have hb' : Ideal.Quotient.mk Q b ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hb
  have ht' : 1-t*b ∈ Q := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_one,map_mul,ht,inv_mul_cancel₀ hb',sub_self]
  apply ha2
  rw [show a = (1-t*b)*a+t*(b*a) by ring]
  exact Ideal.add_mem _ (by rw [sq]; exact Ideal.mul_mem_mul ht' ha) (Ideal.mul_mem_left _ t h)
variable {L : Type} [Field L] [NumberField L]

lemma preserves {P : Ideal (𝓞 L)} (σ : P.inertia Gal(L/ℚ)) (k : ℕ) {u : 𝓞 L} (hu : u ∈ P^k) :
    σ.val • u ∈ P^k := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [pow_succ] at hu ⊢
    refine Submodule.mul_induction_on hu ?_ ?_
    · intro x hx y hy
      rw [smul_mul']
      exact Ideal.mul_mem_mul (ih hx) (by simpa using P.add_mem (σ.prop y) hy)
    · intro x y hx hy
      rw [smul_add]
      exact Ideal.add_mem _ hx hy

lemma lifts {P : Ideal (𝓞 L)} [P.IsMaximal] (σ : P.inertia Gal(L/ℚ))
    {a : 𝓞 L} (ha : a ∈ P) (ha2 : a ∉ P^2) (h : σ.val • a - a ∈ P^2) (k : ℕ)
    {u : 𝓞 L} (hu : u ∈ P^k) : σ.val • u - u ∈ P^(k+1) := by
  have first (z : 𝓞 L) (hz : z ∈ P) : σ.val • z - z ∈ P^2 := by
    obtain ⟨b,hb⟩ := expansion ha ha2 hz
    have ht := preserves σ 2 hb
    rw [smul_sub,smul_mul'] at ht
    have hv := Ideal.mul_mem_mul (σ.prop b) ha
    rw [← sq] at hv
    have hh := (P^2).add_mem ((P^2).sub_mem ht hb)
      ((P^2).add_mem (Ideal.mul_mem_left _ (σ.val • b) h) hv)
    convert hh using 1
    ring
  induction k generalizing u with
  | zero => simpa using σ.prop u
  | succ k ih =>
    rw [pow_succ] at hu
    refine Submodule.mul_induction_on hu ?_ ?_
    · intro x hx y hy
      have h1 := Ideal.mul_mem_mul (ih hx) hy
      have h2 := Ideal.mul_mem_mul (preserves σ k hx) (first y hy)
      rw [← pow_succ] at h1
      rw [← pow_add] at h2
      rw [smul_mul', show (σ.val • x)*(σ.val • y)-x*y =
        (σ.val • x-x)*y+(σ.val • x)*(σ.val • y-y) by ring]
      exact Ideal.add_mem _ h1 h2
    · intro x y hx hy
      rw [smul_add,add_sub_add_comm]
      exact Ideal.add_mem _ hx hy

lemma small_order {P : Ideal (𝓞 L)} [hp : P.IsMaximal] (σ : P.inertia Gal(L/ℚ))
    {a : 𝓞 L} (ha : a ∈ P) (ha2 : a ∉ P^2) (h : σ.val • a - a ∈ P^2)
    (x : 𝓞 L) {m : ℕ} (hm : (m : 𝓞 L) ∉ P) (hfix : σ.val^m • x = x) :
    σ.val • x = x := by
  let d := σ.val • x - x
  suffices hd : ∀ k : ℕ, d ∈ P^k by
    have hd' : d ∈ ⨅ k : ℕ, P^k := Ideal.mem_iInf.mpr hd
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P hp.isPrime.ne_top, Ideal.mem_bot] at hd'
    exact sub_eq_zero.mp hd'
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    let J := P^(k+1)
    have hh (j : ℕ) : σ.val^j • x - x - j*d ∈ J := by
      induction j with
      | zero => simp
      | succ j hj =>
        have ht := preserves σ (k+1) hj
        rw [smul_sub,smul_sub,smul_mul',← mul_smul,← pow_succ'] at ht
        have hn : σ.val • (j : 𝓞 L) = (j : 𝓞 L) := map_natCast
          (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) j
        rw [hn] at ht
        have ht' := J.add_mem ht (Ideal.mul_mem_left _ (j : 𝓞 L) (lifts σ ha ha2 h k ih))
        convert ht' using 1
        unfold d
        push_cast
        ring
    have hdj : (m : 𝓞 L)*d ∈ J := by simpa [hfix] using hh m
    let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
    obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective ((Ideal.Quotient.mk P (m : 𝓞 L))⁻¹)
    have ht' : 1-t*m ∈ P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub,map_one,map_mul,ht,inv_mul_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hm),sub_self]
    rw [show d = (1-t*m)*d+t*(m*d) by ring]
    exact J.add_mem (by unfold J; rw [pow_succ']; exact Ideal.mul_mem_mul ht' ih) (Ideal.mul_mem_left J _ hdj)
end SunLift
namespace SunLift
open NumberField MulAction
variable {L : Type} [Field L] [NumberField L]

set_option maxHeartbeats 600000 in
lemma character (P : Ideal (𝓞 L)) [P.IsMaximal] {a : 𝓞 L} (ha : a ∈ P) (ha2 : a ∉ P^2) :
    ∃ χ : P.inertia Gal(L/ℚ) →* (𝓞 L ⧸ P)ˣ,
      ∀ σ, χ σ = 1 → σ.val • a - a ∈ P^2 := by
  classical
  let I := P.inertia Gal(L/ℚ)
  let r := Ideal.Quotient.mk P
  let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  have hh (σ : I) : ∃ c : 𝓞 L, σ.val • a - c*a ∈ P^2 :=
    expansion ha ha2 (by simpa using P.add_mem (σ.prop a) ha)
  choose c hc using hh
  have h₁ : r (c 1) = 1 := by
    rw [← map_one r]
    apply Ideal.Quotient.eq.mpr
    apply cancel ha ha2
    rw [sub_mul,one_mul]
    simpa using (P^2).neg_mem (hc 1)
  have h₂ (σ τ : I) : r (c (σ*τ)) = r (c σ) * r (c τ) := by
    rw [← map_mul]
    apply Ideal.Quotient.eq.mpr
    apply cancel ha ha2
    have h := preserves σ 2 (hc τ)
    rw [smul_sub,smul_mul',← mul_smul] at h
    have h' := (P^2).add_mem ((P^2).sub_mem h (hc (σ*τ)))
      ((P^2).add_mem (Ideal.mul_mem_left _ (σ.val • c τ) (hc σ))
        (by rw [sq]; exact Ideal.mul_mem_mul (σ.prop (c τ)) (Ideal.mul_mem_left _ (c σ) ha) :
          (σ.val • c τ - c τ)*(c σ*a) ∈ P^2))
    change _ ∈ P^2
    rw [Subgroup.coe_mul] at h'
    convert h' using 1
    ring
  let χ : I →* (𝓞 L ⧸ P)ˣ := {
    toFun := fun σ => ⟨r (c σ), r (c σ⁻¹), by rw [← h₂,mul_inv_cancel,h₁],
      by rw [← h₂,inv_mul_cancel,h₁]⟩
    map_one' := Units.ext h₁
    map_mul' := fun σ τ => Units.ext (h₂ σ τ) }
  refine ⟨χ,fun σ h => ?_⟩
  have he : r (c σ) = 1 := congrArg Units.val h
  rw [← map_one r] at he
  have ht := Ideal.mul_mem_mul (Ideal.Quotient.eq.mp he) ha
  rw [← sq] at ht
  convert (P^2).add_mem (hc σ) ht using 1
  ring

set_option maxHeartbeats 600000 in
lemma small_orbit {A : Type} [Fintype A] {p : ℕ} [hp : Fact p.Prime]
    (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] (h0 : P ≠ ⊥)
    [MulAction (P.inertia Gal(L/ℚ)) A] [IsPretransitive (P.inertia Gal(L/ℚ)) A]
    (hc : Fintype.card A < p) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : P.inertia Gal(L/ℚ)) (i : A), x (σ • i) = σ.val • x i) :
    ∃ σ : P.inertia Gal(L/ℚ), ∀ i j : A, ∃ k : ℕ, (σ ^ k) • i = j := by
  classical
  let I := P.inertia Gal(L/ℚ)
  let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  obtain ⟨a,ha,ha2⟩ := uniform h0
  obtain ⟨χ,hχ⟩ := character P ha ha2
  let m := Fintype.card (Equiv.Perm A)
  have hm : (m : 𝓞 L) ∉ P := by
    intro h
    have hmP : (m : ℤ) ∈ Ideal.span {(p : ℤ)} :=
      (Ideal.mem_of_liesOver P _ (m : ℤ)).mpr (by simpa using h)
    have hd : p ∣ m := by exact_mod_cast Ideal.mem_span_singleton.mp hmP
    unfold m at hd
    rw [Fintype.card_perm,hp.out.dvd_factorial] at hd
    omega
  have hk (σ : I) (h : χ σ = 1) (i : A) : σ • i = i := by
    apply hx
    rw [he]
    apply small_order σ ha ha2 (hχ σ h) _ hm
    have hv : (toPermHom I A) (σ^m) = 1 := by rw [map_pow]; exact pow_card_eq_one
    rw [← Subgroup.coe_pow,← he]
    exact congrArg x (congrArg (fun g : Equiv.Perm A => g i) hv)
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := χ.range)
  obtain ⟨σ,hσ⟩ := g.prop
  refine ⟨σ,fun i j => ?_⟩
  obtain ⟨τ,rfl⟩ := exists_smul_eq I i j
  let t : χ.range := ⟨χ τ,τ,rfl⟩
  obtain ⟨k,hk'⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (hg t)
  have he' : χ (σ^k) = χ τ := by
    rw [map_pow,hσ]
    exact congrArg Subtype.val hk'
  exact ⟨k,inv_smul_eq_iff.mp (by rw [← mul_smul]; exact hk _ (by rw [map_mul,map_inv,he',inv_mul_cancel]) i) |>.symm⟩
end SunLift
namespace SunLift
open NumberField MulAction Equiv Equiv.Perm SunResidue
open scoped Classical

lemma isolate_long {G A : Type} [Group G] [Fintype A] [MulAction G A]
    (a : A) {M : ℕ} (h2 : 1 < (orbit G a).ncard)
    (hc : M.Coprime (orbit G a).ncard)
    (ht : ∃ σ : G, ∀ i j : orbit G a, ∃ k : ℕ, (σ ^ k) • i = j)
    (hk : ∀ (σ : G) (i : A), i ∉ orbit G a → (σ^M) • i = i) :
    ∃ σ : G, (toPermHom G A σ).IsCycle ∧
      (toPermHom G A σ).support.card = (orbit G a).ncard := by
  classical
  let S := orbit G a
  have hn : S.Nontrivial := Set.one_lt_ncard_iff_nontrivial.mp h2
  obtain ⟨σ,hσ⟩ := ht
  let ρ := toPermHom G S σ
  have hr : ρ.IsCycleOn (Finset.univ : Finset S) := by
    rw [Finset.coe_univ]
    refine ⟨ρ.bijOn (fun _ => by simp),fun i _ j _ => ?_⟩
    obtain ⟨k,hk⟩ := hσ i j
    refine ⟨k,?_⟩
    rw [zpow_natCast]
    unfold ρ
    rw [← map_pow]
    exact hk
  have hd : orderOf ρ ∣ (orbit G a).ncard := by
    rw [orderOf_dvd_iff_pow_eq_one]
    ext i : 1
    apply (hr.pow_apply_eq (Finset.mem_univ i)).mpr
    rw [Finset.card_univ,Set.ncard_eq_toFinset_card',Set.toFinset_card]
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime (hc.coprime_dvd_right hd)
  let τ := (σ^M)^m
  let π := toPermHom G A τ
  have hfix (i : A) (hi : i ∉ S) : π i = i := by
    change (toPermHom G A ((σ^M)^m)) i = i
    rw [map_pow]
    exact pow_apply_eq_self_of_apply_eq_self (hk σ i hi) _
  have ht' : π.IsCycleOn S := by
    refine ⟨π.bijOn ?_,fun i hi j hj => ?_⟩
    · intro i
      by_cases h : i ∈ S
      · exact iff_of_true (show τ • i ∈ S from by
          obtain ⟨r,rfl⟩ := h
          exact ⟨τ*r,mul_smul _ _ _⟩) h
      · rw [hfix i h]
    · obtain ⟨k,hk⟩ := hσ ⟨i,hi⟩ ⟨j,hj⟩
      have ht : toPermHom G S τ = ρ := by unfold τ; rw [map_pow,map_pow]; exact hm
      have hv : (toPermHom G S (τ^k)) ⟨i,hi⟩ = ⟨j,hj⟩ := by
        rw [map_pow,ht]
        unfold ρ
        rw [← map_pow]
        exact hk
      refine ⟨k,?_⟩
      rw [zpow_natCast]
      unfold π
      rw [← map_pow]
      exact congrArg Subtype.val hv
  have hs : π.support = S.toFinset := by
    ext i
    rw [mem_support,Set.mem_toFinset]
    exact ⟨fun h => Classical.byContradiction fun hi => h (hfix i hi),ht'.apply_ne hn⟩
  exact ⟨τ,isCycle_iff_exists_isCycleOn.mpr ⟨S,hn,ht',fun i h =>
    Classical.byContradiction fun hi => h (hfix i hi)⟩, by rw [show (toPermHom G A τ).support = _ from hs,
      Set.ncard_eq_toFinset_card']⟩
end SunLift
namespace SunLift
open SunResidue
open NumberField MulAction Polynomial OeisA217785
open scoped Classical
open SunBasic

lemma isolate_general {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A]
    [MulAction Gal(L/ℚ) A] {p : ℕ} (hp : p.Prime) (hl : 3 < p)
    [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})] (hpQ : (p : 𝓞 L) ∈ Q)
    (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i) (a : A)
    (hc : (orbit (Q.inertia Gal(L/ℚ)) a).ncard = p-2)
    (hs : ∀ i ∉ orbit (Q.inertia Gal(L/ℚ)) a,
      (orbit (Q.inertia Gal(L/ℚ)) i).ncard = 1 ∨
      (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p) :
    ∃ σ : Gal(L/ℚ), (toPermHom Gal(L/ℚ) A σ).IsCycle ∧
      orderOf (toPermHom Gal(L/ℚ) A σ) = p-2 := by
  classical
  let I := Q.inertia Gal(L/ℚ)
  have hM : (p*(p-1)*p).Coprime (p-2) := by
    have h₁ : p.Coprime (p-2) := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have h₂ : (p-1).Coprime (p-2) := by
      rw [show p-1 = p-2+1 by omega]
      simp [Nat.Coprime]
    exact (h₁.mul_left h₂).mul_left h₁
  have hk (σ : I) (i : A) (hi : i ∉ orbit I a) : (σ^(p*(p-1)*p)) • i = i := by
    rcases hs i hi with h|h
    · obtain ⟨b,hb⟩ := Set.ncard_eq_one.mp h
      have hall (j : A) (hj : j ∈ orbit I i) : j = b := Set.mem_singleton_iff.mp (hb ▸ hj)
      exact (hall _ (mem_orbit _ _)).trans (hall _ (mem_orbit_self _)).symm
    · have hc' : Fintype.card (orbit I i) = p := by
        rwa [Set.ncard_eq_toFinset_card',Set.toFinset_card] at h
      have hpow := inertia_power hp Q hpQ hc' (fun j => x j.val)
        (hx.comp Subtype.val_injective) (fun τ j => he τ.val j.val) σ ⟨i,mem_orbit_self _⟩
      exact congrArg Subtype.val hpow
  have h0 : Q ≠ ⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at hpQ
    exact hp.ne_zero (by exact_mod_cast hpQ)
  have hlt : Fintype.card (orbit I a) < p := by
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card] at hc
    exact hc.trans_lt (by omega)
  have ht := small_orbit Q h0 hlt (fun j => x j.val)
    (hx.comp Subtype.val_injective) (fun τ j => he τ.val j.val)
  obtain ⟨σ,hσ,hcard⟩ := isolate_long a (by omega) (hc.symm ▸ hM) ht hk
  exact ⟨σ.val,hσ,hσ.orderOf.trans (hcard.trans hc)⟩

set_option maxHeartbeats 700000 in
lemma local_cycle {p m n : ℕ} (hp : p.Prime) (hl : 3 < p) (hm : ¬p ∣ m)
    (hN : n+1 = p*m ∨ n+2 = p*m) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ∃ g ∈ (toPermHom f.Gal A).range, g.IsCycle ∧ g.support.card = p-2 := by
  intro f A
  let L := f.SplittingField
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact p.Prime := ⟨hp⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q P (p : ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hp2 : 2 < p := by omega
  obtain ⟨a,ha,_,hother⟩ := clusters (L := L) hp2 Q hm hN hc x hx he hr ho
  obtain ⟨σ,hσ,hsupp⟩ := isolate_general hp hl Q hpQ x hx he a ha
    (fun i hi => (hother i hi).imp And.right id)
  refine ⟨_,⟨σ,rfl⟩,hσ,?_⟩
  rw [← Equiv.Perm.IsCycle.orderOf (show (toPermHom f.Gal A σ).IsCycle from hσ)]
  exact hsupp
end SunLift
namespace SunLift
open OeisA217785 Polynomial Equiv.Perm
open scoped Classical
open SunBasic

lemma prime_shift_cycle {n : ℕ} (hn : 1 ≤ n) (hp : (n+2).Prime) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    ∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y := by
  intro f
  let A := f.rootSet f.SplittingField
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree (separable n) (SplittingField.splits f)).trans hd
  by_cases h : n = 1
  · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨1,fun x y => ⟨0,Subsingleton.elim _ _⟩⟩
  obtain ⟨g,hg,hcy,hgs⟩ := local_cycle (n := n) hp (by omega) hp.not_dvd_one
    (Or.inr (mul_one _).symm)
  have hsup : g.support = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [hgs,hc];omega)
  apply SunCycles.lift_cycle hg
  have he : {x | g x ≠ x} = (Finset.univ : Finset A) := by
    ext x; rw [Set.mem_ofPred_eq,← mem_support,hsup];rfl
  rw [← he]
  exact hcy.isCycleOn
end SunLift
namespace SunShort
open MulAction Equiv Equiv.Perm Finset
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {g h : Perm A} {a : A} {B : Set A}

lemma on_support (hc : g.IsCycle) : g.IsCycleOn (g.support : Set A) := by
  simpa only [show (g.support : Set A) = {x | g x ≠ x} by ext; simp] using hc.isCycleOn

lemma spread (hc : g.IsCycle) (ha : a ∈ g.support) (haB : a ∈ B)
    (hb : ∀ (k : ℕ) (y : A), y ∈ B → (g^k) y ∈ B → (g^k) • B = B)
    {y : A} (hy : y ∈ B) (hfix : y ∉ g.support) : (g.support : Set A) ⊆ B := by
  intro z hz
  obtain ⟨k,_,rfl⟩ := (on_support hc).exists_pow_eq ha hz
  have h := hb k y hy (by rw [pow_apply_eq_self_of_apply_eq_self (notMem_support.mp hfix)]; exact hy)
  exact h ▸ (show (g^k) a ∈ (g^k) • B from Set.smul_mem_smul_set haB)
end SunShort
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

lemma twice (hG : IsPreprimitive G A) (hg : g ∈ G) (hc : g.IsCycle)
    (hs : g.support.card < Nat.card A) : IsMultiplyPretransitive G A 2 := by
  let k := Nat.card A - g.support.card - 1
  have h2 := two_le_card_support_of_ne_one hc.ne_one
  apply hG.is_two_pretransitive (s := (g.supportᶜ : Set A)) (n := k)
  · apply Nat.add_left_cancel (n := g.support.card)
    rw [← Set.ncard_coe_finset, Set.ncard_add_ncard_compl, Set.ncard_coe_finset]
    unfold k
    omega
  · unfold k; omega
  exact isPretransitive_of_isCycle_mem hc hg
end SunShort
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

lemma power_mem {W : Set A} (hg : g ∈ G) (hw : ∀ y ∈ W, y ∉ g.support) (k : ℕ) :
    (⟨g^k,G.pow_mem hg k⟩ : G) ∈ fixingSubgroup G W := by
  rw [mem_fixingSubgroup_iff]
  intro y hy
  exact pow_apply_eq_self_of_apply_eq_self (notMem_support.mp (hw y hy)) k

lemma projected {W : Set A} {B : Set (ofFixingSubgroup G W)}
    (hg : g ∈ G) (hw : ∀ y ∈ W, y ∉ g.support)
    (hb : IsBlock (fixingSubgroup G W) B) (k : ℕ) (y : A)
    (hy : y ∈ Subtype.val '' B) (hy' : (g^k) y ∈ Subtype.val '' B) :
    (g^k) • (Subtype.val '' B) = Subtype.val '' B := by
  let u : fixingSubgroup G W := ⟨_,power_mem hg hw k⟩
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨z',hz',he⟩ := hy'
  have heq : z' = u • z := Subtype.ext he
  have he' : u • B = B := hb.smul_eq_of_mem hz (heq ▸ hz')
  calc
    _ = Subtype.val '' (u • B) := by
      change ((g^k) • ·) '' (Subtype.val '' B) = _ '' ((u • ·) '' B)
      rw [Set.image_image,Set.image_image]
      rfl
    _ = _ := by rw [he']
end SunShort
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

lemma alternating (hG : IsPreprimitive G A) (hg : g ∈ G) (hc : g.IsCycle)
    (hlt : g.support.card < Nat.card A)
    (ht : IsMultiplyPretransitive G A g.support.card) : alternatingGroup A ≤ G := by
  have hp2 := two_le_card_support_of_ne_one hc.ne_one
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < g.support.card by omega)
  obtain ⟨b, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show g.support.card < (Finset.univ : Finset A).card by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega)
  have hb' := notMem_support.mp hb.2
  have hcj := G.mul_mem (SunCycles.conjugate_mem hg ht (swap b a)) (G.inv_mem hg)
  rw [swap_inv, mul_assoc _ g (swap b a), mul_swap_eq_swap_mul, hb', ← mul_assoc, mul_inv_cancel_right] at hcj
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG _ hcj
  apply isThreeCycle_swap_mul_swap_same
  · exact fun h => hb.2 (h.symm ▸ ha)
  · exact fun h => hb.2 (h.symm ▸ apply_mem_support.mpr ha)
  · exact (mem_support.mp ha).symm
end SunShort
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

lemma in_support_pow (g : Perm A) (k : ℕ) (x : A) :
    (g^k) x ∈ g.support ↔ x ∈ g.support := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_apply,apply_mem_support,ih]

lemma weights (hc : g.IsCycle) (ha : a ∈ g.support) :
    ∃ w : A → ℂ, w a = 1 ∧ (∑ x : A, w x) = 0 ∧
      ∀ T : Finset A, ∀ d : ℕ, 0 < d → d < g.support.card →
        (∀ x ∈ T, (g^d) x ∈ T) → (∑ x ∈ T, w x) = 0 := by
  classical
  have h2 := two_le_card_support_of_ne_one hc.ne_one
  let z := Complex.exp (2 * Real.pi * Complex.I / g.support.card)
  have hz : IsPrimitiveRoot z g.support.card := Complex.isPrimitiveRoot_exp _ (by omega)
  have hex (x : A) : ∃ i : ℕ, x ∉ g.support ∨ (g^i) a = x := by
    by_cases hx : x ∈ g.support
    · obtain ⟨i,_,hi⟩ := (on_support hc).exists_pow_eq ha hx
      exact ⟨i,Or.inr hi⟩
    · exact ⟨0,Or.inl hx⟩
  choose k hk using hex
  let w (x : A) := if x ∈ g.support then z^(k x) else (0 : ℂ)
  have he (x : A) (n : ℕ) (hx : x ∈ g.support) (hn : (g^n) a = x) : w x = z^n := by
    unfold w
    rw [if_pos hx]
    exact pow_eq_pow_of_modEq (((on_support hc).pow_apply_eq_pow_apply ha).mp
      (((hk x).resolve_left (not_not.mpr hx)).trans hn.symm)) hz.pow_eq_one
  have hw (d : ℕ) (x : A) : w ((g^d) x) = z^d * w x := by
    by_cases hx : x ∈ g.support
    · rw [he _ (d+k x) ((in_support_pow g d x).mpr hx)
        (by rw [pow_add,mul_apply,(hk x).resolve_left (not_not.mpr hx)]), pow_add,he _ _ hx ((hk x).resolve_left (not_not.mpr hx))]
    · simp only [w,in_support_pow,hx,if_false,mul_zero]
  have van (T : Finset A) (d : ℕ) (hd : 0 < d) (hds : d < g.support.card)
      (hT : ∀ x ∈ T, (g^d) x ∈ T) : (∑ x ∈ T, w x) = 0 := by
    have ht : T.map (g^d).toEmbedding = T := Finset.eq_of_subset_of_card_le
      (by intro x hx; obtain ⟨y,hy,rfl⟩ := mem_map.mp hx; exact hT y hy) (by simp)
    have hmul : z^d * (∑ x ∈ T, w x) = ∑ x ∈ T, w x := by
      conv_rhs => rw [← ht,Finset.sum_map]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => (hw d x).symm
    by_contra h
    exact Nat.not_dvd_of_pos_of_lt hd hds ((hz.pow_eq_one_iff_dvd d).mp
      ((mul_eq_right₀ h).mp hmul))
  exact ⟨w,(he a 0 ha (by simp)).trans (pow_zero z),van univ 1 (by decide) h2
    (by simp),van⟩
end SunShort
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

omit [Fintype A] in
lemma subset_sum {S : Finset A} {w : A → ℂ} (ha : a ∈ S) (hwa : w a = 1)
    (hS : ∑ x ∈ S, w x = 0) (k : ℕ) (hk : 0 < k) (hlt : k < S.card) :
    ∃ F ⊆ S, F.card = k ∧ (∑ x ∈ F, w x) ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · exact ⟨{a},singleton_subset_iff.mpr ha,by simp [h],by simp [hwa]⟩
    obtain ⟨F,hF,hk',hw⟩ := ih (by omega) (by omega)
    have hx : ∃ x ∈ S \ F, w x + (∑ y ∈ F, w y) ≠ 0 := by
      by_contra! hj
      have ht : (∑ x ∈ S \ F, w x) = (S \ F).card * (-(∑ y ∈ F, w y)) := by
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_congr rfl fun x hx => eq_neg_of_add_eq_zero_left (hj x hx)
      have hs := sum_sdiff hF (f := w)
      rw [ht,hS] at hs
      have hc : 1 < (S \ F).card := by rw [card_sdiff_of_subset hF]; omega
      have hv : ((S \ F).card : ℂ) ≠ 1 := by exact_mod_cast hc.ne'
      exact mul_ne_zero (sub_ne_zero.mpr hv) hw (by linear_combination -hs)
    obtain ⟨x,hx,hx'⟩ := hx
    obtain ⟨hxs,hxf⟩ := mem_sdiff.mp hx
    exact ⟨insert x F,insert_subset hxs hF,by rw [card_insert_of_notMem hxf,hk'],
      by rwa [sum_insert hxf]⟩

set_option maxHeartbeats 700000 in
lemma hit (hg : g ∈ G) (hc : g.IsCycle) (hlt : g.support.card < Nat.card A)
    (w : A → ℂ) (hw : ∑ x : A, w x = 0)
    (F : Finset A) (hF : F ⊆ g.support) (hwF : (∑ x ∈ F, w x) ≠ 0)
    [ht : IsMultiplyPretransitive G A (F.card+1)] :
    ∃ h ∈ G, h.IsCycle ∧ F ⊆ h.support ∧ g.support.card = h.support.card ∧
      (∑ x ∈ h.support, w x) ≠ 0 := by
  classical
  let H := fixingSubgroup G (F : Set A)
  let _ := Fintype.ofFinite H
  let f (x : A) := ∑ u : H, w (u • x)
  have htr : IsPretransitive H (ofFixingSubgroup G (F : Set A)) := by
    rw [← is_one_pretransitive_iff]
    exact ofFixingSubgroup.isMultiplyPretransitive G (F : Set A)
      (n := F.card+1) (by rw [Set.ncard_coe_finset])
  have hf (x y : A) (hx : x ∉ F) (hy : y ∉ F) : f x = f y := by
    obtain ⟨t,ht⟩ := htr.exists_smul_eq ⟨x,hx⟩ ⟨y,hy⟩
    have ht' : t • x = y := congrArg Subtype.val ht
    unfold f
    rw [← ht']
    simp_rw [← mul_smul]
    exact (Equiv.sum_comp (Equiv.mulRight t) (fun u : H => w (u • x))).symm
  have hsum : (∑ x : A, f x) = 0 := by
    unfold f
    rw [sum_comm]
    exact sum_eq_zero fun u _ => (Equiv.sum_comp (MulAction.toPerm u) w).trans hw
  have hfix (u : H) (x : A) (hx : x ∈ F) : u • x = x :=
    u.prop ⟨x,hx⟩
  have hne : (∑ x ∈ F, f x) ≠ 0 := by
    have he : (∑ x ∈ F, f x) = Fintype.card H * (∑ x ∈ F, w x) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun x hx => by simp [f,fun u => hfix u x hx]
    rw [he]
    exact mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero) hwF
  by_contra! hn
  have hs : (∑ x ∈ g.support, f x) = 0 := by
    unfold f
    rw [sum_comm]
    apply sum_eq_zero
    intro u _
    let t := u.val.val
    have ht : t ∈ G := u.val.prop
    have ham : F ⊆ (t*g*t⁻¹).support := by
      rw [support_conj]
      exact fun x hx => mem_map.mpr ⟨x,hF hx,hfix u x hx⟩
    have hs := hn _ (G.mul_mem (G.mul_mem ht hg) (G.inv_mem ht)) hc.conj ham card_support_conj.symm
    rw [support_conj,Finset.sum_map] at hs
    exact hs
  have hcompl := Finset.sum_add_sum_compl g.support f
  rw [hs,hsum,zero_add] at hcompl
  have hpos : 0 < (g.supportᶜ : Finset A).card := by
    rw [card_compl,← Nat.card_eq_fintype_card];omega
  obtain ⟨b,hb⟩ := Finset.card_pos.mp hpos
  have hba : b ∉ F := fun h => (mem_compl.mp hb) (hF h)
  have heq : ((g.supportᶜ : Finset A).card : ℂ) * f b = 0 := by
    rw [← hcompl, ← nsmul_eq_mul,← Finset.sum_const]
    exact sum_congr rfl fun x hx => hf b x hba (fun h => mem_compl.mp hx (hF h))
  have hb0 := (mul_eq_zero.mp heq).resolve_left (by exact_mod_cast hpos.ne')
  apply hne
  rw [← hsum]
  exact sum_subset (subset_univ F) fun x _ hx => (hf x b hx hba).trans hb0
end SunShort
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

set_option maxHeartbeats 900000 in
lemma joint_nonperiodic (hg : g ∈ G) (hh : h ∈ G) (hc : g.IsCycle) (hc' : h.IsCycle)
    (ha : a ∈ g.support) (ha' : a ∈ h.support)
    (he : g.support.card = h.support.card)
    (hs : ∀ d : ℕ, 0 < d → d < g.support.card →
      (∀ x ∈ h.support, (g^d) x ∈ h.support) → False) :
    let W := ((g.support : Set A) ∪ (h.support : Set A))ᶜ
    IsPreprimitive (fixingSubgroup G W) (ofFixingSubgroup G W) := by
  intro W
  let U := ofFixingSubgroup G W
  let H := fixingSubgroup G W
  have hW (x : U) : x.val ∈ g.support ∨ x.val ∈ h.support :=
    Classical.byContradiction fun hx => x.prop hx
  let z : U := ⟨a,fun hn => hn (Or.inl ha)⟩
  have hw : ∀ y ∈ W, y ∉ g.support := fun _ hy h => hy (Or.inl h)
  have hw' : ∀ y ∈ W, y ∉ h.support := fun _ hy h => hy (Or.inr h)
  have ht : IsPretransitive H U := by
    rw [isPretransitive_iff_base z]
    intro x
    rcases hW x with hx|hx
    · obtain ⟨k,_,hk⟩ := (on_support hc).exists_pow_eq ha hx
      exact ⟨⟨_,power_mem hg hw k⟩,Subtype.ext hk⟩
    · obtain ⟨k,_,hk⟩ := (on_support hc').exists_pow_eq ha' hx
      exact ⟨⟨_,power_mem hh hw' k⟩,Subtype.ext hk⟩
  apply IsPreprimitive.of_isTrivialBlock_base z
  intro B hz hb
  have haB : a ∈ Subtype.val '' B := ⟨z,hz,rfl⟩
  by_cases hfull : B = Set.univ
  · exact Or.inr hfull
  have h2 := two_le_card_support_of_ne_one hc.ne_one
  have hne : ¬ g.support ⊆ h.support := by
    intro hsub
    have hgh := Finset.eq_of_subset_of_card_le hsub he.ge
    exact hs 1 (by decide) h2 (by rw [← hgh]; exact fun x hx => (in_support_pow _ _ _).mpr hx)
  have hne' : ¬ h.support ⊆ g.support :=
    fun hsub => hne (Finset.eq_of_subset_of_card_le hsub he.le).symm.subset
  obtain ⟨u,hu,hu'⟩ := Finset.not_subset.mp hne
  obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp hne'
  have cover (D : Set U) (hd : IsBlock H D) (hd' : D ≠ Set.univ) (x : A)
      (hxs : x ∈ g.support) (hxt : x ∈ h.support) (hxd : x ∈ Subtype.val '' D) :
      Subtype.val '' D ⊆ (g.support : Set A) ∩ (h.support : Set A) := by
    have huD : ¬ ((g.support : Set A) ∪ (h.support : Set A)) ⊆ Subtype.val '' D := by
      intro h
      apply hd'
      apply Set.eq_univ_of_forall
      intro y
      obtain ⟨t,ht,he⟩ := h (hW y)
      exact (show t = y from Subtype.ext he) ▸ ht
    intro y hy
    constructor
    · by_contra hy'
      have h1 := spread hc hxs hxd (projected hg hw hd) hy hy'
      have h2 := spread hc' hxt hxd (projected hh hw' hd) (h1 hu) hu'
      exact huD (Set.union_subset h1 h2)
    · by_contra hy'
      have h2 := spread hc' hxt hxd (projected hh hw' hd) hy hy'
      have h1 := spread hc hxs hxd (projected hg hw hd) (h2 hv) hv'
      exact huD (Set.union_subset h1 h2)
  left
  have hy (y : U) (hy : y ∈ B) : y = z := by
    by_contra hy'
    have hys := (cover B hb hfull a ha ha' haB (Set.mem_image_of_mem _ hy)).1
    obtain ⟨d,hd,heq⟩ := (on_support hc).exists_pow_eq ha hys
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by
      intro h0
      rw [h0,pow_zero,one_apply] at heq
      exact hy' (Subtype.ext heq.symm))
    let r : H := ⟨_,power_mem hg hw d⟩
    have hfix : r • B = B := hb.smul_eq_of_mem hz
      ((show r • z = y from Subtype.ext heq).symm ▸ hy)
    apply hs d hd0 hd
    intro x hx
    by_cases hxs : x ∈ g.support
    · obtain ⟨k,_,hk⟩ := (on_support hc).exists_pow_eq ha hxs
      let t : H := ⟨_,power_mem hg hw k⟩
      have hxD : x ∈ Subtype.val '' (t • B) := ⟨t • z,Set.smul_mem_smul_set hz,hk⟩
      have htop : t • B ≠ Set.univ := by
        intro hu
        apply hfull
        simpa using congrArg (fun C : Set U => t⁻¹ • C) hu
      have hxD' : (g^d) x ∈ Subtype.val '' (t • B) := by
        have hrz : r • z ∈ B := hfix ▸ (show r • z ∈ r • B from Set.smul_mem_smul_set hz)
        refine ⟨t • (r • z),Set.smul_mem_smul_set hrz,?_⟩
        change (g^k) ((g^d) a) = (g^d) x
        rw [← hk,← mul_apply,← mul_apply,← pow_add,← pow_add,add_comm]
      exact (cover (t • B) (hb.translate t) htop x hxs hx hxD hxD').2
    · rwa [pow_apply_eq_self_of_apply_eq_self (notMem_support.mp hxs)]
  exact fun x hx y hy' => (hy x hx).trans (hy y hy').symm
end SunShort
namespace SunShort
open MulAction Equiv Equiv.Perm Finset SubMulAction
open scoped Pointwise
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)} {g h : Perm A} {a : A}

lemma more (hG : IsPreprimitive G A) (hg : g ∈ G) (hh : h ∈ G)
    (hc : g.IsCycle) (hc' : h.IsCycle) (ha : a ∈ g.support) (ha' : a ∈ h.support)
    (he : g.support.card = h.support.card)
    (hs : ∀ d : ℕ, 0 < d → d < g.support.card →
      (∀ x ∈ h.support, (g^d) x ∈ h.support) → False)
    {t : ℕ} (ht : 2 ≤ t)
    (hbound : t + (g.support ∪ h.support).card ≤ Nat.card A + 1) :
    IsMultiplyPretransitive G A t := by
  let S := (g.support : Set A) ∪ (h.support : Set A)
  have h2 := two_le_card_support_of_ne_one hc.ne_one
  have hub : g.support.card ≤ (g.support ∪ h.support).card :=
    card_le_card subset_union_left
  have hcard : S.ncard = (g.support ∪ h.support).card := by
    unfold S
    rw [← Finset.coe_union,Set.ncard_coe_finset]
  have hv := Set.ncard_add_ncard_compl S
  let k := Sᶜ.ncard - 1
  have hk : Sᶜ.ncard = k+1 := by unfold k; omega
  have hm : IsMultiplyPretransitive G A (k+2) := by
    have := hG.isMultiplyPreprimitive hk (by omega)
      (joint_nonperiodic hg hh hc hc' ha ha' he hs)
    exact IsMultiplyPreprimitive.isMultiplyPretransitive ..
  exact isMultiplyPretransitive_of_le (n := k+2) (by omega) (by omega)

set_option maxHeartbeats 600000 in
lemma half (hG : IsPreprimitive G A) (hg : g ∈ G) (hc : g.IsCycle)
    (hs : 2*g.support.card < Nat.card A) : alternatingGroup A ≤ G := by
  have h2 := two_le_card_support_of_ne_one hc.ne_one
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < g.support.card by omega)
  obtain ⟨w,hwa,hw,hvan⟩ := weights hc ha
  have hS := hvan g.support 1 (by decide) h2 (fun x hx => (in_support_pow g 1 x).mpr hx)
  have step (k : ℕ) (hk : 2 ≤ k) (hlt : k ≤ g.support.card) :
      IsMultiplyPretransitive G A k := by
    induction k, hk using Nat.le_induction with
    | base => exact twice hG hg hc (by omega)
    | succ k hk ih =>
      have hi := ih (by omega)
      obtain ⟨F,hF,hcF,hwF⟩ := subset_sum ha hwa hS (k-1) (by omega) (by omega)
      have hu : IsMultiplyPretransitive G A (F.card+1) := by
        rw [show F.card+1 = k by omega]
        exact hi
      obtain ⟨h,hh,hcy,hF',he,hne⟩ := hit hg hc (by omega) w hw F hF hwF
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.card by omega)
      apply more hG hg hh hc hcy (hF hx) (hF' hx) he _ (by omega)
      · have hi' := card_le_card (show F ⊆ g.support ∩ h.support from subset_inter hF hF')
        have := card_union_add_card_inter g.support h.support
        omega
      · exact fun d hd hd' hp => hne (hvan h.support d hd hd' hp)
  exact alternating hG hg hc (by omega) (step _ h2 le_rfl)
end SunShort
namespace SunPartitions
open MulAction
open scoped Pointwise
variable {G A : Type} [Group G] [MulAction G A] [Finite A]

lemma count {p : ℕ} (s : Set A)
    (hinv : ∀ (σ : G) (i : A), σ • i ∈ s ↔ i ∈ s)
    (hc : ∀ i ∈ s, (orbit G i).ncard = p) : p ∣ s.ncard := by
  classical
  induction s using WellFounded.induction (measure (fun t : Set A => t.ncard)).wf with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    have hsub : orbit G a ⊆ s := by
      rintro _ ⟨σ,rfl⟩
      exact (hinv σ a).mpr ha
    have hlt : s \ orbit G a ⊂ s :=
      ⟨Set.sdiff_subset,fun h => (h ha).2 (mem_orbit_self _)⟩
    rw [← Set.ncard_sdiff_add_ncard_of_subset hsub, hc a ha]
    apply dvd_add _ (dvd_refl _)
    apply ih _ (Set.ncard_lt_ncard hlt) _ (fun i hi => hc i hi.1)
    intro σ i
    have h : σ • i ∈ orbit G a ↔ i ∈ orbit G a := by
      rw [← orbit_eq_iff, orbit_smul,orbit_eq_iff]
    rw [Set.mem_sdiff,Set.mem_sdiff,hinv,h]

omit [Finite A] in
lemma orbit_dvd {B : Set A} (hB : IsBlock G B) {a : A} (ha : a ∈ B) :
    (orbit G B).ncard ∣ (orbit G a).ncard := by
  rw [← index_stabilizer, ← index_stabilizer]
  exact Subgroup.index_dvd_of_le (hB.stabilizer_le ha)

omit [Finite A] in
lemma stable {B : Set A} (h : (orbit G B).ncard = 1) (σ : G) (i : A) :
    σ • i ∈ B ↔ i ∈ B := by
  obtain ⟨b,hb⟩ := Set.ncard_eq_one.mp h
  have hall (C : Set A) (hc : C ∈ orbit G B) : C = b := Set.mem_singleton_iff.mp (hb ▸ hc)
  have ht : σ • B = B :=
    (hall _ (mem_orbit B σ)).trans (hall _ (mem_orbit_self _)).symm
  have hiff : σ • i ∈ σ • B ↔ i ∈ B := Set.smul_mem_smul_set_iff
  rwa [ht] at hiff
end SunPartitions
namespace SunPartitions
open MulAction
open scoped Pointwise
variable {G A : Type} [Group G] [MulAction G A] [Finite A]

lemma main_orbit {p : ℕ} {a : A} (hp : 2 < p) (ha : (orbit G a).ncard = p-2)
    {B : Set A} (h : a ∈ B) (hs : (orbit G B).ncard = 1)
    (hc : ∀ i ∈ B, i ∉ orbit G a → (orbit G i).ncard = p) :
    p ∣ B.ncard+2 := by
  have hsub : orbit G a ⊆ B := by
    rintro _ ⟨σ,rfl⟩
    exact (stable hs σ _).mpr h
  have hd : p ∣ (B \ orbit G a).ncard := by
    apply count (G := G) _ _ (fun i hi => hc i hi.1 hi.2)
    intro σ i
    rw [Set.mem_sdiff,Set.mem_sdiff,stable hs,← orbit_eq_iff,orbit_smul,orbit_eq_iff]
  rw [← Set.ncard_sdiff_add_ncard_of_subset hsub,ha,add_assoc,Nat.sub_add_cancel hp.le]
  exact dvd_add hd (dvd_refl _)

lemma translate_to [ht : IsPretransitive G A] {B : Set A} (hB : IsBlock G B) (h : 1 < B.ncard)
    (a : A) : ∃ C : Set A, IsBlock G C ∧ a ∈ C ∧ C.ncard = B.ncard := by
  obtain ⟨b,hb⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < B.ncard)
  obtain ⟨σ,hσ⟩ := ht.exists_smul_eq b a
  exact ⟨σ • B, hB.translate σ, ⟨b,hb,hσ⟩,Set.ncard_smul_set _ _⟩
end SunPartitions
namespace SunPartitions
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise
open SunBasic

lemma block_congruences {b k n p : ℕ} (hp : p.Prime) (hd : p ∣ n+1)
    (hb : 1 < b) (hk : 1 < k) (hf : b*k = n) (h : p ∣ n-b) :
    p ∣ b+1 ∧ p ∣ k-1 := by
  have hle : b ≤ n := hf ▸ Nat.le_mul_of_pos_right b (by omega)
  have h1 : p ∣ b+1 := by
    rw [show b+1 = n+1-(n-b) by omega]
    exact Nat.dvd_sub hd h
  have h2 : p ∣ b*(k-1) := by rwa [Nat.mul_sub,mul_one,hf]
  have h3 : ¬p ∣ b := fun he => hp.not_dvd_one ((Nat.dvd_add_right he).mp h1)
  exact ⟨h1,(hp.dvd_mul.mp h2).resolve_left h3⟩
end SunPartitions
namespace SunPartitions
open Polynomial MulAction
open scoped Classical
end SunPartitions
namespace SunPartitions
open SunBlocks SunResidue NumberField Polynomial MulAction OeisA217785 Finset
open scoped Classical
open SunBasic
end SunPartitions
namespace SunResultantProof
open Polynomial OeisA217785

private theorem series_expansion (K : Type*) [Ring K] (n : ℕ) :
    (polyS n).map (Int.castRingHom K) =
      ∑ j ∈ Finset.range (n + 1), C ((j : K) + 1) * X ^ j := by
  simp [polyS, Polynomial.map_sum]

private theorem series_succ (K : Type*) [Ring K] (n : ℕ) :
    (polyS (n + 1)).map (Int.castRingHom K) =
      (polyS n).map (Int.castRingHom K) + C ((n : K) + 2) * X ^ (n + 1) := by
  rw [series_expansion K (n + 1), Finset.sum_range_succ, series_expansion K n]
  push_cast
  norm_num [add_assoc]

private theorem series_coeff (K : Type*) [Ring K] (n i : ℕ) :
    ((polyS n).map (Int.castRingHom K)).coeff i = if i ≤ n then (i : K) + 1 else 0 := by
  classical
  simp only [series_expansion, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private theorem series_degree_le (K : Type*) [Ring K] (n : ℕ) :
    ((polyS n).map (Int.castRingHom K)).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [series_coeff, if_neg (not_le.mpr hm)]

private theorem series_sparse (K : Type*) [CommRing K] (n : ℕ) :
    (1 - X)^2 * ((polyS n).map (Int.castRingHom K)) =
      1 - C ((n : K) + 2) * X^(n+1) + C ((n : K) + 1) * X^(n+2) := by
  induction n with
  | zero =>
    simp [series_expansion, pow_succ, map_ofNat]
    ring
  | succ n ih =>
    rw [series_succ, mul_add, ih]
    simp only [Nat.cast_succ, pow_succ, map_add, map_one, map_ofNat]
    ring

theorem sunDegree (n : ℕ) : (polyS n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · simpa using series_degree_le ℤ n
  · have hc := series_coeff ℤ n n
    simp at hc
    rw [hc]
    positivity

private theorem telescope (n : ℕ) (z : ℂ) :
    (1-z) * (∑ k ∈ Finset.range (n+1), ((k:ℂ)+1)*z^k) =
      (∑ k ∈ Finset.range (n+1), z^k) - ((n:ℂ)+1)*z^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (n := n+1), Finset.sum_range_succ (n := n+1)]
    push_cast
    rw [mul_add, ih, pow_succ z (n+1)]
    ring

theorem root_norm_lt_one (n : ℕ) (z : ℂ) (hz : aeval z (polyS n) = 0) : ‖z‖ < 1 := by
  classical
  have hz' : (∑ k ∈ Finset.range (n+1), ((k:ℂ)+1)*z^k) = 0 := by
    simpa [polyS] using hz
  have hg := telescope n z
  rw [hz', mul_zero] at hg
  have hw : (∑ k ∈ Finset.range (n+1), (((n:ℂ)+1)-(k:ℂ))*z^k) =
      ((n:ℂ)+2)*((n:ℂ)+1)*z^(n+1) := by
    calc
      _ = ∑ k ∈ Finset.range (n+1), (((n:ℂ)+2)*z^k - ((k:ℂ)+1)*z^k) := by
        apply Finset.sum_congr rfl; intros; ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz', sub_zero, sub_eq_zero.mp hg.symm]; ring
  by_contra! H
  have hle : ‖((n:ℂ)+2)*((n:ℂ)+1)*z^(n+1)‖ ≤ ((n:ℝ)+1)^2 * ‖z‖^n := by
    rw [← hw]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k ∈ Finset.range (n+1), ((n:ℝ)+1)*‖z‖^n := by
        apply Finset.sum_le_sum
        intro k hk
        have hkn : k ≤ n := by simpa using Finset.mem_range.mp hk
        have hh : 0 ≤ (n:ℝ)+1-k := by exact_mod_cast (show (k:ℤ) ≤ n+1 by omega) |> sub_nonneg.mpr
        have hnrm : ‖((n:ℂ)+1)-(k:ℂ)‖ = (n:ℝ)+1-k := by
          rw [show ((n:ℂ)+1)-(k:ℂ) = (( (n:ℝ)+1-k : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
        rw [norm_mul, hnrm, norm_pow]
        exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) k]) (pow_le_pow_right₀ H hkn)
          (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = _ := by simp; ring
  have N (a : ℕ) : ‖(a : ℂ)‖ = (a:ℝ) := by simp
  rw [norm_mul, norm_mul, norm_pow, show (n:ℂ)+2 = ((n+2:ℕ):ℂ) by push_cast; rfl,
    show (n:ℂ)+1 = ((n+1:ℕ):ℂ) by push_cast; rfl, N, N, pow_succ] at hle
  push_cast at hle
  have hp : 0 < ‖z‖^n := pow_pos (by linarith) _
  have hl := mul_le_mul_of_nonneg_left H (show 0 ≤ ((n:ℝ)+2)*((n:ℝ)+1)*‖z‖^n by positivity)
  nlinarith [mul_pos (show 0 < (n:ℝ)+1 by positivity) hp]

private lemma norm_prod_lt_one (s : Multiset ℂ) (hs : s ≠ 0) (h : ∀ z ∈ s, ‖z‖ < 1) :
    ‖s.prod‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons z t ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    have ht : ‖t.prod‖ ≤ 1 := by
      by_cases he : t = 0
      · simp [he]
      · exact (ih he (fun x hx => h x (Multiset.mem_cons_of_mem hx))).le
    rw [Multiset.prod_cons, norm_mul]
    exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_lt (by simpa using hz)

private lemma c0 (n : ℕ) : (polyS n).coeff 0 = 1 := by simpa using series_coeff ℤ n 0

theorem unit_of_unit_leading (n : ℕ) {a : ℤ[X]} (ha : a ∣ polyS n) (hl : IsUnit a.leadingCoeff) :
    IsUnit a := by
  by_cases hdeg : a.natDegree = 0
  · have h : a = C a.leadingCoeff := by simpa [leadingCoeff, hdeg] using eq_C_of_natDegree_eq_zero hdeg
    rw [h]; exact isUnit_C.mpr hl
  obtain ⟨b,hb⟩ := ha
  have hunit : IsUnit (a.coeff 0) := isUnit_of_dvd_one ⟨b.coeff 0, by simpa [hb, coeff_mul] using (c0 n).symm⟩
  let j := Int.castRingHom ℂ
  let A := a.map j
  have hsplit : A.Splits := IsAlgClosed.splits _
  have had : A.natDegree = a.natDegree := natDegree_map_eq_of_injective Int.cast_injective a
  have hne : A.roots ≠ 0 := by
    intro h
    rw [← had, hsplit.natDegree_eq_card_roots, h, Multiset.card_zero] at hdeg
    contradiction
  have hsmall : ‖A.roots.prod‖ < 1 := by
    apply norm_prod_lt_one _ hne
    intro z hz
    apply root_norm_lt_one n z
    rw [hb, map_mul]
    have he := (mem_roots'.mp hz).2
    have hev : aeval z a = 0 := by simpa [A, j, IsRoot.def, eval_map, aeval_def] using he
    simp [hev]
  have habs {m : ℤ} (hm : IsUnit m) : ‖j m‖ = 1 := by
    rcases Int.isUnit_iff.mp hm with h | h <;> simp [j,h]
  have he := congrArg norm hsplit.coeff_zero_eq_leadingCoeff_mul_prod_roots
  have hlead : A.leadingCoeff = j a.leadingCoeff := leadingCoeff_map_of_injective Int.cast_injective a
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hlead, habs hl, one_mul] at he
  have hc : A.coeff 0 = j (a.coeff 0) := coeff_map ..
  rw [hc] at he
  rw [habs hunit] at he
  linarith

private theorem coeff_at (n i : ℕ) (hi : i ≤ n) : (polyS n).coeff i = i+1 := by
  simpa [hi] using series_coeff ℤ n i

private theorem lc_abs (n : ℕ) : (polyS n).leadingCoeff.natAbs = n+1 := by
  rw [leadingCoeff, sunDegree, coeff_at n n le_rfl, ← Int.natCast_succ]
  rfl

private theorem unit_constant {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n) : IsUnit (a.coeff 0) := by
  obtain ⟨b,h⟩ := ha
  apply isUnit_of_dvd_one
  refine ⟨b.coeff 0, ?_⟩
  simpa [h, coeff_mul] using (coeff_at n 0 (Nat.zero_le _)).symm

theorem coprime_leading {n : ℕ} {a b : ℤ[X]} (hab : polyS n = a*b) :
    a.leadingCoeff.natAbs.Coprime b.leadingCoeff.natAbs := by
  by_contra h
  obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  let : Fact p.Prime := ⟨hp⟩
  let j := Int.castRingHom (ZMod p)
  have drop (v : ℤ[X]) (hv : v ∣ polyS n) (hpd : p ∣ v.leadingCoeff.natAbs) :
      (v.map j).natDegree < v.natDegree := by
    have hvconst : v.natDegree ≠ 0 := by
      intro h0
      have hunit := unit_constant hv
      have hl : IsUnit v.leadingCoeff := by simpa [leadingCoeff,h0] using hunit
      exact hp.not_dvd_one ((Int.isUnit_iff_natAbs_eq.mp hl) ▸ hpd)
    have hj : j v.leadingCoeff = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (Int.natAbs_dvd_natAbs.mp (by simpa using hpd))
    exact lt_of_le_of_ne natDegree_map_le (fun he => ((natDegree_map_eq_iff.mp he).resolve_right hvconst) hj)
  have ha := drop a ⟨b,hab⟩ hpa
  have hb := drop b ⟨a,hab.trans (mul_comm ..)⟩ hpb
  have hf : polyS n ≠ 0 := by
    intro he
    have hc := coeff_at n 0 (Nat.zero_le _)
    simp [he] at hc
  have ha0 : a ≠ 0 := fun he => hf (by simp [hab,he])
  have hb0 : b ≠ 0 := fun he => hf (by simp [hab,he])
  have hd := sunDegree n
  rw [hab, natDegree_mul ha0 hb0] at hd
  have hpn : p ∣ n+1 := by
    rw [← lc_abs, hab, leadingCoeff_mul, Int.natAbs_mul]
    exact dvd_mul_of_dvd_left hpa _
  have hnz : j (n:ℤ) ≠ 0 := by
    intro he
    have hdn : p ∣ n := Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp he)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hdn).mpr hpn)
  have low : n-1 ≤ ((polyS n).map j).natDegree := by
    apply le_natDegree_of_ne_zero
    rw [coeff_map, coeff_at _ _ (Nat.sub_le ..)]
    have he : ((n-1 : ℕ):ℤ)+1 = n := by omega
    rwa [he]
  rw [hab, Polynomial.map_mul] at low
  have hi : (a.map j * b.map j).natDegree ≤ _ := natDegree_mul_le
  omega

private theorem two_le_leading (n : ℕ) {a : ℤ[X]} (ha : a ∣ polyS n)
    (h : 0 < a.natDegree) : 2 ≤ a.leadingCoeff.natAbs := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at h
  have hlpos := Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr ha0)
  have hl1 : a.leadingCoeff.natAbs ≠ 1 := by
    intro h1
    have hu := unit_of_unit_leading n ha (Int.isUnit_iff_natAbs_eq.mpr h1)
    simp [natDegree_eq_zero_of_isUnit hu] at h
  omega

theorem coeff_relation {R : Type*} [CommRing R] (A : R[X]) (m : ℕ) (hm : 0 < m)
    (hl : IsUnit A.leadingCoeff) (hd : A ∣ X^m-1) :
    A.leadingCoeff^m = (-1)^(A.natDegree*m) * (A.coeff 0)^m := by
  nontriviality R
  obtain ⟨q,hq⟩ := hd
  have hM : (X^m-1 : R[X]).natDegree = m := by
    apply natDegree_eq_of_degree_eq_some
    simpa using degree_sub_eq_left_of_degree_lt (show (1 : R[X]).degree < (X^m).degree by simp [hm])
  have q0 : q ≠ 0 := by intro he; simp [hq,he] at hM; omega
  have hlead : A.leadingCoeff*q.leadingCoeff ≠ 0 := by
    intro h
    exact (leadingCoeff_ne_zero.mpr q0) ((hl.mul_right_inj).mp (h.trans (mul_zero _).symm))
  have hsum : q.natDegree + A.natDegree ≤ m := by
    rw [Nat.add_comm, ← natDegree_mul' hlead, ← hq, hM]
  have he := resultant_add_mul_right A (1:R[X]) q A.natDegree m hsum le_rfl
  rw [← hq, add_sub_cancel, resultant_X_pow_right _ _ _ le_rfl,
    resultant_one_right] at he
  exact he.symm

theorem divides_torsion {n e u : ℕ} (hn : e = n+1 ∨ e = n+2) (hu : u ∣ e) :
    (polyS n).map (Int.castRingHom (ZMod u)) ∣ X^e-1 := by
  have hz := (ZMod.natCast_eq_zero_iff e u).mpr hu
  have hs := series_sparse (ZMod u) n
  rcases hn with rfl | rfl
  · have h1 : (n:ZMod u)+1 = 0 := by simpa using hz
    have h2 : (n:ZMod u)+2 = 1 := by linear_combination h1
    rw [h1,h2,C_0,C_1,one_mul,zero_mul,add_zero] at hs
    refine ⟨-((1-X)^2), ?_⟩
    rw [mul_neg,mul_comm,hs]; ring
  · have h2 : (n:ZMod u)+2 = 0 := by simpa using hz
    have h1 : (n:ZMod u)+1 = -1 := by linear_combination h2
    rw [h1,h2,C_0,zero_mul,sub_zero,map_neg,C_1,neg_one_mul] at hs
    refine ⟨-((1-X)^2), ?_⟩
    rw [mul_neg,mul_comm,hs]; ring

private theorem sign_power {R : Type*} [CommRing R] (k : ℕ) :
    (-1:R)^k = 1 ∨ (-1:R)^k = -1 := by
  rcases Nat.even_or_odd k with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

theorem leading_sign {n e u : ℕ} (hn : e = n+1 ∨ e = n+2) (hu : u ∣ e)
    {a : ℤ[X]} (ha : a ∣ polyS n) (hcop : a.leadingCoeff.natAbs.Coprime u) :
    (a.leadingCoeff.natAbs : ZMod u)^e = 1 ∨ (a.leadingCoeff.natAbs : ZMod u)^e = (-1)^e := by
  let j := Int.castRingHom (ZMod u)
  let A := a.map j
  nontriviality ZMod u
  have he : 0 < e := by rcases hn with rfl | rfl <;> omega
  have hv : IsUnit (a.leadingCoeff.natAbs : ZMod u) := (ZMod.isUnit_iff_coprime ..).mpr hcop
  have hab : j a.leadingCoeff = (a.leadingCoeff.natAbs : ZMod u) ∨
      j a.leadingCoeff = -(a.leadingCoeff.natAbs : ZMod u) := by
    rcases Int.natAbs_eq a.leadingCoeff with h | h
    · exact Or.inl (by simpa [j] using congrArg j h)
    · exact Or.inr (by simpa [j] using congrArg j h)
  have hl : IsUnit (j a.leadingCoeff) := hab.elim (fun h => h ▸ hv) (fun h => h ▸ hv.neg)
  have hlead : A.leadingCoeff = j a.leadingCoeff := leadingCoeff_map_of_leadingCoeff_ne_zero _ hl.ne_zero
  have hrel := coeff_relation A e he (hlead ▸ hl) ((map_dvd j ha).trans (divides_torsion hn hu))
  have hconst : A.coeff 0 = 1 ∨ A.coeff 0 = -1 := by
    change (a.map j).coeff 0 = 1 ∨ (a.map j).coeff 0 = -1
    rw [coeff_map]
    rcases Int.isUnit_iff.mp (unit_constant ha) with h | h <;> simp [h]
  rw [hlead, pow_mul, ← mul_pow] at hrel
  have hsign : (-1:ZMod u)^A.natDegree * A.coeff 0 = 1 ∨
      (-1:ZMod u)^A.natDegree * A.coeff 0 = -1 := by
    rcases sign_power (R := ZMod u) A.natDegree with h | h <;> rcases hconst with hc | hc <;> simp [h,hc]
  rcases hab with h | h
  · rw [h] at hrel
    rcases hsign with h' | h' <;> simp_all
  · rw [h] at hrel
    have heq := congrArg (fun z : ZMod u => (-1)^e * z) hrel
    rw [← mul_pow, neg_one_mul, neg_neg, ← mul_pow, neg_one_mul] at heq
    rcases hsign with h' | h' <;> simp_all

theorem leading_even {n e u : ℕ} (hn : e = n+1 ∨ e = n+2) (hu : u ∣ e) (he : Even e)
    {a : ℤ[X]} (ha : a ∣ polyS n) (hcop : a.leadingCoeff.natAbs.Coprime u) :
    (a.leadingCoeff.natAbs : ZMod u)^e = 1 := by
  simpa only [he.neg_one_pow, or_self] using leading_sign hn hu ha hcop

private theorem cancel_minFac_power {M : ℕ} (hM : 1 < M) {x : ZMod M.minFac}
    (hx : x^M = 1) : x = 1 := by
  let q := M.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  let : Fact q.Prime := ⟨hq⟩
  change (x : ZMod q) = 1
  have hne : x ≠ 0 := by intro he; rw [he, zero_pow (by omega : M ≠ 0)] at hx; exact zero_ne_one hx
  have hco : M.Coprime (q-1) := Nat.coprime_of_lt_minFac (by have := hq.two_le; omega)
    (by change q-1<q; have := hq.two_le; omega)
  have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx)
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne))
  change orderOf x ∣ M.gcd (q-1) at ho
  rw [hco.gcd_eq_one] at ho
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp ho)

theorem next_minFac {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n) :
    (a.leadingCoeff.natAbs : ZMod (n+2).minFac) = 1 ∨
      (a.leadingCoeff.natAbs : ZMod (n+2).minFac) = -1 := by
  obtain ⟨b,h⟩ := ha
  have hprod : a.leadingCoeff.natAbs*b.leadingCoeff.natAbs = n+1 := by rw [← lc_abs n,h,leadingCoeff_mul,Int.natAbs_mul]
  have hdiv : a.leadingCoeff.natAbs ∣ n+1 := ⟨_,hprod.symm⟩
  have hc : (n+1).Coprime (n+2) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hq := Nat.minFac_dvd (n+2)
  have hpow := leading_sign (Or.inr rfl) hq (show a ∣ polyS n from ⟨b,h⟩)
    ((hc.coprime_dvd_left hdiv).coprime_dvd_right hq)
  rcases hpow with hh | hh
  · left; exact cancel_minFac_power (by omega) hh
  · right
    have hz : (-(a.leadingCoeff.natAbs : ZMod (n+2).minFac))^(n+2) = 1 := by
      rw [neg_eq_neg_one_mul, mul_pow,hh, ← mul_pow]; simp
    have := cancel_minFac_power (by omega) hz
    exact neg_eq_iff_eq_neg.mp this

private theorem three_of_two_sq {q : ℕ} (hq : q.Prime) (h : (2 : ZMod q)^2 = 1) : q = 3 := by
  have hz : (3:ZMod q) = 0 := by linear_combination h
  have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using hz)
  exact ((Nat.prime_three.dvd_iff_eq hq.ne_one).mp hd).symm

theorem no_two {n : ℕ} {a b : ℤ[X]} (hab : polyS n = a*b) (hb : 0 < b.natDegree) :
    a.leadingCoeff.natAbs ≠ 2 := by
  intro he
  let B := b.leadingCoeff.natAbs
  have hB : 2 ≤ B := two_le_leading n ⟨a,hab.trans (mul_comm ..)⟩ hb
  have hn : n+1 = 2*B := by rw [← lc_abs n,hab,leadingCoeff_mul,Int.natAbs_mul,he]
  have hco : a.leadingCoeff.natAbs.Coprime B := coprime_leading hab
  have hp : B.minFac.Prime := Nat.minFac_prime (by omega)
  have hd := Nat.minFac_dvd B
  have hdN : B.minFac ∣ n+1 := hn ▸ dvd_mul_of_dvd_right hd 2
  have heven : Even (n+1) := hn ▸ even_two_mul _
  have hh := leading_even (Or.inl rfl) hdN heven
    (show a ∣ polyS n from ⟨b,hab⟩) (hco.coprime_dvd_right hd)
  rw [he,hn,pow_mul] at hh
  have h3 := three_of_two_sq hp (cancel_minFac_power (by omega) (by simpa using hh))
  have hs := next_minFac (show a ∣ polyS n from ⟨b,hab⟩)
  rw [he] at hs
  have hp' : (n+2).minFac.Prime := Nat.minFac_prime (by omega)
  have h3' := three_of_two_sq hp' (by rcases hs with h | h <;> norm_cast at h <;> simp [h])
  rw [h3] at hd
  have h3N : 3 ∣ n+1 := hn ▸ dvd_mul_of_dvd_right hd 2
  have h3N' := Nat.minFac_dvd (n+2)
  rw [h3'] at h3N'
  exact Nat.prime_three.not_dvd_one ((Nat.dvd_add_iff_right h3N).mpr h3N')

theorem constraints : ∀ (n : ℕ) (a b : ℤ[X]), polyS n = a*b → 0 < a.natDegree → 0 < b.natDegree →
  let A := a.leadingCoeff.natAbs
  let B := b.leadingCoeff.natAbs
  3 ≤ A ∧ 3 ≤ B ∧ A*B = n+1 ∧ A.Coprime B ∧
    ∀ L e u : ℕ, (L = A ∨ L = B) → (e = n+1 ∨ e = n+2) → u ∣ e → L.Coprime u →
      (L : ZMod u)^e = 1 ∨ (L : ZMod u)^e = (-1)^e := by
  intro n a b h ha hb
  have h' := h.trans (mul_comm ..)
  have had : a ∣ polyS n := ⟨b,h⟩
  have hbd : b ∣ polyS n := ⟨a,h'⟩
  have ha2 := two_le_leading n had ha
  have hb2 := two_le_leading n hbd hb
  have hna := no_two h hb
  have hnb := no_two h' ha
  refine ⟨by omega, by omega, ?_, coprime_leading h, ?_⟩
  · rw [← lc_abs n, h, leadingCoeff_mul, Int.natAbs_mul]
  · intro L e u hL he hu hc
    rcases hL with rfl | rfl
    · exact leading_sign he hu had hc
    · exact leading_sign he hu hbd hc

lemma leading_obstruction {n : ℕ} (hn : 1 ≤ n)
    (hi : ¬ Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    ∃ A B : ℕ, 3 ≤ A ∧ 3 ≤ B ∧ A*B = n+1 ∧ A.Coprime B ∧
      ∀ L e u : ℕ, (L=A ∨ L=B) → (e = n+1 ∨ e = n+2) → u ∣ e → L.Coprime u →
        (L : ZMod u)^e = 1 ∨ (L : ZMod u)^e = (-1)^e := by
  by_contra hex
  apply hi
  let f := polyS n
  have hd : f.natDegree = n := sunDegree n
  have hc : f.coeff 0 = 1 := by simpa [f] using series_coeff ℤ n 0
  have hunit (a : ℤ[X]) (ha : a ∣ f) (h : a.natDegree = 0) : IsUnit a := by
    obtain ⟨b,hb⟩ := ha
    rw [eq_C_of_natDegree_eq_zero h]
    apply isUnit_C.mpr
    exact isUnit_of_dvd_one ⟨b.coeff 0, by simpa [hb,coeff_mul] using hc.symm⟩
  have hprim : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro r hr
    exact isUnit_C.mp (hunit _ hr (natDegree_C _))
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  refine ⟨fun hu => (show 0 < n from hn).ne' (hd ▸ natDegree_eq_zero_of_isUnit hu), ?_⟩
  intro a b hab
  by_contra! hu
  have ha := Nat.pos_of_ne_zero (fun h => hu.1 (hunit a ⟨b,hab⟩ h))
  have hb := Nat.pos_of_ne_zero (fun h => hu.2 (hunit b ⟨a,hab.trans (mul_comm ..)⟩ h))
  exact hex ⟨_, _, constraints n a b hab ha hb⟩
end SunResultantProof
namespace SunEarlier
open Polynomial OeisA217785
open scoped Classical
section
open SunBasic

set_option maxHeartbeats 800000 in
lemma sign_obstruction {n : ℕ} (hn : 1 ≤ n) (he : Even n)
    (hx : ¬ ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ¬ (MulAction.toPermHom f.Gal A).range ≤ alternatingGroup A := by
  intro f A h
  have hs : f.Separable := separable n
  let L := f.SplittingField
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let e := (Fintype.equivFinOfCardEq hc).symm
  obtain ⟨d,hdet⟩ := SunSign.determinant_fixed (L := L) f e
    (fun σ => Equiv.Perm.mem_alternatingGroup.mp (h ⟨σ,rfl⟩))
  have hid := SunSign.discriminant_identity he (SplittingField.splits f) e
  rw [← hdet] at hid
  apply hx
  apply SunSign.exceptional hn he d
  apply (algebraMap ℚ L).injective
  simpa only [map_mul, map_pow, map_neg, map_one, map_div₀, map_add, map_natCast, map_ofNat]
    using hid

lemma finish {n : ℕ} (hn : 1 ≤ n) (hx : ¬ ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    let G := (MulAction.toPermHom f.Gal A).range
    Irreducible f → MulAction.IsPreprimitive G A →
    (¬ (∃ p m : ℕ, p.Prime ∧ 3 < p ∧ ¬p ∣ m ∧
      (n+1 = p*m ∨ n+2 = p*m) ∧ 2 ≤ m) →
      ∃ g ∈ G, g.IsCycle ∧ ((g.support.card.Prime ∧ 2*g.support.card ≤ n+1) ∨
        2*g.support.card < n)) →
    ∃ σ : f.Gal, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  intro f A G hirr hprim hshort
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : ∃ g ∈ G, g.IsCycle ∧ ((g.support.card.Prime ∧ 2*g.support.card ≤ n+1) ∨
        2*g.support.card < n) := by
    by_cases ht : (∃ p m : ℕ, p.Prime ∧ 3 < p ∧ ¬p ∣ m ∧
      (n+1 = p*m ∨ n+2 = p*m) ∧ 2 ≤ m)
    · obtain ⟨p,m,hp,hl,hm,hN,hsmall⟩ := ht
      obtain ⟨g,hg,hcy,hc⟩ := SunLift.local_cycle hp hl hm hN
      refine ⟨g,hg,hcy,Or.inr ?_⟩
      rw [hc]
      have := Nat.mul_le_mul_left p hsmall
      rcases hN with h|h <;> omega
    exact hshort ht
  obtain ⟨g,hg,hcy,hs⟩ := hc
  have hcard : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hirr.separable (SplittingField.splits f)).trans hd
  have hnat : Nat.card A = n := Nat.card_eq_fintype_card.trans hcard
  have ha : alternatingGroup A ≤ G := by
    rcases hs with ⟨hp,hs⟩|hs
    · exact SunCycles.short_cycle hprim hg hcy hp (by rw [hnat]; exact hs)
    · exact SunShort.half hprim hg hcy (by rw [hnat]; exact hs)
  have hn2 : 2 ≤ Fintype.card A :=
    (Equiv.Perm.two_le_card_support_of_ne_one hcy.ne_one).trans (Finset.card_le_univ _)
  obtain ⟨τ,ht,htc⟩ := SunCycles.full_cycle ha hn2 (fun he =>
    sign_obstruction hn (hcard ▸ he) hx)
  exact SunCycles.lift_cycle ht htc
end
end SunEarlier
namespace SunFamilies
open OeisA217785 Polynomial
end SunFamilies
namespace SunFamilies
open OeisA217785 Polynomial
end SunFamilies
namespace SunFamilies
open OeisA217785 Polynomial
open scoped Classical
open SunBasic
open SunEarlier

def Cycle (n : ℕ) : Prop :=
  let f := (polyS n).map (Int.castRingHom ℚ)
  ∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y

def Primitive (n : ℕ) : Prop :=
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  MulAction.IsPreprimitive (MulAction.toPermHom f.Gal A).range A

def Nonexceptional (n : ℕ) : Prop := ¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1)

def Witness (n p : ℕ) : Prop :=
  p.Prime ∧ Irreducible ((polyS n).map (Int.castRingHom (ZMod p)))

theorem many {n : ℕ} (hn : 1 ≤ n) (hc : Cycle n) : {p | Witness n p}.Infinite := by
  intro hf
  obtain ⟨p,hp,ha,_,hi⟩ := SunPrimeSpecialization.cycle_irreducible_mod (polyS n)
    (by rw [exact_degree]; exact hn) hf.toFinset (separable n) hc
  exact ha (hf.mem_toFinset.mpr ⟨hp,hi⟩)

lemma prime_degree {n : ℕ} (hp : n.Prime)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : Cycle n := by
  apply SunCycles.prime_cycle _ hi
  rwa [natDegree_map_eq_of_injective Int.cast_injective, exact_degree]
end SunFamilies
namespace SunFamilies
open OeisA217785 Polynomial
open scoped Classical
open SunBasic
open SunEarlier
end SunFamilies
namespace SunPartitions
open Polynomial OeisA217785 MulAction SunResultantProof
open scoped Classical
end SunPartitions
namespace SunPartitions
open SunBlocks SunResidue NumberField Polynomial MulAction OeisA217785 Finset
open scoped Classical
open SunBasic
end SunPartitions
namespace SunFamilies
open Polynomial OeisA217785
end SunFamilies
namespace SunFamilies
open OeisA217785 Polynomial
open scoped Classical
open SunBasic
open SunEarlier
end SunFamilies
namespace SunFamilies
open OeisA217785 Polynomial
open scoped Classical
open SunBasic
open SunEarlier
end SunFamilies
namespace SunFamilies
open OeisA217785 Polynomial
open scoped Classical
open SunBasic
open SunEarlier
end SunFamilies
namespace SunFamilies
open OeisA217785 Polynomial
open scoped Classical
open SunBasic
open SunEarlier
end SunFamilies
namespace OeisA217785Conjecture4R1H2Proof
open Polynomial Finset

private lemma polyS_mul_X_sub_one_sq (n : ℕ) :
    (X - 1) ^ 2 * OeisA217785.polyS n =
      C ((n : ℤ) + 1) * X ^ (n + 2) - C ((n : ℤ) + 2) * X ^ (n + 1) + 1 := by
  induction n with
  | zero =>
    simp [OeisA217785.polyS]
    ring
  | succ m ih =>
    have hstep : OeisA217785.polyS (m + 1) =
        OeisA217785.polyS m + C ((m : ℤ) + 2) * X ^ (m + 1) := by
      unfold OeisA217785.polyS
      rw [Finset.sum_range_succ]
      congr 1
    rw [hstep, mul_add, ih]
    push_cast
    simp only [map_add, map_one, map_ofNat]
    ring

private lemma coeff_polyS (n j : ℕ) :
    (OeisA217785.polyS n).coeff j = if j ≤ n then (j : ℤ) + 1 else 0 := by
  unfold OeisA217785.polyS
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hlt : b < n + 1 := Finset.mem_range.mp hb
    rw [if_neg (by omega)]

private lemma eval_one_polyS (n : ℕ) :
    2 * (OeisA217785.polyS n).eval 1 = ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  induction n with
  | zero =>
    simp [OeisA217785.polyS]
  | succ m ih =>
    have hstep : OeisA217785.polyS (m + 1) =
        OeisA217785.polyS m + C ((m : ℤ) + 2) * X ^ (m + 1) := by
      unfold OeisA217785.polyS
      rw [Finset.sum_range_succ]
      congr 1
    rw [hstep, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, mul_add, ih]
    push_cast
    ring

private lemma eval_zero_polyS (n : ℕ) : (OeisA217785.polyS n).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_polyS]
  simp

private lemma not_irreducible_of_root_of_one_lt_natDegree {F : Type*} [Field F]
    {f : F[X]} (hdeg : 1 < f.natDegree) (hroot : f.eval 1 = 0) : ¬ Irreducible f := by
  intro hirr
  have hdvd : (X - 1 : F[X]) ∣ f := by
    rw [show (1 : F[X]) = C (1 : F) by simp, dvd_iff_isRoot]
    exact hroot
  obtain ⟨q, hq⟩ := hdvd
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have hdeg1 : (X - 1 : F[X]).natDegree = 1 := natDegree_X_sub_C 1
    have hdeg0 : (X - 1 : F[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have hdegq : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hne1 : (X - 1 : F[X]) ≠ 0 := X_sub_C_ne_zero 1
    have hneq : q ≠ 0 := hu.ne_zero
    have hdegf : f.natDegree = (X - 1 : F[X]).natDegree + q.natDegree := by
      rw [hq, natDegree_mul hne1 hneq]
    have hdeg1 : (X - 1 : F[X]).natDegree = 1 := natDegree_X_sub_C 1
    omega

private lemma case_p_eq_two (k : ℕ) (hk : 0 < k) :
    let n := 8 * k * (k + 1)
    ¬ Irreducible (Polynomial.map (Int.castRingHom (ZMod 2)) (OeisA217785.polyS n)) := by
  intro n
  set m := 4 * k * (k + 1)
  have hn : n = 2 * m := by dsimp [n, m]; ring
  set q : (ZMod 2)[X] := ∑ j ∈ range (m + 1), X ^ j
  have hsq : Polynomial.map (Int.castRingHom (ZMod 2)) (OeisA217785.polyS n) = q * q := by
    have hq2 : q * q = ∑ j ∈ range (m + 1), (X : (ZMod 2)[X]) ^ (2 * j) := by
      rw [← sq]
      dsimp only [q]
      have h2zero : (2 : (ZMod 2)[X]) = 0 := by
        rw [← map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 2, show (2 : ZMod 2) = 0 by decide, map_zero]
      have hsq_sum : ∀ r : ℕ, (∑ j ∈ range r, (X : (ZMod 2)[X]) ^ j) ^ 2 =
          ∑ j ∈ range r, (X : (ZMod 2)[X]) ^ (2 * j) := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          calc (∑ j ∈ range r, (X : (ZMod 2)[X]) ^ j + X ^ r) ^ 2
              = (∑ j ∈ range r, (X : (ZMod 2)[X]) ^ j) ^ 2 + (X ^ r) ^ 2 +
                  2 * ((∑ j ∈ range r, (X : (ZMod 2)[X]) ^ j) * X ^ r) := by ring
            _ = (∑ j ∈ range r, (X : (ZMod 2)[X]) ^ (2 * j)) + X ^ (2 * r) := by
                rw [ih, h2zero, zero_mul, add_zero, ← pow_mul, mul_comm]
      exact hsq_sum (m + 1)
    rw [hq2]
    ext r
    rw [coeff_map, coeff_polyS, finsetSum_coeff]
    simp only [coeff_X_pow]
    by_cases hle : r ≤ 2 * m
    · rw [if_pos (by omega)]
      rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have ht : t ∈ range (m + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single t]
        · have h1 : t + t = 2 * t := by omega
          rw [if_pos h1]
          have h2 : (((t + t : ℕ) : ℤ) + 1 : ℤ) = 2 * (t : ℤ) + 1 := by push_cast; ring
          rw [show (Int.castRingHom (ZMod 2)) (((t + t : ℕ) : ℤ) + 1) =
            ((2 * (t : ℤ) + 1 : ℤ) : ZMod 2) by rw [h2]; rfl]
          push_cast
          have hchar2 : (2 : ZMod 2) = 0 := by decide
          rw [hchar2, zero_mul, zero_add]
        · intro b _ hb
          rw [if_neg (by omega)]
        · intro hnot; exact absurd ht hnot
      · have hsum0 : ∑ b ∈ range (m + 1), (if 2 * t + 1 = 2 * b then (1 : ZMod 2) else 0) = 0 :=
          Finset.sum_eq_zero fun b _ => if_neg (by omega)
        rw [hsum0]
        have h2 : (((2 * t + 1 : ℕ) : ℤ) + 1 : ℤ) = 2 * ((t : ℤ) + 1) := by push_cast; ring
        rw [show (Int.castRingHom (ZMod 2)) (((2 * t + 1 : ℕ) : ℤ) + 1) =
          ((2 * ((t : ℤ) + 1) : ℤ) : ZMod 2) by rw [h2]; rfl]
        push_cast
        have hchar2 : (2 : ZMod 2) = 0 := by decide
        rw [hchar2, zero_mul]
    · rw [if_neg (by omega), map_zero]
      symm
      refine Finset.sum_eq_zero fun b hb => ?_
      have := Finset.mem_range.mp hb
      rw [if_neg (by omega)]
  intro hirr
  rw [hsq] at hirr
  have hunit : IsUnit q := by
    rcases hirr.isUnit_or_isUnit rfl with h | h <;> exact h
  have hdeg0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hcoeffm : q.coeff m = 1 := by
    dsimp only [q]
    rw [finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; rw [if_neg hb.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hge : m ≤ q.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeffm]; decide)
  have hm : 8 ≤ m := by dsimp [m]; nlinarith
  omega

private lemma prod_sub_pairs_sq {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (a i - a j)) =
      (-1 : K) ^ (n * (n - 1) / 2) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (a i - a j)) ^ 2 := by

  let P_lt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  let P_gt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 < p.1)
  have hdisj : Disjoint P_lt P_gt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    exact lt_asymm h1 h2
  have hunion : P_lt ∪ P_gt = Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2) := by
    ext ⟨i, j⟩
    simp only [P_lt, P_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      ne_iff_lt_or_gt]
  have hlhs : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (a i - a j)) =
      ∏ p ∈ P_lt ∪ P_gt, (a p.1 - a p.2) := by
    rw [hunion]
    rw [show Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2) =
        (Finset.univ.sigma (fun i : Fin n => Finset.univ.erase i)).map
          ⟨fun x => (x.1, x.2), fun x y h => by cases x; cases y; cases h; rfl⟩ by
      ext ⟨i, j⟩
      simp [ne_comm]
      exact ⟨fun h => ⟨i, j, h, rfl⟩,
        fun ⟨a, b, h, heq⟩ => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h⟩]
    rw [Finset.prod_map, Finset.prod_sigma]
    rfl
  have hlt_eq : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (a i - a j)) =
      ∏ p ∈ P_lt, (a p.1 - a p.2) := by
    rw [show P_lt = (Finset.univ.sigma (fun i : Fin n => Finset.univ.filter (fun j : Fin n => i < j))).map
        ⟨fun x => (x.1, x.2), fun x y h => by cases x; cases y; cases h; rfl⟩ by
      ext ⟨i, j⟩
      simp [P_lt]
      exact ⟨fun h => ⟨i, j, h, rfl⟩,
        fun ⟨a, b, h, heq⟩ => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h⟩]
    rw [Finset.prod_map, Finset.prod_sigma]
    rfl
  have hgt_eq : ∏ p ∈ P_gt, (a p.1 - a p.2) =
      (-1 : K) ^ P_lt.card * ∏ p ∈ P_lt, (a p.1 - a p.2) := by
    have hbij : ∏ p ∈ P_gt, (a p.1 - a p.2) = ∏ p ∈ P_lt, (-(a p.1 - a p.2)) := by
      refine Finset.prod_nbij Prod.swap ?_ ?_ ?_ ?_
      · intro p hp
        simp only [P_gt, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.swap_injective h
      · intro p hp
        refine ⟨p.swap, ?_, Prod.swap_swap p⟩
        simp only [Finset.mem_coe, P_gt, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p _
        simp [Prod.swap]
    rw [hbij, Finset.prod_neg]
  have hcard : P_lt.card = n * (n - 1) / 2 := by
    have h2card : P_lt.card + P_gt.card = n * n - n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hne_card : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).card =
          (Finset.univ : Finset (Fin n × Fin n)).card -
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card := by
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun p => p.1 = p.2)
        simp only [← ne_eq] at hsum
        omega
      rw [hne_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have hdiag : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n := by
        have : Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) =
            Finset.univ.image (fun i : Fin n => (i, i)) := by
          ext ⟨i, j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro rfl; exact ⟨i, rfl, rfl⟩
          · rintro ⟨k, rfl, rfl⟩; rfl
        rw [this, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1),
          Finset.card_univ, Fintype.card_fin]
      rw [hdiag]
    have heq_card : P_lt.card = P_gt.card := by
      refine Finset.card_nbij Prod.swap ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, P_gt, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
      · intro p hp
        refine ⟨p.swap, ?_, Prod.swap_swap p⟩
        simp only [Finset.mem_coe, P_gt, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
    have hmul : n * n - n = n * (n - 1) := by
      cases n with
      | zero => simp
      | succ m => simp [Nat.mul_succ, Nat.succ_mul]
    omega
  rw [hlhs, Finset.prod_union hdisj, hgt_eq, hlt_eq, hcard]
  ring

private lemma frobenius_delta_sign {K : Type*} [CommRing K] {n : ℕ} (hn : 0 < n)
    (φ : K →+* K) (a : Fin n → K)
    (hshift : ∀ j : Fin n, φ (a j) = a ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩) :
    φ (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (a i - a j)) =
      (-1 : K) ^ (n - 1) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (a i - a j)) := by
  let P_lt : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  have hlt_eq : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (a i - a j)) =
      ∏ p ∈ P_lt, (a p.1 - a p.2) := by
    rw [show P_lt = (Finset.univ.sigma (fun i : Fin n => Finset.univ.filter (fun j : Fin n => i < j))).map
        ⟨fun x => (x.1, x.2), fun x y h => by cases x; cases y; cases h; rfl⟩ by
      ext ⟨i, j⟩
      simp [P_lt]
      exact ⟨fun h => ⟨i, j, h, rfl⟩,
        fun ⟨a, b, h, heq⟩ => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h⟩]
    rw [Finset.prod_map, Finset.prod_sigma]
    rfl
  rw [hlt_eq, map_prod]
  let P1 : Finset (Fin n × Fin n) := P_lt.filter (fun p => p.2.val + 1 < n)
  let P2 : Finset (Fin n × Fin n) := P_lt.filter (fun p => ¬ p.2.val + 1 < n)
  let Q1 : Finset (Fin n × Fin n) := P_lt.filter (fun p => 0 < p.1.val)
  let Q2 : Finset (Fin n × Fin n) := P_lt.filter (fun p => ¬ 0 < p.1.val)
  have hP_split : ∏ p ∈ P_lt, φ (a p.1 - a p.2) =
      (∏ p ∈ P1, φ (a p.1 - a p.2)) * (∏ p ∈ P2, φ (a p.1 - a p.2)) :=
    (Finset.prod_filter_mul_prod_filter_not P_lt (fun p => p.2.val + 1 < n) _).symm
  have hQ_split : ∏ p ∈ P_lt, (a p.1 - a p.2) =
      (∏ p ∈ Q1, (a p.1 - a p.2)) * (∏ p ∈ Q2, (a p.1 - a p.2)) :=
    (Finset.prod_filter_mul_prod_filter_not P_lt (fun p => 0 < p.1.val) _).symm
  have h1 : ∏ p ∈ P1, φ (a p.1 - a p.2) = ∏ q ∈ Q1, (a q.1 - a q.2) := by
    refine Finset.prod_nbij
      (fun p => (⟨(p.1.val + 1) % n, Nat.mod_lt _ hn⟩, ⟨(p.2.val + 1) % n, Nat.mod_lt _ hn⟩))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P1, P_lt, Q1, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hlt : p.1.val < p.2.val := hp.1
      have h1lt : p.1.val + 1 < n := by omega
      have h2lt : p.2.val + 1 < n := hp.2
      exact ⟨by change (p.1.val + 1) % n < (p.2.val + 1) % n
                rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt]; omega,
             by rw [Nat.mod_eq_of_lt h1lt]; omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, P1, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hlt1 : p₁.1.val < p₁.2.val := hp₁.1
      have hlt2 : p₂.1.val < p₂.2.val := hp₂.1
      have h1a : p₁.1.val + 1 < n := by omega
      have h1b : p₁.2.val + 1 < n := hp₁.2
      have h2a : p₂.1.val + 1 < n := by omega
      have h2b : p₂.2.val + 1 < n := hp₂.2
      simp only [Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h1b, Nat.mod_eq_of_lt h2a,
        Nat.mod_eq_of_lt h2b, Prod.mk.injEq, Fin.mk.injEq] at heq
      ext <;> omega
    · intro q hq
      simp only [Finset.mem_coe, Q1, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hlt : q.1.val < q.2.val := hq.1
      have hq1 : 0 < q.1.val := hq.2
      refine ⟨(⟨q.1.val - 1, by omega⟩, ⟨q.2.val - 1, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_coe, P1, P_lt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by change q.1.val - 1 < q.2.val - 1; omega, by omega⟩
      · ext
        · dsimp only; rw [show q.1.val - 1 + 1 = q.1.val by omega, Nat.mod_eq_of_lt q.1.isLt]
        · dsimp only; rw [show q.2.val - 1 + 1 = q.2.val by omega, Nat.mod_eq_of_lt q.2.isLt]
    · intro p _
      rw [map_sub, hshift, hshift]
  have h2 : ∏ p ∈ P2, φ (a p.1 - a p.2) = (-1 : K) ^ Q2.card * ∏ q ∈ Q2, (a q.1 - a q.2) := by
    have hbij : ∏ p ∈ P2, φ (a p.1 - a p.2) = ∏ q ∈ Q2, (-(a q.1 - a q.2)) := by
      refine Finset.prod_nbij
        (fun p => (⟨0, hn⟩, ⟨(p.1.val + 1) % n, Nat.mod_lt _ hn⟩))
        ?_ ?_ ?_ ?_
      · intro p hp
        simp only [P2, P_lt, Q2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hlt : p.1.val < p.2.val := hp.1
        have hp2 : p.2.val = n - 1 := by omega
        have hp1 : p.1.val + 1 < n := by omega
        exact ⟨by change 0 < (p.1.val + 1) % n; rw [Nat.mod_eq_of_lt hp1]; omega,
               by omega⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, P2, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have hlt1 : p₁.1.val < p₁.2.val := hp₁.1
        have hlt2 : p₂.1.val < p₂.2.val := hp₂.1
        have h1 : p₁.1.val + 1 < n := by omega
        have h2' : p₂.1.val + 1 < n := by omega
        simp only [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2', Prod.mk.injEq, Fin.mk.injEq] at heq
        ext <;> omega
      · intro q hq
        simp only [Finset.mem_coe, Q2, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hq1 : q.1.val = 0 := by omega
        have hq2 : 0 < q.2.val := by have : q.1.val < q.2.val := hq.1; omega
        refine ⟨(⟨q.2.val - 1, by omega⟩, ⟨n - 1, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_coe, P2, P_lt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by change q.2.val - 1 < n - 1; omega, by omega⟩
        · ext
          · exact hq1.symm
          · dsimp only; rw [show q.2.val - 1 + 1 = q.2.val by omega, Nat.mod_eq_of_lt q.2.isLt]
      · intro p hp
        simp only [P2, P_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hp2 : p.2.val + 1 = n := by omega
        rw [map_sub, hshift, hshift]
        have hmod : (p.2.val + 1) % n = 0 := by rw [hp2, Nat.mod_self]
        have hfin : (⟨(p.2.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext hmod
        rw [hfin]
        ring
    rw [hbij, Finset.prod_neg]
  have hQ2_card : Q2.card = n - 1 := by
    have hbij : Q2 = (Finset.univ.filter (fun j : Fin n => 0 < j.val)).image (fun j => (⟨0, hn⟩, j)) := by
      ext ⟨i, j⟩
      simp only [Q2, P_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hij, hi0⟩
        have hi : i = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
        exact ⟨j, by change i.val < j.val at hij; omega, hi.symm, rfl⟩
      · rintro ⟨j', hj', rfl, rfl⟩
        exact ⟨by change 0 < j'.val; exact hj', by dsimp only; omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
    have hcompl : (Finset.univ.filter (fun j : Fin n => 0 < j.val)) = Finset.univ.erase ⟨0, hn⟩ := by
      ext j
      simp [Fin.ext_iff]
      omega
    rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hP_split, h1, h2, hQ2_card, hQ_split]
  ring

private lemma case_odd_coprime (k p : ℕ) (hk : 0 < k) (hp : p.Prime) (hp2 : p ≠ 2)
    (hn1 : ((8 * k * (k + 1) + 1 : ℤ) : ZMod p) ≠ 0)
    (hk1 : ((2 * k + 1 : ℤ) : ZMod p) ≠ 0) :
    let n := 8 * k * (k + 1)
    ¬ Irreducible (Polynomial.map (Int.castRingHom (ZMod p)) (OeisA217785.polyS n)) := by
  intro n hirr
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  set f : (ZMod p)[X] := Polynomial.map (Int.castRingHom (ZMod p)) (OeisA217785.polyS n)
  set a : ZMod p := (((n : ℤ) + 1 : ℤ) : ZMod p)
  have ha : a ≠ 0 := by
    dsimp [a, n]
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hn1
  have hf_deg : f.natDegree = n := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      rw [coeff_map, coeff_polyS, if_neg (by omega), map_zero]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [coeff_map, coeff_polyS, if_pos le_rfl]
      exact ha
  have hf_lc : f.leadingCoeff = a := by
    rw [Polynomial.leadingCoeff, hf_deg, coeff_map, coeff_polyS, if_pos le_rfl]
    rfl
  set g : (ZMod p)[X] := C a⁻¹ * f
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hf_lc,
      inv_mul_cancel₀ ha]
  have hg_deg : g.natDegree = n := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero ha), hf_deg]
  have hg_irr : Irreducible g := by
    have hunit : IsUnit (C a⁻¹ : (ZMod p)[X]) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero ha))
    exact (associated_unit_mul_left f _ hunit).irreducible_iff.mpr hirr
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  let K := AdjoinRoot g
  let emb : ZMod p →+* K := AdjoinRoot.of g
  have hn_pos : 0 < n := by dsimp [n]; nlinarith

  let hpb := AdjoinRoot.powerBasis hg_irr.ne_zero
  have : Fintype K := Fintype.ofEquiv (Fin hpb.dim → ZMod p) hpb.basis.equivFun.toEquiv.symm
  have hcardK : Fintype.card K = p ^ n := by
    rw [Fintype.card_congr hpb.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card p,
      Fintype.card_fin, AdjoinRoot.powerBasis_dim, hg_deg]
  have : CharP K p := charP_of_injective_ringHom emb.injective p
  let α : K := AdjoinRoot.root g
  let φ : K →+* K := frobenius K p
  let roots : Fin n → K := fun j => (φ^[j.val]) α
  have hφ_emb : ∀ c : ZMod p, φ (emb c) = emb c := fun c => by
    change (emb c) ^ p = emb c
    rw [← map_pow, ZMod.pow_card]
  have hφ_aeval : ∀ (h : (ZMod p)[X]) (x : K), φ (Polynomial.aeval x h) = Polynomial.aeval (φ x) h := by
    intro h x
    induction h using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp [ih1, ih2]
    | monomial d c =>
      simp only [Polynomial.aeval_monomial, map_mul, map_pow]
      have : (algebraMap (ZMod p) K) c = emb c := rfl
      rw [this, hφ_emb]
  have hφ_iter_aeval : ∀ (m : ℕ) (h : (ZMod p)[X]) (x : K),
      (φ^[m]) (Polynomial.aeval x h) = Polynomial.aeval ((φ^[m]) x) h := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro h x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hφ_aeval]
  have hroot_g : ∀ j : Fin n, Polynomial.aeval (roots j) g = 0 := fun j => by
    dsimp only [roots]
    rw [← hφ_iter_aeval]
    have h0 : Polynomial.aeval α g = 0 := AdjoinRoot.eval₂_root g
    have hzero : ∀ m : ℕ, (φ^[m]) 0 = 0 := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [h0, hzero]
  have hφ_iter_pow : ∀ (m : ℕ) (x : K), (φ^[m]) x = x ^ (p ^ m) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', ih]
      change (x ^ p ^ m) ^ p = x ^ p ^ (m + 1)
      rw [← pow_mul, pow_succ]

  have hroots_inj : Function.Injective roots := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne) (by omega)
    have hφ_inj : Function.Injective φ := φ.injective
    have hiter_inj : Function.Injective (φ^[i.val]) := hφ_inj.iterate i.val
    have hfix_α : (φ^[j.val - i.val]) α = α := by
      apply hiter_inj
      rw [← Function.iterate_add_apply, show i.val + (j.val - i.val) = j.val by omega]
      exact hij.symm
    have hfix_all : ∀ x : K, x ^ (p ^ (j.val - i.val)) = x := by
      intro x
      obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective x
      have hmk : AdjoinRoot.mk g h = Polynomial.aeval α h := by
        rw [← AdjoinRoot.aeval_eq]
      rw [hmk, ← hφ_iter_pow, hφ_iter_aeval, hfix_α]
    set d := j.val - i.val
    have hd_lt : d < n := by omega
    have hpoly_ne : (X ^ (p ^ d) - X : K[X]) ≠ 0 := by
      intro h0
      have h1 : (X ^ (p ^ d) - X : K[X]).coeff (p ^ d) = 0 := by rw [h0]; simp
      have hp_gt : 1 < p ^ d := one_lt_pow₀ hp.one_lt (by omega)
      rw [coeff_sub, coeff_X_pow_self, coeff_X, if_neg (by omega), sub_zero] at h1
      exact one_ne_zero h1
    have hcard_le : Fintype.card K ≤ (X ^ (p ^ d) - X : K[X]).natDegree := by
      have hsub : (Finset.univ : Finset K).val ⊆ (X ^ (p ^ d) - X : K[X]).roots := by
        intro x _
        rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot, eval_sub, eval_pow, eval_X,
          hfix_all x, sub_self]
      have hle1 : (Finset.univ : Finset K).card ≤ (X ^ (p ^ d) - X : K[X]).roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ : Finset K).nodup).mpr hsub)
      exact hle1.trans (Polynomial.card_roots' _)
    have hdeg_le : (X ^ (p ^ d) - X : K[X]).natDegree ≤ p ^ d := by
      refine Polynomial.natDegree_sub_le _ _ |>.trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_X_pow_le _
      · exact Polynomial.natDegree_X_le.trans (Nat.one_le_pow _ _ hp.pos)
    have hlt_pow : p ^ d < p ^ n := Nat.pow_lt_pow_right hp.one_lt hd_lt
    omega

  have hg_fac : g.map emb = ∏ j : Fin n, (X - C (roots j)) := by
    have hdvd : (∏ j : Fin n, (X - C (roots j))) ∣ g.map emb := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i _ j _ hij
        have hne : roots i ≠ roots j := fun h => hij (hroots_inj h)
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
      · intro j _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map]
        exact hroot_g j
    have hmon_prod : (∏ j : Fin n, (X - C (roots j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)
    have hmon_g : (g.map emb).Monic := hg_monic.map emb
    have hdeg_prod : (∏ j : Fin n, (X - C (roots j))).natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
      simp
    have hdeg_g : (g.map emb).natDegree = n := by
      rw [Polynomial.natDegree_map_eq_of_injective emb.injective, hg_deg]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_prod hmon_g hdvd (by omega)

  have hshift : ∀ j : Fin n, φ (roots j) = roots ⟨(j.val + 1) % n, Nat.mod_lt _ hn_pos⟩ := fun j => by
    dsimp only [roots]
    by_cases hlt : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt, ← Function.iterate_succ_apply' φ j.val α]
    · have hj : j.val + 1 = n := by omega
      rw [hj, Nat.mod_self, Function.iterate_zero_apply, ← Function.iterate_succ_apply' φ j.val α,
        Nat.succ_eq_add_one, hj, hφ_iter_pow, ← hcardK, FiniteField.pow_card]

  set Δ : K := ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (roots i - roots j)
  have hΔ_ne : Δ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    exact sub_ne_zero.mpr (fun h => ne_of_lt hij (hroots_inj h))
  have hφΔ : φ Δ = -Δ := by
    have h := frobenius_delta_sign hn_pos φ roots hshift
    have hodd : Odd (n - 1) := by
      refine ⟨4 * k * (k + 1) - 1, ?_⟩
      have h1 : 1 ≤ 4 * k * (k + 1) := by nlinarith
      have h2 : n = 2 * (4 * k * (k + 1)) := by dsimp [n]; ring
      omega
    rw [hodd.neg_one_pow, neg_one_mul] at h
    exact h
  have hΔ_not_sq : ∀ c : ZMod p, emb c ^ 2 ≠ Δ ^ 2 := by
    intro c hc
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc.symm with h | h
    · have h1 : φ Δ = Δ := by rw [h, hφ_emb]
      rw [hφΔ] at h1
      have h2Δ : (2 : K) * Δ = 0 := by linear_combination -h1
      have h2K : (2 : K) ≠ 0 := by
        intro h20
        have : emb (2 : ZMod p) = 0 := by rw [map_ofNat]; exact h20
        exact h2ne (emb.injective (by rw [this, map_zero]))
      exact hΔ_ne ((mul_eq_zero.mp h2Δ).resolve_left h2K)
    · have h1 : φ Δ = Δ := by rw [h, map_neg, hφ_emb]
      rw [hφΔ] at h1
      have h2Δ : (2 : K) * Δ = 0 := by linear_combination -h1
      have h2K : (2 : K) ≠ 0 := by
        intro h20
        have : emb (2 : ZMod p) = 0 := by rw [map_ofNat]; exact h20
        exact h2ne (emb.injective (by rw [this, map_zero]))
      exact hΔ_ne ((mul_eq_zero.mp h2Δ).resolve_left h2K)

  have hderiv_at : ∀ i : Fin n, (g.map emb).derivative.eval (roots i) =
      ∏ j ∈ Finset.univ.erase i, (roots i - roots j) := fun i => by
    rw [hg_fac, ← Finset.mul_prod_erase Finset.univ (fun j => X - C (roots j)) (Finset.mem_univ i),
      Polynomial.derivative_mul]
    simp [Polynomial.eval_prod]
  have hprod_deriv : ∏ i : Fin n, (g.map emb).derivative.eval (roots i) = Δ ^ 2 := by
    simp_rw [hderiv_at]
    rw [prod_sub_pairs_sq roots]
    have heven : Even (n * (n - 1) / 2) := by
      refine ⟨2 * k * (k + 1) * (n - 1), ?_⟩
      have : n * (n - 1) = 2 * (4 * k * (k + 1) * (n - 1)) := by dsimp [n]; ring
      rw [this, Nat.mul_div_right _ (by decide)]
      ring
    rw [heven.neg_one_pow, one_mul]

  have hf_id : (X - 1 : (ZMod p)[X]) ^ 2 * f =
      C a * X ^ (n + 2) - C ((n : ZMod p) + 2) * X ^ (n + 1) + 1 := by
    have h := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (polyS_mul_X_sub_one_sq n)
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_C] at h
    simpa [f, a] using h
  have hg_id : (X - 1 : (ZMod p)[X]) ^ 2 * g =
      X ^ (n + 2) - C (a⁻¹ * ((n : ZMod p) + 2)) * X ^ (n + 1) + C a⁻¹ := by
    dsimp only [g]
    have h1 : (X - 1 : (ZMod p)[X]) ^ 2 * (C a⁻¹ * f) = C a⁻¹ * ((X - 1 : (ZMod p)[X]) ^ 2 * f) := by
      ring
    rw [h1, hf_id]
    simp only [mul_add, mul_sub, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, map_one, one_mul, mul_one]
  have hg_idK : (X - 1 : K[X]) ^ 2 * (g.map emb) =
      X ^ (n + 2) - C (emb (a⁻¹ * ((n : ZMod p) + 2))) * X ^ (n + 1) + C (emb a⁻¹) := by
    have h := congrArg (Polynomial.map emb) hg_id
    simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_C] using h
  have hg_deriv_idK :
      2 * (X - 1 : K[X]) * (g.map emb) + (X - 1 : K[X]) ^ 2 * (g.map emb).derivative =
        C ((n + 2 : ℕ) : K) * X ^ (n + 1) -
        C (emb (a⁻¹ * ((n : ZMod p) + 2)) * ((n + 1 : ℕ) : K)) * X ^ n := by
    have h := congrArg Polynomial.derivative hg_idK
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_one, add_zero, sub_zero, mul_one,
      Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega, show (2 : ℕ) - 1 = 1 by rfl,
      pow_one, Nat.cast_ofNat] at h
    convert h using 1
    · simp only [map_ofNat]
    · simp only [C_mul, C_eq_natCast]
      ring
  have heval1_g : g.eval 1 = ((2 * k + 1 : ℤ) : ZMod p) ^ 2 := by
    have h1 := congrArg (Int.castRingHom (ZMod p)) (eval_one_polyS n)
    have hf1 : f.eval 1 = (Int.castRingHom (ZMod p)) ((OeisA217785.polyS n).eval 1) := by
      rw [Polynomial.eval_map, ← map_one (Int.castRingHom (ZMod p)), Polynomial.eval₂_at_apply]
    have hn2 : ((n : ℤ) + 2 : ℤ) = 2 * ((2 * (k : ℤ) + 1) ^ 2) := by dsimp [n]; ring
    have h2eq : (2 : ZMod p) * f.eval 1 = a * (2 * ((2 * k + 1 : ℤ) : ZMod p) ^ 2) := by
      rw [hf1]
      have h1' : (2 : ZMod p) * (((OeisA217785.polyS n).eval 1 : ℤ) : ZMod p) =
          (((n : ℤ) + 1 : ℤ) : ZMod p) * (((n : ℤ) + 2 : ℤ) : ZMod p) := by
        simpa using h1
      rw [hn2] at h1'
      simpa [a] using h1'
    have hf1_eq : f.eval 1 = a * ((2 * k + 1 : ℤ) : ZMod p) ^ 2 := by
      apply mul_left_cancel₀ h2ne
      linear_combination h2eq
    dsimp only [g]
    rw [eval_mul, eval_C, hf1_eq, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  have heval0_g : g.eval 0 = a⁻¹ := by
    have hf0 : f.eval 0 = 1 := by
      rw [Polynomial.eval_map, ← map_zero (Int.castRingHom (ZMod p)), Polynomial.eval₂_at_apply]
      simpa using congrArg (Int.castRingHom (ZMod p)) (eval_zero_polyS n)
    dsimp only [g]
    rw [eval_mul, eval_C, hf0, mul_one]
  have hroot_ne_one : ∀ i : Fin n, roots i ≠ 1 := fun i hi => by
    have h0 : g.eval 1 = 0 := by
      have h1 : emb (g.eval 1) = 0 := by
        have := hroot_g i
        rw [hi, Polynomial.aeval_def] at this
        have h1' : Polynomial.eval₂ emb (emb 1) g = 0 := by simpa using this
        rwa [Polynomial.eval₂_at_apply] at h1'
      exact emb.injective (by rw [h1, map_zero])
    rw [heval1_g] at h0
    exact hk1 (sq_eq_zero_iff.mp h0)
  have hstep_i : ∀ i : Fin n, (roots i - 1) * (g.map emb).derivative.eval (roots i) =
      emb ((n : ZMod p) + 2) * (roots i) ^ n := fun i => by
    have h := congrArg (Polynomial.eval (roots i)) hg_deriv_idK
    have hg0 : (g.map emb).eval (roots i) = 0 := by
      rw [Polynomial.eval_map]; exact hroot_g i
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_C, hg0, mul_zero,
      zero_add] at h
    have hn1_emb : ((n + 1 : ℕ) : K) = emb a := by
      dsimp [a]; simp
    have hn2_emb : ((n + 2 : ℕ) : K) = emb ((n : ZMod p) + 2) := by
      simp [map_ofNat]
    rw [hn1_emb, hn2_emb] at h
    have hsimp : emb (a⁻¹ * ((n : ZMod p) + 2)) * emb a = emb ((n : ZMod p) + 2) := by
      rw [← map_mul, mul_comm a⁻¹, mul_assoc, inv_mul_cancel₀ ha, mul_one]
    rw [hsimp] at h
    have hfac : (roots i - 1) * ((roots i - 1) * (g.map emb).derivative.eval (roots i)) =
        (roots i - 1) * (emb ((n : ZMod p) + 2) * roots i ^ n) := by
      calc (roots i - 1) * ((roots i - 1) * (g.map emb).derivative.eval (roots i))
          = (roots i - 1) ^ 2 * (g.map emb).derivative.eval (roots i) := by ring
        _ = emb ((n : ZMod p) + 2) * roots i ^ (n + 1) -
            emb ((n : ZMod p) + 2) * roots i ^ n := h
        _ = (roots i - 1) * (emb ((n : ZMod p) + 2) * roots i ^ n) := by
            rw [pow_succ]; ring
    exact mul_left_cancel₀ (sub_ne_zero.mpr (hroot_ne_one i)) hfac
  have hprod_id : (∏ i : Fin n, (roots i - 1)) * Δ ^ 2 =
      emb ((n : ZMod p) + 2) ^ n * (∏ i : Fin n, roots i) ^ n := by
    rw [← hprod_deriv, ← Finset.prod_mul_distrib]
    simp_rw [hstep_i]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow]
  have hneven : Even n := ⟨4 * k * (k + 1), by dsimp [n]; ring⟩
  have hprod_sub1 : ∏ i : Fin n, (roots i - 1) = emb (((2 * k + 1 : ℤ) : ZMod p) ^ 2) := by
    have h1 := congrArg (Polynomial.eval (1 : K)) hg_fac
    rw [Polynomial.eval_map, ← map_one emb, Polynomial.eval₂_at_apply, Polynomial.eval_prod] at h1
    simp only [eval_sub, eval_X, eval_C, map_one] at h1
    have hsign : ∏ i : Fin n, (1 - roots i) = (-1 : K) ^ n * ∏ i : Fin n, (roots i - 1) := by
      rw [show (∏ i : Fin n, (1 - roots i)) = ∏ i : Fin n, (-(roots i - 1)) from
        Finset.prod_congr rfl fun i _ => by ring, Finset.prod_neg]
      simp
    rw [hsign, hneven.neg_one_pow, one_mul] at h1
    rw [← h1, heval1_g]
  have hprod_0 : ∏ i : Fin n, roots i = emb a⁻¹ := by
    have h0 := congrArg (Polynomial.eval (0 : K)) hg_fac
    rw [Polynomial.eval_map, ← map_zero emb, Polynomial.eval₂_at_apply, Polynomial.eval_prod] at h0
    simp only [eval_sub, eval_X, eval_C, map_zero, zero_sub] at h0
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hneven.neg_one_pow, one_mul] at h0
    rw [← h0, heval0_g]
  rw [hprod_sub1, hprod_0] at hprod_id
  set m := 4 * k * (k + 1)
  have hnm : n = 2 * m := by dsimp [n, m]; ring
  let c : ZMod p := (((n : ZMod p) + 2) ^ m * (a⁻¹) ^ m) / ((2 * k + 1 : ℤ) : ZMod p)
  apply hΔ_not_sq c
  have h2k_ne : emb ((2 * k + 1 : ℤ) : ZMod p) ^ 2 ≠ 0 := by
    apply pow_ne_zero 2
    intro h0
    exact hk1 (emb.injective (by rw [h0, map_zero]))
  apply mul_left_cancel₀ h2k_ne
  rw [← map_pow, hprod_id]
  simp only [← map_pow, ← map_mul]
  congr 1
  dsimp only [c]
  rw [hnm]
  have h2k_ne' : ((2 * k + 1 : ℤ) : ZMod p) ≠ 0 := hk1
  field_simp [h2k_ne']
  ring
end OeisA217785Conjecture4R1H2Proof

theorem SunFamilies.exceptional :
    ∀ n : ℕ, 1 ≤ n → (∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1)) →
      ∀ p : ℕ, p.Prime → ¬ Irreducible
        ((OeisA217785.polyS n).map (Int.castRingHom (ZMod p))) := by
  intro n _ ⟨k, hk, hneq⟩ p hp
  subst hneq
  by_cases hp2 : p = 2
  · subst hp2
    exact OeisA217785Conjecture4R1H2Proof.case_p_eq_two k hk
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  set m := 8 * k * (k + 1)
  have hm16 : 16 ≤ m := by dsimp [m]; nlinarith
  set f : Polynomial (ZMod p) := Polynomial.map (Int.castRingHom (ZMod p)) (OeisA217785.polyS m)
  by_cases hn1 : ((8 * k * (k + 1) + 1 : ℤ) : ZMod p) = 0
  · apply OeisA217785Conjecture4R1H2Proof.not_irreducible_of_root_of_one_lt_natDegree
    · have hcoeff : f.coeff (m - 1) ≠ 0 := by
        rw [Polynomial.coeff_map, OeisA217785Conjecture4R1H2Proof.coeff_polyS, if_pos (by omega)]
        have h1 : (((m - 1 : ℕ) : ℤ) + 1 : ℤ) = (m : ℤ) := by omega
        rw [show (Int.castRingHom (ZMod p)) (((m - 1 : ℕ) : ℤ) + 1) = ((m : ℤ) : ZMod p) by
          rw [h1]; rfl]
        have hm0 : ((m : ℤ) : ZMod p) = -1 := by
          have : ((m : ℤ) : ZMod p) + 1 = 0 := by
            dsimp [m]; simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hn1
          linear_combination this
        rw [hm0]; exact neg_ne_zero.mpr one_ne_zero
      have hge := Polynomial.le_natDegree_of_ne_zero hcoeff
      omega
    · have h1 := congrArg (Int.castRingHom (ZMod p))
        (OeisA217785Conjecture4R1H2Proof.eval_one_polyS m)
      have hf1 : f.eval 1 = (((OeisA217785.polyS m).eval 1 : ℤ) : ZMod p) := by
        rw [Polynomial.eval_map, ← map_one (Int.castRingHom (ZMod p)), Polynomial.eval₂_at_apply]; rfl
      have h2f : (2 : ZMod p) * f.eval 1 = 0 := by
        rw [hf1]
        have h1' : (2 : ZMod p) * (((OeisA217785.polyS m).eval 1 : ℤ) : ZMod p) =
            (((m : ℤ) + 1 : ℤ) : ZMod p) * (((m : ℤ) + 2 : ℤ) : ZMod p) := by
          simpa using h1
        have hm1 : (((m : ℤ) + 1 : ℤ) : ZMod p) = 0 := by
          dsimp [m]; simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hn1
        rw [h1', hm1, zero_mul]
      exact (mul_eq_zero.mp h2f).resolve_left h2ne
  by_cases hk1 : ((2 * k + 1 : ℤ) : ZMod p) = 0
  · apply OeisA217785Conjecture4R1H2Proof.not_irreducible_of_root_of_one_lt_natDegree
    · have hcoeff : f.coeff m ≠ 0 := by
        rw [Polynomial.coeff_map, OeisA217785Conjecture4R1H2Proof.coeff_polyS, if_pos le_rfl]
        dsimp [m]
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hn1
      have hge := Polynomial.le_natDegree_of_ne_zero hcoeff
      omega
    · have h1 := congrArg (Int.castRingHom (ZMod p))
        (OeisA217785Conjecture4R1H2Proof.eval_one_polyS m)
      have hf1 : f.eval 1 = (((OeisA217785.polyS m).eval 1 : ℤ) : ZMod p) := by
        rw [Polynomial.eval_map, ← map_one (Int.castRingHom (ZMod p)), Polynomial.eval₂_at_apply]; rfl
      have hn2 : ((m : ℤ) + 2 : ℤ) = 2 * ((2 * (k : ℤ) + 1) ^ 2) := by dsimp [m]; ring
      have h2f : (2 : ZMod p) * f.eval 1 = 0 := by
        rw [hf1]
        have h1' : (2 : ZMod p) * (((OeisA217785.polyS m).eval 1 : ℤ) : ZMod p) =
            (((m : ℤ) + 1 : ℤ) : ZMod p) * (((m : ℤ) + 2 : ℤ) : ZMod p) := by
          simpa using h1
        rw [hn2] at h1'
        have hk1' : (2 : ZMod p) * (k : ZMod p) + 1 = 0 := by simpa using hk1
        rw [h1']
        push_cast
        rw [hk1']
        ring
      exact (mul_eq_zero.mp h2f).resolve_left h2ne
  exact OeisA217785Conjecture4R1H2Proof.case_odd_coprime k p hk hp hp2 hn1 hk1
namespace SunFamilies
open Polynomial OeisA217785
end SunFamilies
namespace SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hp : P.IsMaximal]
  {x y : R} {m n : ℕ}

def Exact (P : Ideal R) (x : R) (m : ℕ) : Prop := x ∈ P^m ∧ x ∉ P^(m+1)

noncomputable def ord (P : Ideal R) (x : R) : ℕ := multiplicity P (Ideal.span {x})

omit hp in
lemma Exact.eq (h : Exact P x m) : ord P x = m := by
  apply multiplicity_eq_of_dvd_of_not_dvd
  · rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact h.1
  · rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact h.2

lemma exact_ord (P : Ideal R) [hP : P.IsMaximal] (hx : x ≠ 0) : Exact P x (ord P x) := by
  classical
  have h : ∃ n : ℕ, x ∉ P^n := by
    by_contra! he
    have ht : x ∈ ⨅ n : ℕ, P^n := Ideal.mem_iInf.mpr he
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P hP.isPrime.ne_top,Ideal.mem_bot] at ht
    exact hx ht
  have h1 := Nat.find_spec h
  have h2 : Nat.find h ≠ 0 := fun hh => h1 (by simp [hh])
  have he : Exact P x (Nat.find h - 1) := by
    refine ⟨by_contradiction (Nat.find_min h (by omega)),?_⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]
  rwa [he.eq]

omit hp in
lemma Exact.unique (h : Exact P x m) (g : Exact P x n) : m = n := h.eq.symm.trans g.eq

omit hp in
lemma Exact.emul (h : Exact P x m) : emultiplicity P (Ideal.span {x}) = ↑m := by
  rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem]
  exact h

lemma Exact.mul (h : Exact P x m) (g : Exact P y n) (h0 : P ≠ ⊥) : Exact P (x*y) (m+n) := by
  have ht : emultiplicity P (Ideal.span {x*y}) = ↑(m+n) := by
    rw [← Ideal.span_singleton_mul_span_singleton,emultiplicity_mul (Ideal.prime_of_isPrime h0 hp.isPrime),
      h.emul,g.emul,Nat.cast_add]
  rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem] at ht
  exact ht

omit [IsDedekindDomain R] hp in
lemma unit (hx : x ∉ P) : Exact P x 0 := ⟨by simp,by simpa using hx⟩

lemma Exact.pow (h : Exact P x m) (h0 : P ≠ ⊥) (k : ℕ) : Exact P (x^k) (k*m) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact unit (fun h => hp.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h h0

omit [IsDedekindDomain R] hp in
lemma Exact.pos (h : Exact P x m) : 0 < m ↔ x ∈ P := by
  constructor
  · exact fun he => Ideal.pow_le_self he.ne' h.1
  · intro he
    by_contra! hn
    exact h.2 (by simpa [show m = 0 by omega] using he)

omit [IsDedekindDomain R] hp in
lemma Exact.nz (h : Exact P x m) : x ≠ 0 := by
  rintro rfl
  exact h.2 (Ideal.zero_mem _)

omit [IsDedekindDomain R] hp in
lemma Exact.lower (h : Exact P x m) (hn : n ≤ m) : x ∈ P^n := Ideal.pow_le_pow_right hn h.1

omit [IsDedekindDomain R] hp in
lemma Exact.add_hi (h : Exact P x m) (hy : y ∈ P^(m+1)) : Exact P (x+y) m := by
  refine ⟨(P^m).add_mem h.1 (Ideal.pow_le_pow_right (by omega : m ≤ m+1) hy),fun he => h.2 ?_⟩
  simpa using (P^(m+1)).sub_mem he hy

lemma Exact.div (h : Exact P (x*y) n) (g : Exact P x m) (h0 : P ≠ ⊥) :
    m ≤ n ∧ Exact P y (n-m) := by
  have hy := exact_ord P (right_ne_zero_of_mul h.nz)
  rw [h.unique (g.mul hy h0),Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _,hy⟩
end SunNewton
namespace SunNewton
variable {p a M k i : ℕ}

lemma double_choose (hM : 2 ≤ M) (hk : 2 ≤ k) :
    M.choose k * (k*(k-1)) = M*(M-1)*(M-2).choose (k-2) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hM
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hk
  rw [hu,hv,add_comm 2 u,add_comm 2 v,Nat.add_sub_cancel,Nat.add_sub_cancel]
  rw [show v+2-1 = v+1 by omega,show u+2-1 = u+1 by omega]
  rw [← mul_assoc, ← Nat.add_one_mul_choose_eq (u+1) (v+1),mul_assoc,
    ← Nat.add_one_mul_choose_eq, mul_assoc]

lemma choose_prev (hp : p.Prime) (hd : p^i ∣ M) (hk : k < p^i) (hm : 0 < M) :
    ¬ p ∣ (M-1).choose k := by
  induction k with
  | zero => simpa using hp.not_dvd_one
  | succ k ih =>
    have hv : p ∣ M.choose (k+1) := by
      have h1 : p^i ∣ M.choose (k+1) * (k+1) := by
        have hh := Nat.add_one_mul_choose_eq (M-1) k
        rw [Nat.sub_add_cancel hm] at hh
        rw [← hh]
        exact dvd_mul_of_dvd_left hd _
      by_contra hn
      have hcop := (hp.coprime_iff_not_dvd.mpr hn).pow_left i
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk (hcop.dvd_of_dvd_mul_left h1)
    have h2 := Nat.choose_succ_succ (M-1) k
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one,Nat.sub_add_cancel hm] at h2
    rw [h2] at hv
    exact fun h => ih (by omega) ((Nat.dvd_add_left h).mp hv)

lemma choose_power (hp : p.Prime) (hd : p^i ∣ M) (hm : 0 < M) :
    (M.choose (p^i)).factorization p + i = M.factorization p := by
  have ht : 0 < p^i := pow_pos hp.pos _
  have he := Nat.add_one_mul_choose_eq (M-1) (p^i-1)
  rw [Nat.sub_add_cancel hm,Nat.sub_add_cancel ht] at he
  have h1 := choose_prev hp hd (by omega : p^i-1 < p^i) hm
  have h2 := Nat.le_of_dvd hm hd
  have h3 := congrArg (fun z : ℕ => z.factorization p) he

  rw [Nat.factorization_mul hm.ne' (Nat.choose_pos (by omega)).ne',
    Nat.factorization_mul (Nat.choose_pos h2).ne' ht.ne', Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_pow, Finsupp.smul_apply,
    hp.factorization_self, smul_eq_mul, mul_one,add_zero] at h3
  exact h3.symm

lemma choose_node (hp : p.Prime) (hi : 1 ≤ i) (hM : 2 ≤ M)
    (hd : p^i ∣ M ∨ p^i ∣ M-1) :
    (M.choose (p^i)).factorization p + i = (M*(M-1)).factorization p := by
  have ht := pow_dvd_pow p hi
  rw [pow_one] at ht
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
  rcases hd with h|h
  · have hn : ¬p ∣ M-1 := fun hh => hp.not_dvd_one (by
      simpa [Nat.sub_sub_self (by omega : 1 ≤ M)] using Nat.dvd_sub (ht.trans h) hh)
    rw [Nat.factorization_eq_zero_of_not_dvd hn,add_zero]
    exact choose_power hp h (by omega)
  · have hn : ¬p ∣ M := fun hh => hp.not_dvd_one (by
      simpa [Nat.sub_sub_self (by omega : 1 ≤ M)] using Nat.dvd_sub hh (ht.trans h))
    have hlt := Nat.le_of_dvd (by omega : 0 < M-1) h
    have hn' : ¬p ∣ M-p^i := fun hh => hn (by
      simpa [Nat.sub_add_cancel (by omega : p^i ≤ M)] using dvd_add hh ht)
    have he := Nat.choose_mul_succ_eq (M-1) (p^i)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M)] at he
    have hf := congrArg (fun z : ℕ => z.factorization p) he

    rw [Nat.factorization_mul (Nat.choose_pos hlt).ne' (by omega),
      Nat.factorization_mul (Nat.choose_pos (by omega)).ne' (by omega),Finsupp.add_apply,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,
      Nat.factorization_eq_zero_of_not_dvd hn',add_zero,add_zero] at hf
    rw [Nat.factorization_eq_zero_of_not_dvd hn,zero_add,← hf]
    exact choose_power hp h (by omega)
end SunNewton
namespace SunNewton
variable {p a M i k : ℕ}

lemma split_pow (hp : p.Prime) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) :
    p^i ∣ M ∨ p^i ∣ M-1 := by
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hi
  by_cases h : p ∣ M
  · have hn : ¬p ∣ M-1 := fun hh => hp.not_dvd_one (by
      simpa [Nat.sub_sub_self (by omega : 1 ≤ M)] using Nat.dvd_sub h hh)
    rw [Nat.factorization_eq_zero_of_not_dvd hn,add_zero] at hi
    exact Or.inl ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hi)
  · rw [Nat.factorization_eq_zero_of_not_dvd h,zero_add] at hi
    exact Or.inr ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hi)

lemma split_bound (hp : p.Prime) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) : p^i ≤ M := by
  rcases split_pow hp hM hi with h|h
  · exact Nat.le_of_dvd (by omega) h
  · exact (Nat.le_of_dvd (by omega) h).trans (by omega)

lemma choose_lower (_hp : p.Prime) (hk : 2 ≤ k) (hk' : k ≤ M) :
    (M*(M-1)).factorization p ≤ (M.choose k).factorization p + (k*(k-1)).factorization p := by
  have hv := congrArg (fun z : ℕ => z.factorization p) (double_choose (by omega : 2 ≤ M) hk)
  rw [Nat.factorization_mul (Nat.choose_pos hk').ne' (Nat.mul_pos (by omega) (by omega)).ne',
    Nat.factorization_mul (Nat.mul_pos (by omega) (by omega)).ne' (Nat.choose_pos (by omega)).ne',
    Finsupp.add_apply,Finsupp.add_apply] at hv
  omega

def node (p i : ℕ) := if i = 0 then 2 else p^i

lemma node_pos (hp : 2 < p) (i : ℕ) : 2 ≤ node p i := by
  unfold node
  split
  · exact le_rfl
  · exact (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)

lemma node_le (hp : p.Prime) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) : node p i ≤ M := by
  unfold node
  split
  · exact hM
  · exact split_bound hp hM hi

lemma node_eq (hp : p.Prime) (hp2 : 2 < p) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) :
    (M.choose (node p i)).factorization p + i = (M*(M-1)).factorization p := by
  by_cases h : i = 0
  · subst i
    have he := double_choose hM (show 2 ≤ 2 from le_rfl)
    have he' : M.choose 2 * 2 = M*(M-1) := by simpa using he
    have hv := congrArg (fun z : ℕ => z.factorization p) he'
    rw [Nat.factorization_mul (Nat.choose_pos hM).ne' (by decide),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hp2)] at hv
    exact hv
  rw [node,if_neg h]
  exact choose_node hp (by omega) hM (split_pow hp hM hi)

lemma dominates (hp : p.Prime) (hk : 2 ≤ k) (hk' : k ≤ M) :
    ∃ i ≤ (M*(M-1)).factorization p, node p i ≤ k ∧
      (M*(M-1)).factorization p - i ≤ (M.choose k).factorization p := by
  have := choose_lower hp hk hk'
  let i := (M*(M-1)).factorization p - (M.choose k).factorization p
  refine ⟨i, Nat.sub_le _ _,?_,by unfold i; omega⟩
  unfold node
  split
  · exact hk
  · exact split_bound hp hk (by unfold i; omega)
end SunNewton
namespace SunNewton
open NumberField IsDedekindDomain
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]

omit [NumberField L] hp in
lemma under_nat (P : Ideal (𝓞 L)) [P.LiesOver (Ideal.span {(p : ℤ)})] {n : ℕ} :
    (n : 𝓞 L) ∈ P ↔ p ∣ n := by
  have h := Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) (n : ℤ)
  rw [Ideal.mem_span_singleton, map_natCast] at h
  exact h.symm.trans (by exact_mod_cast Iff.rfl)

lemma ram_exact (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    Exact P (p : 𝓞 L) (P.ramificationIdx ℤ) := by
  have he := exact_ord P (show (p : 𝓞 L) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  let J := Ideal.span {(p : ℤ)}
  have hJ : J ≠ ⊥ := by simpa [J] using hp.out.ne_zero
  have hmap : J.map (algebraMap ℤ (𝓞 L)) = Ideal.span {(p : 𝓞 L)} := by
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx J P hJ]
  rwa [Ideal.ramificationIdx'_spec (n := ord P p)
    (by rw [hmap,Ideal.span_singleton_le_iff_mem];exact he.1)
    (by rw [hmap,Ideal.span_singleton_le_iff_mem];exact he.2)]

lemma over_ne (p : ℕ) [h : Fact p.Prime] (P : Ideal (𝓞 L))
    [P.LiesOver (Ideal.span {(p : ℤ)})] : P ≠ ⊥ := by
  have hh := (under_nat (p := p) P).mpr (dvd_refl p)
  intro he
  rw [he,Ideal.mem_bot] at hh
  exact h.out.ne_zero (by exact_mod_cast hh)

lemma nat_exact (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})]
    {n : ℕ} (hn : n ≠ 0) :
    Exact P (n : 𝓞 L) (n.factorization p * P.ramificationIdx ℤ) := by
  let m := n / p^(n.factorization p)
  have hm : ¬p ∣ m := Nat.not_dvd_ordCompl hp.out hn
  have he : p^(n.factorization p) * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have h := ((ram_exact (p := p) P).pow (over_ne p P) (n.factorization p)).mul
    (unit (mt (under_nat (p := p) P).mp hm)) (over_ne p P)
  rwa [← Nat.cast_pow,← Nat.cast_mul,he,add_zero] at h

omit hP in
lemma exact_smul (σ : P.inertia Gal(L/ℚ)) {x : 𝓞 L} {m : ℕ} (hx : Exact P x m) :
    Exact P (σ.val • x) m := by
  refine ⟨SunLift.preserves σ _ hx.1,fun h => hx.2 ?_⟩
  simpa using SunLift.preserves σ⁻¹ _ h
end SunNewton
namespace SunNewton
variable {p a e d i j w : ℕ}

def width (p i : ℕ) := if i = 0 then p-2 else p^i*(p-1)

def weight (p a e d i : ℕ) := (a-i)*e + node p i*d

def Low (p a e d i : ℕ) := i ≤ a ∧ ∀ j ≤ a, weight p a e d i ≤ weight p a e d j

lemma node_step (hp : 2 < p) (i : ℕ) : node p (i+1) = node p i + width p i := by
  simp only [node,width,Nat.succ_ne_zero,if_false,pow_succ]
  split
  · subst i
    simp only [pow_zero,one_mul]
    omega
  · rw [Nat.mul_sub,mul_one,Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (by omega))]

lemma width_mono (hp : 2 < p) (h : i ≤ j) : width p i ≤ width p j := by
  unfold width
  split
  · split
    · exact le_rfl
    · exact (show p-2 ≤ p-1 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · rw [if_neg (by omega : j ≠ 0)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

lemma weight_step (hp : 2 < p) (hi : i < a) :
    weight p a e d (i+1) + e = weight p a e d i + width p i*d := by
  unfold weight
  rw [node_step hp,add_mul,show a-i = a-(i+1)+1 by omega, add_mul,one_mul]
  omega

lemma two_low (hp : 2 < p) (hi : Low p a e d i) (hj : Low p a e d j) (hij : i < j) :
    width p i*d = e := by
  have h₁ := hi.2 (i+1) (by have := hj.1; omega)
  have h₂ := hj.2 (j-1) (by have := hj.1; omega)
  have h₃ := weight_step (e := e) (d := d) hp (show i < a by have := hj.1; omega)
  have h₄ := weight_step (e := e) (d := d) hp (show j-1 < a by have := hj.1; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h₄
  have h₅ := Nat.mul_le_mul_right d (width_mono hp (by omega : i ≤ j-1))
  omega

lemma low_exists (p a e d : ℕ) : ∃ i, Low p a e d i := by
  obtain ⟨i,hi,h⟩ := Finset.exists_min_image (Finset.range (a+1)) (weight p a e d)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),
    fun j hj => h j (Finset.mem_range.mpr (by omega))⟩

lemma two_slopes (hp : 2 < p) (hi : Low p a e d i) (hj : Low p a e d j) (h : i ≠ j) :
    ∃ t < a, width p t*d = e := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨i,lt_of_lt_of_le h hj.1,two_low hp hi hj h⟩
  · exact ⟨j,lt_of_lt_of_le h hi.1,two_low hp hj hi h⟩

lemma first_low (hp : 2 < p) (h : e ≤ (p-2)*d) : Low p a e d 0 := by
  refine ⟨Nat.zero_le _,?_⟩
  intro j hj
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have he := weight_step (e := e) (d := d) hp (show j < a by omega)
    have hm := Nat.mul_le_mul_right d (width_mono hp (Nat.zero_le j))
    rw [show width p 0 = p-2 from rfl] at hm
    exact (ih (by omega)).trans (by omega)

lemma low_derivative (hp : 2 < p) (ha : 1 ≤ a) (he : 0 < e)
    (hw : (p-2)*w < e) (hi : Low p a e d i)
    (ht : weight p a e d i = a*e+w+d) :
    (p-1)*d = e+w := by
  have h1 := hi.2 1 ha
  have hu : weight p a e d 1 + e = a*e + p*d := by
    unfold weight
    rw [show node p 1 = p by simp [node],add_right_comm,← Nat.succ_mul,Nat.succ_eq_add_one,
      Nat.sub_add_cancel ha]
  have hd : e+w ≤ (p-1)*d := by rw [Nat.sub_mul,one_mul]; omega
  have hdp : w < d := by
    by_contra! h
    have hn := Nat.mul_le_mul_left (p-1) h
    rw [Nat.sub_mul,one_mul] at hd
    simp only [Nat.sub_mul,one_mul] at hn
    rw [Nat.sub_mul,two_mul] at hw
    omega
  rcases i with _|i
  · rw [weight,show node p 0 = 2 from rfl,Nat.sub_zero,two_mul] at ht
    omega
  rcases i with _|i
  · change weight p a e d 1 = a*e+w+d at ht
    rw [Nat.sub_mul,one_mul]
    omega
  have hv := hi.2 (i+1) (by have := hi.1; omega)
  have hs := weight_step (e := e) (d := d) hp (show i+1 < a from hi.1)
  have hh : p^(i+1) ≥ 2 := (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)
  rw [width,if_neg (by omega : i+1 ≠ 0), mul_assoc (p^(i+1))] at hs
  have hm := Nat.mul_le_mul hh hd
  omega
end SunNewton
namespace SunNewton
open NumberField Finset
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x t : 𝓞 L} {M a d e i k : ℕ}

lemma term_le (_hp2 : 2 < p) (ha : (M*(M-1)).factorization p = a)
    (hd : 0 < d) (hi : Low p a e d i) (hk : 2 ≤ k) (hk' : k ≤ M) :
    weight p a e d i ≤ (M.choose k).factorization p * e + k*d ∧
    ((M.choose k).factorization p * e + k*d = weight p a e d i →
      ∃ j, Low p a e d j ∧ k = node p j) := by
  obtain ⟨j,hj,hjk,hv⟩ := dominates hp.out hk hk'
  rw [ha] at hj hv
  have hle := hi.2 j hj
  have hm := Nat.mul_le_mul_right e hv
  have hm' := Nat.mul_le_mul_right d hjk
  have ht : weight p a e d j ≤ (M.choose k).factorization p * e + k*d :=
    Nat.add_le_add hm hm'
  refine ⟨hle.trans ht,fun he => ⟨j,⟨hj,fun r hr => ht.trans (he.symm ▸ hi.2 r hr)⟩,?_⟩⟩
  apply le_antisymm _ hjk
  by_contra! hn
  have hlt := Nat.mul_lt_mul_of_pos_right hn hd
  unfold weight at *
  omega

lemma term_exact (hx : x ∉ P) (ht : Exact P t d) (hk : k ≤ M) :
    Exact P (t^k*x^(M-k)*(M.choose k : 𝓞 L))
      ((M.choose k).factorization p * P.ramificationIdx ℤ + k*d) := by
  have h0 := over_ne p P
  have h := ((ht.pow h0 k).mul ((unit hx).pow h0 (M-k)) h0).mul
    (nat_exact (p := p) P (Nat.choose_pos hk).ne') h0
  rwa [mul_zero,add_zero,add_comm] at h

lemma taylor {R : Type} [CommRing R] (x t : R) {M : ℕ} (hM : 2 ≤ M) :
    (∑ k ∈ Icc 2 M, t^k*x^(M-k)*(M.choose k : R)) =
      (x+t)^M - x^M - M*x^(M-1)*t := by
  let f := fun k => t^k*x^(M-k)*(M.choose k : R)
  have h : range (M+1) = insert 0 (insert 1 (Icc 2 M)) := by
    ext k
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [add_comm x t,add_pow,h,sum_insert (by simp),sum_insert (by simp)]
  simp only [pow_zero,pow_one,one_mul, Nat.sub_zero,Nat.choose_zero_right,Nat.choose_one_right,
    Nat.cast_one,mul_one]
  ring

set_option maxHeartbeats 600000 in
lemma minimum_terms (hp2 : 2 < p) (hM : 2 ≤ M) (hx : x ∉ P)
    (ha : (M*(M-1)).factorization p = a) (he : P.ramificationIdx ℤ = e)
    (ht : Exact P t d) (hd : 0 < d) (hi : Low p a e d i) :
    let S := (x+t)^M - x^M - M*x^(M-1)*t
    S ∈ P^(weight p a e d i) ∧
      (Exact P S (weight p a e d i) ∨ ∃ r < a, width p r*d = e) := by
  intro S
  let f := fun k => t^k*x^(M-k)*(M.choose k : 𝓞 L)
  have hf (k : ℕ) (hk : k ∈ Icc 2 M) : Exact P (f k) ((M.choose k).factorization p * e + k*d) :=
    he ▸ term_exact (p := p) hx ht (mem_Icc.mp hk).2
  have hS : S = ∑ k ∈ Icc 2 M, f k := (taylor x t hM).symm
  rw [hS]
  refine ⟨Ideal.sum_mem _ fun k hk => (hf k hk).lower
    (term_le hp2 ha hd hi (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).1,?_⟩
  by_cases hc : ∃ r < a, width p r*d = e
  · exact Or.inr hc
  left
  have hi' : i ≤ (M*(M-1)).factorization p := ha.symm ▸ hi.1
  have hmem := mem_Icc.mpr ⟨node_pos hp2 i,node_le hp.out hM hi'⟩
  have heq := node_eq hp.out hp2 hM hi'
  rw [ha] at heq
  have ht' : Exact P (f (node p i)) (weight p a e d i) := by
    unfold weight
    rw [show a-i = (M.choose (node p i)).factorization p by omega]
    exact hf _ hmem
  rw [← add_sum_erase _ f hmem]
  apply ht'.add_hi
  apply Ideal.sum_mem
  intro k hk
  obtain ⟨hne,hk'⟩ := mem_erase.mp hk
  obtain ⟨hle,hmin⟩ := term_le hp2 ha hd hi (mem_Icc.mp hk').1 (mem_Icc.mp hk').2
  apply (hf _ hk').lower
  by_contra! h
  obtain ⟨j,hj,rfl⟩ := hmin (by omega)
  exact hc (two_slopes hp2 hi hj (by rintro rfl; contradiction))
end SunNewton
namespace SunNewton
open Finset Polynomial
variable {A R : Type} [Fintype A] [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [hP : P.IsMaximal] {e u : ℕ}

lemma scaled_cost [DecidableEq A] (w : A → ℕ) (s : Finset A) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e =
      ∑ i : A, if i ∈ s then u*w i else e := by
  rw [← sum_add_sum_compl s, mul_sum]
  congr 1
  · exact sum_congr rfl fun i hi => (if_pos hi).symm
  · rw [← card_compl,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => (if_neg (mem_compl.mp hi)).symm

lemma cost_bound (w : A → ℕ) (s t : Finset A)
    (hs : ∀ i, i ∈ s ↔ u*w i < e) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e ≤
    u*(∑ i ∈ t, w i) + (Fintype.card A - t.card)*e := by
  classical
  rw [scaled_cost,scaled_cost]
  apply sum_le_sum
  intro i _
  split_ifs with h h' h''
  · exact le_rfl
  · exact ((hs i).mp h).le
  · exact le_of_not_gt (mt (hs i).mpr h)
  · exact le_rfl

lemma cost_strict (w : A → ℕ) (s t : Finset A)
    (hs : ∀ i, i ∈ s ↔ u*w i < e) (ht : ¬ s ⊆ t) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e <
    u*(∑ i ∈ t, w i) + (Fintype.card A - t.card)*e := by
  classical
  rw [scaled_cost,scaled_cost]
  apply sum_lt_sum
  · intro i _
    split_ifs with h h' h''
    · exact le_rfl
    · exact ((hs i).mp h).le
    · exact le_of_not_gt (mt (hs i).mpr h)
    · exact le_rfl
  · obtain ⟨i,h,h'⟩ := not_subset.mp ht
    exact ⟨i, mem_univ i, by rw [if_pos h,if_neg h']; exact (hs i).mp h⟩

omit [Fintype A] in
lemma exact_prod (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, Exact P (x i) (w i))
    (s : Finset A) : Exact P (∏ i ∈ s, x i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact unit (fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (hw i).mul ih h0

lemma threshold_exact (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, Exact P (x i) (w i))
    (s : Finset A) (hs : ∀ i, i ∈ s ↔ u*w i < e) :
    Exact P ((∏ i, (X + C (x i))).coeff (Fintype.card A - s.card)) (∑ i ∈ s, w i) := by
  classical
  rw [Finset.prod_X_add_C_coeff _ _ (by rw [card_univ];omega),card_univ,
    Nat.sub_sub_self (card_le_univ s)]
  have hmem : s ∈ univ.powersetCard s.card := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  rw [← add_sum_erase _ _ hmem]
  apply (exact_prod h0 x w hw s).add_hi
  apply Ideal.sum_mem
  intro t ht
  obtain ⟨hne,ht'⟩ := mem_erase.mp ht
  have he := (mem_powersetCard.mp ht').2
  have hlt := cost_strict w s t hs (fun h => hne (eq_of_subset_of_card_le h he.le).symm)
  rw [he] at hlt
  apply (exact_prod h0 x w hw t).lower
  by_contra! hn
  have := Nat.mul_le_mul_left u (show (∑ i ∈ t, w i) ≤ ∑ i ∈ s, w i by omega)
  omega

lemma threshold_bound (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, Exact P (x i) (w i))
    (s : Finset A) (hs : ∀ i, i ∈ s ↔ u*w i < e) {k v : ℕ} (hk : k ≤ Fintype.card A)
    (hv : Exact P ((∏ i, (X + C (x i))).coeff k) v) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e ≤ u*v + k*e ∧
    (Fintype.card A - s.card < k → u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e < u*v + k*e) := by
  classical
  rw [Finset.prod_X_add_C_coeff _ _ (by rwa [card_univ]),card_univ] at hv
  obtain ⟨t,ht,hle⟩ : ∃ t ∈ univ.powersetCard (Fintype.card A - k), (∑ i ∈ t, w i) ≤ v := by
    by_contra! hn
    exact hv.2 (Ideal.sum_mem _ fun t ht => (exact_prod h0 x w hw t).lower (hn t ht))
  have he := (mem_powersetCard.mp ht).2
  have he' : Fintype.card A - t.card = k := by omega
  have hm := Nat.mul_le_mul_left u hle
  constructor
  · have h := cost_bound w s t hs
    rw [he'] at h
    exact h.trans (Nat.add_le_add_right hm _)
  · intro hlt
    have h := cost_strict w s t hs (fun h => by have := card_le_card h; omega)
    rw [he'] at h
    exact h.trans_le (Nat.add_le_add_right hm _)
end SunNewton
namespace SunNewton
variable {p a M j i k : ℕ}

lemma width_strict (hp : 2 < p) (h : i < j) : width p i < width p j := by
  rw [width,width,if_neg (show j ≠ 0 by omega)]
  split
  · exact (show p-2 < p-1 by omega).trans_le (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega : 1 < p) h) (by omega)

lemma node_mono (hp : 2 < p) (h : i ≤ j) : node p i ≤ node p j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [node_step hp]; exact ih.trans (Nat.le_add_right _ _)

lemma last_vertex (hp : 2 < p) (hj : j < a) (hi : i ≤ a) :
    weight p a (width p j) 1 (j+1) ≤ weight p a (width p j) 1 i ∧
    (j+1 < i → weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 i) := by
  rcases le_or_gt i (j+1) with h|h
  · refine ⟨?_,fun ht => (not_lt_of_ge h ht).elim⟩
    suffices aux : ∀ r, i ≤ r → r ≤ j+1 →
        weight p a (width p j) 1 r ≤ weight p a (width p j) 1 i from aux _ h le_rfl
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r _ ih =>
      intro hl
      have hs := weight_step (d := 1) (e := width p j) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_mono hp (show r ≤ j by omega)
      exact le_trans (by omega) (ih (by omega))
  · suffices aux : weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 i from
      ⟨aux.le,fun _ => aux⟩
    have hl : j+1 ≤ i := h.le
    suffices aux : ∀ r, j+1 ≤ r → r ≤ a → j+1 < r →
        weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 r from aux _ hl hi (by omega)
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => omega
    | succ r hr ih =>
      intro hle _
      have hs := weight_step (d := 1) (e := width p j) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_strict hp (show j < r by omega)
      rcases hr.eq_or_lt with he|he
      · rw [he]
        omega
      · exact (ih (by omega) he).trans (by omega)

lemma last_coeff (hp : p.Prime) (hp2 : 2 < p) (ha : (M*(M-1)).factorization p = a)
    (hj : j < a) (hk : 2 ≤ k) (hk' : k ≤ M) :
    let f := fun t => (M.choose t).factorization p * width p j + t
    f (node p (j+1)) ≤ f k ∧ (node p (j+1) < k → f (node p (j+1)) < f k) := by
  let : Fact p.Prime := ⟨hp⟩
  intro f
  have hi : Low p a (width p j) 1 (j+1) := ⟨hj, fun i hi => (last_vertex hp2 hj hi).1⟩
  have heq := node_eq hp hp2 (by omega : 2 ≤ M) (by rw [ha]; exact hj : j+1 ≤ (M*(M-1)).factorization p)
  rw [ha] at heq
  have h : f (node p (j+1)) = weight p a (width p j) 1 (j+1) := by
    unfold f weight
    rw [show a-(j+1) = (M.choose (node p (j+1))).factorization p by omega,mul_one]
  rw [h]
  obtain ⟨hle,hm⟩ := term_le hp2 ha (show 0 < 1 by decide) hi hk hk'
  rw [mul_one] at hle hm
  refine ⟨hle,fun ht => hle.lt_of_ne fun he => ?_⟩
  obtain ⟨i,hii,rfl⟩ := hm he.symm
  have hgt : j+1 < i := lt_of_not_ge fun h => ht.not_ge (node_mono hp2 h)
  exact ((last_vertex hp2 hj hii.1).2 hgt).not_ge (hii.2 _ hj)
end SunNewton
namespace SunNewton
open Finset Polynomial NumberField
variable {A R : Type} [Fintype A] [CommRing R] [IsDomain R] {n p j a : ℕ}

lemma binomial_coeff (hc : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) (k : ℕ) :
    (∏ i, (X + C (1-x i))).coeff k = ((n+2).choose (k+2) : R) := by
  have h := congrArg (fun f : R[X] => f.comp (X + 1)) (SunResidue.sparse_factor hc x hx hu hr)
  simp only [mul_comp,Polynomial.prod_comp,sub_comp,X_comp,C_comp,one_comp,add_sub_cancel_right,pow_comp,
    add_comp] at h
  simp only [map_sub,map_one,← add_sub_assoc]
  rw [← coeff_mul_X_pow _ 2 k,h,coeff_add,coeff_X_add_one_pow]
  rw [coeff_sub,coeff_C,if_neg (by omega),coeff_C_mul,coeff_add,coeff_X,coeff_one]
  simp

lemma count_at_vertex {b e u : ℕ} (he : 0 < e)
    (f : ℕ → ℕ) (hb : 2 ≤ b) (_hb' : b ≤ n+2)
    (h : ∀ k, 2 ≤ k → k ≤ n+2 → f b*u+b ≤ f k*u+k ∧ (b < k → f b*u+b < f k*u+k))
    {r : ℕ} (hr : r ≤ n)
    (hw : u*(f (r+2)*e) + r*e ≤ u*(f b*e) + (b-2)*e)
    (ht : r < b-2 → u*(f (r+2)*e) + r*e < u*(f b*e) + (b-2)*e) :
    r+2 = b := by
  obtain ⟨hle,hlt⟩ := h (r+2) (by omega) (by omega)
  have eq : u*(f b*e) + (b-2)*e + 2*e = (f b*u+b)*e := by
    rw [add_assoc,← add_mul,Nat.sub_add_cancel hb]; ring
  have eq' : u*(f (r+2)*e) + r*e + 2*e = (f (r+2)*u+(r+2))*e := by ring
  rcases lt_trichotomy (r+2) b with h'|h'|h'
  · have := Nat.mul_le_mul_right e hle
    have := ht (by omega)
    omega
  · exact h'
  · have := Nat.mul_lt_mul_of_pos_right (hlt h') he
    omega
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]

lemma count_layers (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : j < a) (s : Finset A)
    (hs : ∀ i, i ∈ s ↔ width p j * ord P (1-x i) < P.ramificationIdx ℤ) :
    n-s.card+2 = p^(j+1) := by
  classical
  let w (i : A) := ord P (1-x i)
  let f (k : ℕ) := ((n+2).choose k).factorization p
  have hw (i : A) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have h0 := over_ne p P
  have he := ((ram_exact (p := p) P).pos).mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hcoeff (k : ℕ) (hk : k ≤ n) :
      Exact P ((∏ i, (X + C (1-x i))).coeff k) (f (k+2)*P.ramificationIdx ℤ) := by
    rw [binomial_coeff hc x hx hu hr]
    exact nat_exact P (Nat.choose_pos (by omega)).ne'
  have hsmall := card_le_univ s
  rw [hc] at hsmall
  have hsum := threshold_exact h0 _ w hw s hs
  rw [hc] at hsum
  have hval := hsum.unique (hcoeff (n-s.card) (by omega))
  let b := node p (j+1)
  have hb : 2 ≤ b := node_pos hp2 _
  have hb' : b ≤ n+2 := node_le hp.out (by omega) (by rw [ha];exact hj)
  have ht := threshold_bound h0 _ w hw s hs (by rw [hc];omega : b-2 ≤ Fintype.card A)
    (hcoeff (b-2) (by omega))
  rw [hc,hval,Nat.sub_add_cancel hb] at ht
  have hh := count_at_vertex he f hb hb' (fun _ => last_coeff hp.out hp2 ha hj)
    (Nat.sub_le _ _) ht.1 ht.2
  simpa [b,node] using hh
end SunNewton
namespace SunNewton
open NumberField
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x y : 𝓞 L} {n a d e w : ℕ}

lemma root_order (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : P.ramificationIdx ℤ = e)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (ht : Exact P (1-x) d) (hd : 0 < d) :
    ∃ r < a, width p r*d = e := by
  obtain ⟨i,hi⟩ := low_exists p a e d
  have ht' : Exact P (x-1) d := by
    constructor
    · simpa using (P^d).neg_mem ht.1
    · exact fun h => ht.2 (by simpa using (P^(d+1)).neg_mem h)
  have h₁ : (1 : 𝓞 L) ∉ P := fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have h := (minimum_terms hp2 (by omega : 2 ≤ n+2) h₁ ha he ht' hd hi).2
  apply h.resolve_left
  intro h
  apply h.nz
  rw [add_sub_cancel,hr,one_pow,one_pow]
  push_cast
  ring

lemma derivative_order (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : P.ramificationIdx ℤ = e) (hx : x ∉ P)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hy : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hw : Exact P (1-x) w) (hd : Exact P (y-x) d) :
    Exact P ((x+(y-x))^(n+2) - x^(n+2) - ((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) (a*e+w+d) := by
  have h₀ := over_ne p P
  have h := nat_exact (p := p) P (Nat.mul_ne_zero (by omega) (by omega) : (n+2)*(n+2-1) ≠ 0)
  rw [ha,he] at h
  have h' := (h.mul hw h₀).mul hd h₀
  have heq : (((n+2)*(n+2-1) : ℕ) : 𝓞 L)*(1-x)*(y-x) =
      x * ((x+(y-x))^(n+2) - x^(n+2) - ((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) := by
    rw [add_sub_cancel,hy,hr,mul_sub x,show x*(((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) =
      ((n+2 : ℕ) : 𝓞 L)*x^(n+2)*(y-x) by rw [show n+2-1 = n+1 by omega,pow_succ' x (n+1)]; ring,hr]
    rw [show n+2-1 = n+1 by omega]
    push_cast
    ring
  rw [heq] at h'
  exact (h'.div (unit hx) h₀).2

lemma pair_order (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (ha' : 1 ≤ a) (he : P.ramificationIdx ℤ = e) (hx : x ∉ P)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hy : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hw : Exact P (1-x) w) (hd : Exact P (y-x) d)
    (hw' : (p-2)*w < e) (hd' : 0 < d) :
    (p-1)*d = e+w ∨ ∃ r < a, 1 ≤ r ∧ width p r*d = e := by
  obtain ⟨i,hi⟩ := low_exists p a e d
  obtain ⟨hmem,h⟩ := minimum_terms hp2 (by omega : 2 ≤ n+2) hx ha he hd hd' hi
  have hder := derivative_order ha he hx hr hy hw hd
  rcases h with h|⟨r,hra,h⟩
  · exact Or.inl (low_derivative hp2 ha' (by omega) hw' hi (h.unique hder))
  by_cases hr0 : r = 0
  · subst r
    rw [show width p 0 = p-2 from rfl] at h
    have hz := first_low (a := a) hp2 h.ge
    have hv := hz.2 i hi.1
    change a*e+2*d ≤ weight p a e d i at hv
    rw [two_mul] at hv
    have hwd : w < d := lt_of_not_ge fun hn => by
      have := Nat.mul_le_mul_left (p-2) hn
      omega
    exact (hder.2 (Ideal.pow_le_pow_right (by omega : a*e+w+d+1 ≤ weight p a e d i) hmem)).elim
  exact Or.inr ⟨r,hra,by omega,h⟩
end SunNewton
namespace SunNewton
open NumberField IsDedekindDomain MulAction Finset
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hP : P.IsMaximal]
    {x y : R} {k : ℕ}

lemma fraction (hx : Exact P x k) (hy : Exact P y k) (h0 : P ≠ ⊥) :
    ∃ a b : R, a ∉ P ∧ b ∉ P ∧ x*a = y*b := by
  obtain ⟨J,hJ⟩ : P^k ∣ Ideal.span {y} := by
    rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact hy.1
  have hnp : ¬ J ≤ P := by
    intro h
    apply hy.2
    rw [← Ideal.span_singleton_le_iff_mem,hJ,pow_succ]
    exact Ideal.mul_mono le_rfl h
  obtain ⟨a,ha,hap⟩ := SetLike.not_le_iff_exists.mp hnp
  have hh := Ideal.mul_mem_mul hx.1 ha
  rw [← hJ,Ideal.mem_span_singleton] at hh
  obtain ⟨b,hb⟩ := hh
  refine ⟨a,b,hap,fun h => ?_,hb⟩
  have hh := Ideal.mul_mem_mul hy.1 h
  rw [← pow_succ,← hb] at hh
  exact (hx.mul (unit hap) h0).2 hh
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] {p : ℕ} [hp : Fact p.Prime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

lemma order_fixed (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
    ∀ (z : 𝓞 M) (d : ℕ), Exact Q (algebraMap (𝓞 M) (𝓞 L) z) d →
      Q.ramificationIdx ℤ ∣ d := by
  intro M z d hz
  let J := Q.under (𝓞 M)
  let : J.IsMaximal := Ideal.IsMaximal.under _ Q
  have hpQ := (under_nat (p := p) Q).mpr (dvd_refl p)
  have h1 : (p : 𝓞 M) ∈ J := (Ideal.mem_under _ _).mpr (by simpa using hpQ)
  have h0 : J ≠ ⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at h1
    exact hp.out.ne_zero (by exact_mod_cast h1)
  have ht : Exact J (p : 𝓞 M) 1 := ⟨by simpa using h1,SunTame.unramified (p := p) Q⟩
  have hz0 : z ≠ 0 := fun h => hz.nz (by rw [h,map_zero])
  let m := ord J z
  have hm := ht.pow h0 m
  rw [mul_one] at hm
  obtain ⟨a,b,ha,hb,he⟩ := fraction (exact_ord J hz0) hm h0
  let f := algebraMap (𝓞 M) (𝓞 L)
  have ha' : f a ∉ Q := mt (Ideal.mem_under _ _).mpr ha
  have hb' : f b ∉ Q := mt (Ideal.mem_under _ _).mpr hb
  have he' := congrArg f he
  rw [map_mul,map_mul,map_pow,map_natCast] at he'
  have h := hz.mul (unit ha') (over_ne p Q)
  rw [show algebraMap (𝓞 M) (𝓞 L) z * f a = _ from he'] at h
  have ht' := ((ram_exact (p := p) Q).pow (over_ne p Q) m).mul (unit hb') (over_ne p Q)
  exact ⟨m, (h.unique ht').trans (mul_comm _ _)⟩

lemma orbit_order {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (x : A → 𝓞 L)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (i : A) {d : ℕ} (hd : Exact Q (x i) d) :
    Q.ramificationIdx ℤ ∣ (orbit (Q.inertia Gal(L/ℚ)) i).ncard * d := by
  classical
  let I := Q.inertia Gal(L/ℚ)
  let s := (orbit I i).toFinset
  have hi (σ : Gal(L/ℚ)) (hσ : σ ∈ I) (j : A) : σ • j ∈ s ↔ j ∈ s := by
    let u : I := ⟨σ,hσ⟩
    change u • j ∈ (orbit I i).toFinset ↔ j ∈ (orbit I i).toFinset
    simp only [Set.mem_toFinset,← orbit_eq_iff,orbit_smul]
  obtain ⟨z,hz⟩ := SunBlocks.fixed_product Q x he s hi
  apply order_fixed p Q z
  rw [hz,Set.ncard_eq_toFinset_card',← smul_eq_mul,← sum_const]
  have ht : ∀ j ∈ s, Exact Q (x j) d := by
    intro j hj
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hj
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact exact_smul σ hd
  change Exact Q (∏ j ∈ s, x j) (∑ _j ∈ s, d)
  suffices h : ∀ t ⊆ s, Exact Q (∏ j ∈ t, x j) (∑ _j ∈ t, d) from h _ (subset_refl _)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    rw [prod_empty,sum_empty]
    exact unit (fun he => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr he))
  | @insert j t hj ih =>
    intro h
    rw [prod_insert hj,sum_insert hj]
    exact (ht j (h (mem_insert_self _ _))).mul (ih (fun _ hu => h (mem_insert_of_mem hu))) (over_ne p Q)
end SunNewton
namespace SunNewton
open NumberField IsDedekindDomain MulAction
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hP : P.IsMaximal]
    {x y : R} {d k : ℕ}

lemma expand (hx : Exact P x d) (hy : y ∈ P^d) (h0 : P ≠ ⊥) :
    ∃ c : R, y-c*x ∈ P^(d+1) := by
  have he := Ideal.irreducible_pow_sup_of_ge (show Ideal.span {x} ≠ ⊥ by
    rw [Ne,Ideal.span_singleton_eq_bot];exact hx.nz) (Ideal.prime_of_isPrime h0 hP.isPrime).irreducible
    (d+1) (by rw [hx.emul]; exact_mod_cast Nat.le_succ d)
  rw [show multiplicity P (Ideal.span {x}) = d from hx.eq] at he
  rw [← he,Submodule.mem_sup] at hy
  obtain ⟨z,hz,w,hw,rfl⟩ := hy
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton'.mp hw
  exact ⟨c,by simpa using hz⟩

omit [IsDedekindDomain R] hP in
lemma pow_error (hx : x ∈ P^d) (hy : y ∈ P^d) (h : x-y ∈ P^(d+1)) (k : ℕ) :
    x^k-y^k ∈ P^(k*d+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := Ideal.mul_mem_mul ih hx
    have hv := Ideal.mul_mem_mul (Ideal.pow_mem_pow hy k) h
    rw [← pow_mul,mul_comm d k,← pow_add] at hv
    rw [← pow_add] at hh
    rw [pow_succ x,pow_succ y,Nat.succ_mul,show x^k*x-y^k*y = (x^k-y^k)*x+y^k*(x-y) by ring]
    exact Ideal.add_mem _ (by rwa [show k*d+d+1=k*d+1+d by omega]) (by rwa [add_assoc])
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [hQ : Q.IsMaximal] (σ : Q.inertia Gal(L/ℚ))

omit hQ in
lemma action_iter {z c : 𝓞 L} (hz : z ∈ Q^d) (h : σ.val • z-c*z ∈ Q^(d+1)) (k : ℕ) :
    (σ^k).val • z-c^k*z ∈ Q^(d+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := SunLift.preserves σ (d+1) ih
    rw [smul_sub,smul_mul',← mul_smul,← Subgroup.coe_mul,← pow_succ'] at ht
    have hu := Ideal.mul_mem_mul (σ.prop (c^k)) hz
    rw [← pow_succ'] at hu
    have hs := (Q^(d+1)).add_mem ht ((Q^(d+1)).add_mem (Ideal.mul_mem_left _ (σ.val • c^k) h)
      (Ideal.mul_mem_left _ c hu))
    rw [pow_succ c]
    convert hs using 1
    ring

lemma fixed_order {z t : 𝓞 L} (h0 : Q ≠ ⊥) (ht : Exact Q t d)
    (hz : z ∈ Q^d) (hf : σ.val • t = t) :
    σ.val • z - z ∈ Q^(d+1) := by
  obtain ⟨b,hb⟩ := expand ht hz h0
  have hu := SunLift.preserves σ (d+1) hb
  rw [smul_sub,smul_mul',hf] at hu
  have hv := Ideal.mul_mem_mul (σ.prop b) ht.1
  rw [← pow_succ'] at hv
  have hs := (Q^(d+1)).add_mem ((Q^(d+1)).sub_mem hu hb) hv
  convert hs using 1
  ring

lemma denominator {z t : 𝓞 L} (h0 : Q ≠ ⊥) (hz : Exact Q z d)
    (ht : Exact Q t (k*d)) (hf : σ.val • t = t) :
    (σ^k).val • z-z ∈ Q^(d+1) := by
  obtain ⟨c,hc⟩ := expand hz (SunLift.preserves σ d hz.1) h0
  have hpow := pow_error (SunLift.preserves σ d hz.1) (Ideal.mul_mem_left _ _ hz.1) hc k
  rw [← smul_pow',mul_pow] at hpow
  have hpow' := hz.pow h0 k
  have hu := (Q^(k*d+1)).sub_mem (fixed_order σ h0 ht hpow'.1 hf) hpow
  have h1 : c^k-1 ∈ Q := by
    by_contra hn
    apply ((unit hn).mul hpow' h0).2
    rw [zero_add]
    convert hu using 1
    ring
  have hv := Ideal.mul_mem_mul h1 hz.1
  rw [← pow_succ'] at hv
  have hw := (Q^(d+1)).add_mem (action_iter σ hz.1 hc k) hv
  convert hw using 1
  ring
end SunNewton
namespace SunNewton
open NumberField IsDedekindDomain MulAction

lemma remove_primes {G : Type} [Group G] [Finite G] (m : ℕ) (g : G) (r : ℕ)
    (hr : orderOf g ≤ r) : m.Coprime (orderOf (g^(m^r))) := by
  induction r generalizing g with
  | zero => have := orderOf_pos g; omega
  | succ r ih =>
    by_cases hc : (orderOf g).Coprime m
    · exact hc.symm.coprime_dvd_right (orderOf_pow_dvd _)
    rw [pow_succ' m, pow_mul]
    apply ih
    rw [orderOf_pow]
    have hh := Nat.gcd_pos_of_pos_left m (orderOf_pos g)
    have ht : 1 < (orderOf g).gcd m := lt_of_le_of_ne hh (Ne.symm hc)
    exact Nat.le_of_lt_succ ((Nat.div_lt_self (orderOf_pos g) ht).trans_le hr)
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [hQ : Q.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
  {d k l w a n : ℕ} {x : 𝓞 L} (σ : Q.inertia Gal(L/ℚ))

lemma moved (h0 : Q ≠ ⊥) (hd : Exact Q (σ.val • x-x) d)
    (hm : (orderOf σ : 𝓞 L) ∉ Q) (hs : σ.val • (σ.val • x-x)-(σ.val • x-x) ∈ Q^(d+1)) :
    False := by
  let z := σ.val • x-x
  have hh (j : ℕ) : (σ^j).val • x - x - j*z ∈ Q^(d+1) := by
    induction j with
    | zero => simp
    | succ j hj =>
      have ht := SunLift.preserves σ (d+1) hj
      rw [smul_sub,smul_sub,smul_mul',← mul_smul,← Subgroup.coe_mul,← pow_succ'] at ht
      have hn : σ.val • (j : 𝓞 L) = (j : 𝓞 L) := map_natCast
        (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) j
      rw [hn] at ht
      have ht' := (Q^(d+1)).add_mem ht (Ideal.mul_mem_left _ (j : 𝓞 L) hs)
      convert ht' using 1
      unfold z
      push_cast
      ring
  have h := hh (orderOf σ)
  rw [pow_orderOf_eq_one,Subgroup.coe_one,one_smul,sub_self,zero_sub] at h
  apply ((unit hm).mul hd h0).2
  rw [zero_add]
  simpa [z] using (Q^(d+1)).neg_mem h

lemma cannot_move (hd : Exact Q (σ.val • x-x) d)
    (hc : p.Coprime (orderOf σ)) (hk : k.Coprime (orderOf σ))
    (he : k*d = l*Q.ramificationIdx ℤ) : False := by
  have h0 := over_ne p Q
  have ht := (ram_exact (p := p) Q).pow h0 l
  rw [← he] at ht
  have hf : σ.val • (p : 𝓞 L)^l = (p : 𝓞 L)^l := by
    rw [smul_pow',show σ.val • (p : 𝓞 L) = (p : 𝓞 L) from map_natCast
      (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) p]
  have hu := denominator σ h0 hd ht hf
  have hm : (orderOf σ : 𝓞 L) ∉ Q :=
    mt (under_nat (p := p) Q).mp (hp.out.coprime_iff_not_dvd.mp hc)
  apply moved σ h0 hd hm
  obtain ⟨m,he'⟩ := exists_pow_eq_self_of_coprime hk
  have h : (σ^k).val • (σ.val • x-x) - 1*(σ.val • x-x) ∈ Q^(d+1) := by rwa [one_mul]
  have hh := action_iter (σ^k) hd.1 h m
  rwa [he',one_pow,one_mul] at hh

lemma ordinary_fixed (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (ha' : 1 ≤ a) (hx : x ∉ Q)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hw : Exact Q (1-x) w) (hw' : (p-2)*w < Q.ramificationIdx ℤ)
    (hc : (p*(p-1)).Coprime (orderOf σ)) : σ.val • x = x := by
  by_contra h
  have hd := exact_ord Q (sub_ne_zero.mpr h)
  have hd' := hd.pos.mpr (σ.prop x)
  have hy := congrArg (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) hr
  rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one] at hy
  obtain ⟨hp',hp1⟩ := Nat.coprime_mul_iff_left.mp hc
  rcases pair_order (y := σ.val • x) hp2 ha ha' rfl hx hr hy hw hd hw' hd' with hδ|⟨r,_,hr',hδ⟩
  · by_cases h0 : w = 0
    · exact cannot_move σ hd hp' hp1 (l := 1) (by rw [one_mul,hδ,h0,add_zero])
    obtain ⟨r,_,hwid⟩ := root_order hp2 ha rfl hr hw (by omega)
    have hr0 : r ≠ 0 := by rintro rfl; exact hw'.ne hwid
    rw [width,if_neg hr0] at hwid
    apply cannot_move σ hd hp' (((hp'.pow_left r).mul_left hp1).mul_left hp1)
      (l := p^r*(p-1)+1)
    rw [mul_assoc (p^r*(p-1)),hδ,mul_add,hwid,add_mul,one_mul]
  · rw [width,if_neg (by omega : r ≠ 0)] at hδ
    exact cannot_move σ hd hp' ((hp'.pow_left r).mul_left hp1) (l := 1) (by rw [one_mul];exact hδ)
end SunNewton
namespace SunNewton
open NumberField Finset MulAction
variable {p a j e n : ℕ} {A : Type} [Fintype A]

lemma level_count (hp : 2 < p) (he : 0 < e) (w : A → ℕ)
    (hv : ∀ i, 0 < w i → ∃ r < a, width p r*w i = e)
    (hc : ∀ r < a, (univ.filter fun i => e ≤ width p r*w i).card + 2 = p^(r+1))
    (hj : j < a) :
    (univ.filter fun i => width p j*w i = e).card = width p j := by
  classical
  let S (r : ℕ) := univ.filter fun i => e ≤ width p r*w i
  have hm (r t : ℕ) (i : A) (h : r < t) (hi : 0 < w i) : width p r*w i < width p t*w i :=
    Nat.mul_lt_mul_of_pos_right (width_strict hp h) hi
  have hS (r i) : i ∈ S r ↔ e ≤ width p r*w i := by simp [S]
  have hC (r : ℕ) (h : r < a) : (S r).card + 2 = p^(r+1) := hc r h
  cases j with
  | zero =>
    have h : (univ.filter fun i => width p 0*w i = e) = S 0 := by
      ext i
      rw [hS,mem_filter]
      refine ⟨fun h => h.2.ge,fun h => ⟨mem_univ _,?_⟩⟩
      have hi : 0 < w i := by by_contra! ht; simp [Nat.eq_zero_of_le_zero ht] at h;omega
      obtain ⟨r,_,hr⟩ := hv i hi
      have hle := Nat.mul_le_mul_right (w i) (width_mono hp (Nat.zero_le r))
      omega
    have hh := hC 0 hj
    rw [pow_one] at hh
    rw [h,show width p 0 = p-2 from rfl]
    omega
  | succ j =>
    have hs : S j ⊆ S (j+1) := fun i hi =>
      (hS _ _).mpr (((hS _ _).mp hi).trans (Nat.mul_le_mul_right _ (width_mono hp (Nat.le_succ j))))
    have h : (univ.filter fun i => width p (j+1)*w i = e) = S (j+1) \ S j := by
      ext i
      rw [mem_sdiff,hS,hS,mem_filter]
      constructor
      · rintro ⟨_,ht⟩
        have hi : 0 < w i := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at ht;omega
        have := hm j (j+1) i (by omega) hi
        exact ⟨ht.ge,by omega⟩
      · rintro ⟨ht,ht'⟩
        have hi : 0 < w i := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at ht;omega
        obtain ⟨r,_,hr⟩ := hv i hi
        refine ⟨mem_univ _,le_antisymm ?_ ht⟩
        have hjr : j < r := by
          by_contra! h
          exact ht' (hr ▸ Nat.mul_le_mul_right _ (width_mono hp h))
        exact (Nat.mul_le_mul_right _ (width_mono hp hjr)).trans hr.le
    rw [h,card_sdiff_of_subset hs,width,if_neg (by omega : j+1 ≠ 0),Nat.mul_sub,mul_one]
    have h1 := hC j (by omega)
    have h2 := hC (j+1) hj
    rw [pow_succ p (j+1)] at h2
    omega
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {P : Ideal (𝓞 L)} [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
    [MulAction Gal(L/ℚ) A]

lemma level_orbit (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : j < a) (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ i : A, (orbit (P.inertia Gal(L/ℚ)) i).ncard = width p j ∧
       ∀ k, k ∈ orbit (P.inertia Gal(L/ℚ)) i ↔ width p j * ord P (1-x k) = P.ramificationIdx ℤ := by
  classical
  let w (i : A) := ord P (1-x i)
  let e := P.ramificationIdx ℤ
  have hpos : 0 < e := (ram_exact (p := p) P).pos.mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hw (i : A) : Exact P (1-x i) (w i) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have hv (i : A) (h : 0 < w i) := root_order hp2 ha rfl (hr i) (hw i) h
  let S := univ.filter fun i => width p j*w i = e
  have hcard : S.card = width p j := by
    refine level_count hp2 hpos w hv ?_ hj
    intro r h
    let t := univ.filter fun i => e ≤ width p r*w i
    have hh := count_layers (P := P) hp2 ha hc x hx hu hr h tᶜ (by
      intro i; simp [t,w,e])
    rw [card_compl,← hc,Nat.sub_sub_self (card_le_univ t)] at hh
    exact hh
  have hw' : 0 < width p j := by
    unfold width
    split
    · omega
    · exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (hcard.symm ▸ hw' : 0 < S.card)
  have hei := (mem_filter.mp hi).2
  let I := P.inertia Gal(L/ℚ)
  let T := (orbit I i).toFinset
  have he' (σ : Gal(L/ℚ)) (k : A) : 1-x (σ • k) = σ • (1-x k) := by rw [he,smul_sub,smul_one]
  have hd : e ∣ (orbit I i).ncard * w i := orbit_order p P (fun i => 1-x i) he' i (hw i)
  have hwi : 0 < w i := Nat.pos_of_ne_zero (fun h => by simp [h] at hei;omega)
  have hs : T ⊆ S := by
    intro k hk
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hk
    have ht : w (σ • i) = w i := by
      apply (hw _).unique
      rw [show 1-x (σ • i) = σ.val • (1-x i) from he' _ _]
      exact exact_smul σ (hw i)
    exact mem_filter.mpr ⟨mem_univ _,by rw [ht];exact hei⟩
  have hl := Nat.le_of_dvd (Nat.mul_pos ((Set.ncard_pos (Set.toFinite _)).mpr (show
      (orbit I i).Nonempty from ⟨i,mem_orbit_self i⟩)) hwi) hd
  have hec : T.card = (orbit I i).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hle : S.card ≤ T.card := by
    rw [hec,hcard]
    exact Nat.le_of_mul_le_mul_right (hei.le.trans hl) hwi
  have ht := eq_of_subset_of_card_le hs hle
  refine ⟨i,hec.symm.trans ((congrArg Finset.card ht).trans hcard),fun k => ?_⟩
  change k ∈ orbit I i ↔ width p j*w k = e
  rw [← Set.mem_toFinset,show (orbit I i).toFinset = S from ht]
  simp [S]
end SunNewton
namespace SunNewton
open NumberField MulAction Polynomial OeisA217785
open scoped Classical
open SunBasic
variable {p a n : ℕ} {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]

omit [IsGalois ℚ L] in
lemma zero_fixed {Q : Ideal (𝓞 L)} [Q.IsMaximal] (σ : Q.inertia Gal(L/ℚ))
    (x : 𝓞 L) (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∈ Q) : σ.val • x = x := by
  have hy : σ.val • x ∈ Q := by simpa using Q.add_mem (σ.prop x) hx
  have hn : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
    have hh := Q.sub_mem (Ideal.mul_mem_left _ (((n+1 : ℕ) : 𝓞 L)+1) hx)
      (Ideal.pow_mem_of_mem _ hx (n+2) (by omega))
    rw [hr,sub_sub_cancel] at hh
    exact hh
  apply SunBlocks.unique_zero Q (Nat.succ_pos n) hn _ _ hy hx _ hr
  have h := congrArg (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) hr
  rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one] at h
  exact h

set_option maxHeartbeats 800000 in
lemma isolate (hp : p.Prime) (hp3 : 3 < p) [Fact p.Prime]
    (ha : ((n+2)*(n+2-1)).factorization p = a) (ha' : 1 ≤ a)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) :
    ∃ σ : Gal(L/ℚ), (toPermHom Gal(L/ℚ) A σ).IsCycle ∧
      orderOf (toPermHom Gal(L/ℚ) A σ) = p-2 := by
  let I := Q.inertia Gal(L/ℚ)
  have hp2 : 2 < p := by omega
  obtain ⟨b,hb,hb'⟩ := level_orbit hp2 ha hc x hx hu he hr (show 0 < a from ha') Q
  rw [show width p 0 = p-2 from rfl] at hb hb'
  let M := (p*(p-1))^(Nat.card I)
  have hM : M.Coprime (p-2) := by
    have h₁ : p.Coprime (p-2) := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have h₂ : (p-1).Coprime (p-2) := by
      rw [show p-1 = p-2+1 by omega]
      simp [Nat.Coprime]
    exact (h₁.mul_left h₂).pow_left _
  have hk (σ : I) (i : A) (hi : i ∉ orbit I b) : (σ^M) • i = i := by
    apply hx
    rw [show x ((σ^M) • i) = (σ^M).val • x i from he _ _]
    by_cases h0 : x i ∈ Q
    · exact zero_fixed _ _ (hr i) h0
    have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
    apply ordinary_fixed (σ^M) hp2 ha ha' h0 (hr i) hw _
      (remove_primes _ σ (Nat.card I) orderOf_le_card)
    apply lt_of_le_of_ne _ (mt (hb' i).mpr hi)
    by_cases hd : ord Q (1-x i) = 0
    · simp [hd]
    obtain ⟨r,_,hv⟩ := root_order hp2 ha rfl (hr i) hw (Nat.pos_of_ne_zero hd)
    exact (Nat.mul_le_mul_right _ (width_mono hp2 (Nat.zero_le r))).trans hv.le
  have hlt : Fintype.card (orbit I b) < p := by
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card] at hb
    exact hb.trans_lt (by omega)
  have ht := SunLift.small_orbit Q (over_ne p Q) hlt (fun j => x j.val)
    (hx.comp Subtype.val_injective) (fun τ j => he τ.val j.val)
  obtain ⟨σ,hσ,hcard⟩ := SunLift.isolate_long b (by omega) (hb.symm ▸ hM) ht hk
  exact ⟨σ.val,hσ,hσ.orderOf.trans (hcard.trans hb)⟩

theorem neighbor_cycle (hp : p.Prime) (hl : 3 < p) (hN : p ∣ n+1 ∨ p ∣ n+2) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ∃ g ∈ (toPermHom f.Gal A).range, g.IsCycle ∧ g.support.card = p-2 := by
  intro f A
  let L := f.SplittingField
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact p.Prime := ⟨hp⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have h1 : 1 ≤ ((n+2)*(n+2-1)).factorization p := by
    rw [show n+2-1 = n+1 by omega,← hp.dvd_iff_one_le_factorization (by positivity)]
    exact hp.dvd_mul.mpr hN.symm
  obtain ⟨σ,hσ,hk⟩ := isolate hp hl rfl h1 Q hc x hx hu he hr
  refine ⟨_,⟨σ,rfl⟩,hσ,?_⟩
  rw [← Equiv.Perm.IsCycle.orderOf (show (toPermHom f.Gal A σ).IsCycle from hσ)]
  exact hk
end SunNewton
namespace SunNewton
open Finset NumberField
variable {R : Type} [CommRing R] {p : ℕ}

lemma expansion_p (hp : p.Prime) (t : R) :
    ∃ c : R, (t+1)^p - 1 = t^p + p*t*(1+t*c) := by
  let b (k : ℕ) := p.choose (k+2) / p
  have hb (k : ℕ) (hk : k < p-2) : p * b k = p.choose (k+2) :=
    Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) (by omega))
  let c := ∑ k ∈ range (p-2), t^k * (b k : R)
  have ht : (p : R)*(t^2*c) = ∑ k ∈ range (p-2), t^(k+2) * (p.choose (k+2) : R) := by
    unfold c
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← hb k (mem_range.mp hk),Nat.cast_mul,pow_add];ring
  refine ⟨c,?_⟩
  have hp2 := hp.two_le
  rw [add_pow,sum_range_succ,show p = p-2+1+1 by omega]
  rw [sum_range_succ',sum_range_succ',show p-2+1+1=p by omega]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.choose_zero_right,Nat.cast_one,
    pow_zero,zero_add,pow_one,Nat.choose_one_right,← ht]
  ring
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})] {x : 𝓞 L} {d d' e : ℕ}

lemma raise_step (he : Q.ramificationIdx ℤ = e)
    (hx : Exact Q (x-1) d) (ht : 0 < d) (hy : Exact Q (x^p-1) d') :
    (p*d < d+e ∧ d' = p*d) ∨ (p*d = d+e ∧ d+e ≤ d') ∨ (d+e < p*d ∧ d' = d+e) := by
  obtain ⟨c,hc⟩ := expansion_p hp.out (x-1)
  rw [sub_add_cancel] at hc
  have hu : 1+(x-1)*c ∉ Q := by
    intro h
    have hh := Q.sub_mem h (Ideal.mul_mem_right c Q (hx.pos.mp ht))
    rw [add_sub_cancel_right] at hh
    exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hh)
  have h0 := over_ne p Q
  have h1 := hx.pow h0 p
  have h2 := ((ram_exact (p := p) Q).mul hx h0).mul (unit hu) h0
  rw [add_zero,he,add_comm e d] at h2
  rw [hc] at hy
  rcases lt_trichotomy (p*d) (d+e) with h|h|h
  · exact Or.inl ⟨h,hy.unique (h1.add_hi (h2.lower h))⟩
  · refine Or.inr (Or.inl ⟨h,?_⟩)
    by_contra! hl
    exact hy.2 (Ideal.add_mem _ (h1.lower (by omega)) (h2.lower hl))
  · rw [add_comm] at hy
    exact Or.inr (Or.inr ⟨h,hy.unique (h2.add_hi (h1.lower h))⟩)
end SunNewton
namespace SunNewton
open NumberField
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {x : 𝓞 L} {a d e k : ℕ}

lemma power_order (he : Q.ramificationIdx ℤ = e) (he' : 0 < e)
    (hx : Exact Q (x-1) d) (ht : 0 < d)
    (hy : Exact Q (x^(p^a)-1) ((a+k)*e)) :
    d = k*e ∨ (0 < k ∧ (p-1)*d = e) ∨ ∃ m, p ∣ m ∧ m*d = e := by
  induction a generalizing k x d with
  | zero =>
    rw [pow_zero,pow_one,zero_add] at hy
    exact Or.inl (hx.unique hy)
  | succ a ih =>
    rw [pow_succ' p,pow_mul,show a+1+k = a+(k+1) by omega] at hy
    have h0 : x^p - 1 ≠ 0 := fun h => hy.nz (by rw [sub_eq_zero.mp h,one_pow,sub_self])
    have hw := exact_ord Q h0
    let b := ord Q (x^p-1)
    have hs := raise_step he hx ht hw
    have hb : 0 < b := by
      change 0 < ord Q (x^p-1)
      have := Nat.mul_pos hp.out.pos ht
      rcases hs with h|h|h <;> omega
    have hlarge (h : (p-1)*d ≤ e) : d ≤ e :=
      (Nat.le_mul_of_pos_left d (by have := hp.out.two_le;omega : 0 < p-1)).trans h
    have ht' : (p-1)*d + d = p*d := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,
      Nat.sub_add_cancel hp.out.pos]
    have hm (h : (p-1)*b ≤ e) : b ≤ e :=
      (Nat.le_mul_of_pos_left b (by have := hp.out.two_le;omega : 0 < p-1)).trans h
    rcases ih hw hb hy with hj|hj|⟨m,hpm,hm'⟩
    · rw [Nat.succ_mul] at hj
      rcases hs with ⟨hs,hts⟩|⟨hs,hts⟩|⟨hs,hts⟩
      · have := hlarge (by omega)
        have hh : k = 0 := by
          by_contra hn
          have := Nat.le_mul_of_pos_left e (Nat.pos_of_ne_zero hn)
          omega
        rw [hh,zero_mul] at hj
        exact Or.inr (Or.inr ⟨p,dvd_refl _,by omega⟩)
      · refine Or.inr (Or.inl ⟨?_,by omega⟩)
        by_contra! hn
        rw [Nat.eq_zero_of_le_zero hn,zero_mul] at hj
        omega
      · exact Or.inl (by omega)
    · have hle := hm hj.2.le
      change ord Q (x^p-1) ≤ e at hle
      have h' : ord Q (x^p-1) = p*d := by rcases hs with h|h|h <;> omega
      exact Or.inr (Or.inr ⟨(p-1)*p,dvd_mul_left _ _,by rw [mul_assoc,← h'];exact hj.2⟩)
    · have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm';omega)
      have hle := (Nat.le_mul_of_pos_left b hmpos).trans hm'.le
      change ord Q (x^p-1) ≤ e at hle
      have h' : ord Q (x^p-1) = p*d := by rcases hs with h|h|h <;> omega
      exact Or.inr (Or.inr ⟨m*p,dvd_mul_left _ _,by rw [mul_assoc,← h'];exact hm'⟩)
end SunNewton
namespace SunNewton
open NumberField MulAction
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {p n M : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

omit [IsGalois ℚ L] in
lemma away_order {z : 𝓞 L} (hM : 0 < M) (hpM : p ∣ M)
    (hv : Exact Q (z^M-1) (M.factorization p * Q.ramificationIdx ℤ)) :
    ∃ m d l : ℕ, Exact Q (z^m-1) d ∧ 0 < d ∧ p ∣ l ∧ l*d = Q.ramificationIdx ℤ := by
  let a := M.factorization p
  let m := M / p^a
  have hme : m*p^a = M := Nat.div_mul_cancel (Nat.ordProj_dvd M p)
  have ha : 0 < a := (hp.out.dvd_iff_one_le_factorization hM.ne').mp hpM
  have he := (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hy : Exact Q ((z^m)^(p^a)-1) ((a+0)*Q.ramificationIdx ℤ) := by rw [← pow_mul,hme];exact hv
  have hz : z^m-1 ≠ 0 := fun h => hy.nz (by rw [sub_eq_zero.mp h,one_pow,sub_self])
  have ht := exact_ord Q hz
  have hd : 0 < ord Q (z^m-1) := by
    apply ht.pos.mpr
    let : Fact p.Prime := hp
    let r := Ideal.Quotient.mk Q
    let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
    have hpf : (p : 𝓞 L ⧸ Q) = 0 := by
      rw [← map_natCast r]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl p))
    let : CharP (𝓞 L ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpf
    apply hQ.isPrime.mem_of_pow_mem (p^a)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow,map_sub,map_one,sub_pow_char_pow,one_pow,← map_pow,← map_one r,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hy.pos.mp (by rw [add_zero];exact Nat.mul_pos ha he))
  rcases power_order rfl he ht hd hy with h|h|⟨l,hp',hl⟩
  · rw [zero_mul] at h
    omega
  · omega
  exact ⟨m,_,l,ht,hd,hp',hl⟩

lemma away (hN : p ∣ n+1 ∨ p ∣ n+2)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hx : x i ∉ Q) (hu : 1-x i ∉ Q) :
    p ∣ (orbit (Q.inertia Gal(L/ℚ)) i).ncard := by
  have hx1 : x i-1 ∉ Q := fun h => hu (by simpa using Q.neg_mem h)
  have hex : ∃ m d l : ℕ, Exact Q (x i^m-1) d ∧ 0 < d ∧ p ∣ l ∧ l*d = Q.ramificationIdx ℤ := by
    rcases hN with hN|hN
    · apply away_order (by omega : 0 < n+1) hN
      have ht := (nat_exact (p := p) Q (show n+1 ≠ 0 by omega)).mul (unit hx1) (over_ne p Q)
      have heq : ((n+1 : ℕ) : 𝓞 L)*(x i-1) = x i*(x i^(n+1)-1) := by
        rw [mul_sub (x i),← pow_succ',hr];ring
      rw [heq,add_zero] at ht
      exact (ht.div (unit hx) (over_ne p Q)).2
    · apply away_order (by omega : 0 < n+2) hN
      rw [show x i^(n+2)-1 = ((n+2 : ℕ) : 𝓞 L)*(x i-1) by rw [hr];push_cast;ring]
      exact (nat_exact (p := p) Q (show n+2 ≠ 0 by omega)).mul (unit hx1) (over_ne p Q)
  obtain ⟨m,d,l,hd,hpos,hp',hl⟩ := hex
  have hh := orbit_order p Q (fun j => x j^m - 1) (by
    intro σ j;rw [he,smul_sub,smul_pow',smul_one]) i hd
  rw [← hl] at hh
  exact hp'.trans (Nat.dvd_of_mul_dvd_mul_right hpos hh)
end SunNewton
namespace SunDeep
open SunPartitions MulAction Equiv
open scoped Pointwise Classical
variable {G A : Type} [Group G] [Fintype A] [MulAction G A]

lemma fixed_pow {A : Type} [MulAction G A] {g : G} {x : A} (h : g • x = x) (k : ℕ) :
    g^k • x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,mul_smul,h,ih]

lemma mixed (a : A) {M : ℕ}
    (hc : M.Coprime (orbit G a).ncard)
    (ht : ∃ σ : G, ∀ i j : orbit G a, ∃ k : ℕ, (σ ^ k) • i = j)
    (hk : ∀ (σ : G) (i : A), i ∉ orbit G a → (σ^M) • i = i)
    (C : Set A) (hC : IsBlock G C) (ha : a ∈ C) (h : ¬ C ⊆ orbit G a) :
    (orbit G C).ncard = 1 := by
  let S := orbit G a
  obtain ⟨σ,hσ⟩ := ht
  let ρ := toPermHom G S σ
  have hr : ρ.IsCycleOn (Finset.univ : Finset S) := by
    rw [Finset.coe_univ]
    refine ⟨ρ.bijOn (fun _ => by simp),fun i _ j _ => ?_⟩
    obtain ⟨k,hk⟩ := hσ i j
    refine ⟨k,?_⟩
    rw [zpow_natCast]
    unfold ρ
    rw [← map_pow]
    exact hk
  have hd : orderOf ρ ∣ (orbit G a).ncard := by
    rw [orderOf_dvd_iff_pow_eq_one]
    ext i : 1
    apply (hr.pow_apply_eq (Finset.mem_univ i)).mpr
    rw [Finset.card_univ,Set.ncard_eq_toFinset_card',Set.toFinset_card]
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime (hc.coprime_dvd_right hd)
  let τ := (σ^M)^m

  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp h
  have hfix : τ • i = i := by
    unfold τ
    exact fixed_pow (hk σ i hi') _
  have hτ : τ • C = C := hC.smul_eq_of_mem hi (by rw [hfix];exact hi)
  have ht' : toPermHom G S τ = ρ := by unfold τ; rw [map_pow,map_pow]; exact hm
  rw [Set.ncard_eq_one]
  refine ⟨C,Set.eq_singleton_iff_unique_mem.mpr ⟨mem_orbit_self _,?_⟩⟩
  rintro _ ⟨g,rfl⟩
  obtain ⟨k,hk'⟩ := hσ ⟨a,mem_orbit_self _⟩ ⟨g • a,mem_orbit _ _⟩
  have hv : (τ^k) • a = g • a := by
    have he : toPermHom G S (τ^k) ⟨a,mem_orbit_self _⟩ = ⟨g • a,mem_orbit _ _⟩ := by
      rw [map_pow,ht']
      unfold ρ
      rw [← map_pow]
      exact hk'
    exact congrArg Subtype.val he
  apply hC.smul_eq_of_mem ha
  rw [← hv]
  have hpow : (τ^k) • C = C := fixed_pow hτ k
  exact hpow ▸ (show (τ^k) • a ∈ (τ^k) • C from ⟨a,ha,rfl⟩)

lemma count {p : ℕ} (s : Set A)
    (hinv : ∀ (σ : G) (i : A), σ • i ∈ s ↔ i ∈ s)
    (hc : ∀ i ∈ s, p ∣ (orbit G i).ncard) : p ∣ s.ncard := by
  classical
  induction s using WellFounded.induction (measure (fun t : Set A => t.ncard)).wf with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    have hsub : orbit G a ⊆ s := by
      rintro _ ⟨σ,rfl⟩
      exact (hinv σ a).mpr ha
    have hlt : s \ orbit G a ⊂ s :=
      ⟨Set.sdiff_subset,fun h => (h ha).2 (mem_orbit_self _)⟩
    rw [← Set.ncard_sdiff_add_ncard_of_subset hsub]
    apply dvd_add _ (hc a ha)
    apply ih _ (Set.ncard_lt_ncard hlt) _ (fun i hi => hc i hi.1)
    intro σ i
    have h : σ • i ∈ orbit G a ↔ i ∈ orbit G a := by
      rw [← orbit_eq_iff, orbit_smul,orbit_eq_iff]
    rw [Set.mem_sdiff,Set.mem_sdiff,hinv,h]

lemma main_orbit {p : ℕ} {a : A} (hp : 2 < p) (ha : (orbit G a).ncard = p-2)
    {B : Set A} (h : a ∈ B) (hs : (orbit G B).ncard = 1)
    (hc : ∀ i ∈ B, i ∉ orbit G a → p ∣ (orbit G i).ncard) :
    p ∣ B.ncard+2 := by
  have hsub : orbit G a ⊆ B := by
    rintro _ ⟨σ,rfl⟩
    exact (stable hs σ _).mpr h
  have hd : p ∣ (B \ orbit G a).ncard := by
    apply count (G := G) _ _ (fun i hi => hc i hi.1 hi.2)
    intro σ i
    rw [Set.mem_sdiff,Set.mem_sdiff,stable hs,← orbit_eq_iff,orbit_smul,orbit_eq_iff]
  rw [← Set.ncard_sdiff_add_ncard_of_subset hsub,ha,add_assoc,Nat.sub_add_cancel hp.le]
  exact dvd_add hd (dvd_refl _)

lemma no_simple [IsPretransitive G A] (I : Subgroup G) {p : ℕ} (_hp : p.Prime) (hp2 : 2 < p)
    {a : A} (ha : (orbit I a).ncard = p-2) (hc : ∀ i ∉ orbit I a, p ∣ (orbit I i).ncard)
    (hmix : ∀ C : Set A, IsBlock I C → a ∈ C → ¬ C ⊆ orbit I a → (orbit I C).ncard = 1)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) :
    B.ncard ∣ p-2 ∨ p ∣ B.ncard+2 := by
  obtain ⟨C,hC,h,h'⟩ := translate_to hB hb a
  rw [← h']
  have hsub : IsBlock I C := hC.subgroup
  by_cases hs : C ⊆ orbit I a
  · left
    let j : MulActionHom (@id I) (orbit I a) A := ⟨Subtype.val,fun _ _ => rfl⟩
    have hb' := hsub.preimage j
    have hcard := hb'.ncard_dvd_card (show (j ⁻¹' C).Nonempty from
      ⟨⟨a,mem_orbit_self _⟩,h⟩)
    have hinj : Function.Injective j := Subtype.val_injective
    have hres : C ⊆ Set.range j := fun x hx => ⟨⟨x,hs hx⟩,rfl⟩
    rwa [Set.ncard_preimage_of_injective_subset_range hinj hres,
      Nat.card_coe_set_eq, ha] at hcard
  · right
    have hst := hmix C hsub h hs
    exact main_orbit hp2 ha h hst (fun i _ => hc i)

set_option maxHeartbeats 500000 in
lemma with_simple [ht : IsPretransitive G A] (I : Subgroup G) {p : ℕ} (_hp : p.Prime)
    (hp3 : 3 < p) {a z : A} (ha : (orbit I a).ncard = p-2)
    (hz : (orbit I z).ncard = 1) (hc : ∀ i ∉ orbit I a, i ≠ z → p ∣ (orbit I i).ncard)
    (hmix : ∀ C : Set A, IsBlock I C → a ∈ C → ¬ C ⊆ orbit I a → (orbit I C).ncard = 1)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) :
    p ∣ Nat.card A - B.ncard := by
  have hp2 : 2 < p := by omega
  obtain ⟨T,hT,hzT,hcard⟩ := translate_to hB hb z
  rw [← hcard, ← Set.ncard_compl]
  have hst : (orbit I T).ncard = 1 := Nat.eq_one_of_dvd_one
    ((orbit_dvd hT.subgroup hzT).trans (dvd_of_eq hz))
  have haT : a ∈ T := by
    by_contra haT
    have hdis (i : A) (hi : i ∈ T) : i ∉ orbit I a := by
      rintro ⟨σ,rfl⟩
      exact haT ((stable hst σ a).mp hi)
    have hd : p ∣ (T \ {z}).ncard := by
      apply count (G := I) _ _ (fun i hi => hc i (hdis i hi.1) hi.2)
      intro σ i
      have hz' : σ • z = z := by
        obtain ⟨b,hb⟩ := Set.ncard_eq_one.mp hz
        have he (k : A) (h : k ∈ orbit I z) : k = b := Set.mem_singleton_iff.mp (hb ▸ h)
        exact (he _ (mem_orbit z σ)).trans (he _ (mem_orbit_self z)).symm
      have hf : σ • i = z ↔ i = z := by
        conv_lhs => rhs; rw [← hz']
        exact (MulAction.injective σ).eq_iff
      simp only [Set.mem_sdiff,stable hst, Set.mem_singleton_iff,hf]
    have ht' := Set.ncard_sdiff_singleton_add_one hzT
    have hlarge : p-2 < T.ncard := by
      have := Nat.le_of_dvd (by omega : 0 < (T \ {z}).ncard) hd
      omega
    obtain ⟨g,hg⟩ := ht.exists_smul_eq z a
    let C := g • T
    have hC : IsBlock I C := (hT.translate g).subgroup
    have haC : a ∈ C := ⟨z,hzT,hg⟩
    have hzC : z ∉ C := by
      intro h
      have he : C = T := hT.smul_eq_of_nonempty ⟨z,h,hzT⟩
      exact haT (he ▸ haC)
    have hct : C.ncard = T.ncard := Set.ncard_smul_set _ _
    have hsc := hmix C hC haC (fun h =>
      hlarge.not_ge (hct ▸ (Set.ncard_le_ncard h).trans ha.le))
    have hd' := main_orbit hp2 ha haC hsc (fun i hi hi' =>
      hc i hi' (fun he => hzC (he ▸ hi)))
    have h3 : p ∣ 3 := by
      rw [show 3 = C.ncard+2 - (T \ {z}).ncard by omega]
      exact Nat.dvd_sub hd' hd
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp3 h3
  apply count (G := I)
  · intro σ i
    rw [Set.mem_compl_iff,Set.mem_compl_iff,stable hst]
  · intro i hi
    apply hc i
    · rintro ⟨σ,rfl⟩
      exact hi ((stable hst σ a).mpr haT)
    · exact fun h => hi (h.symm ▸ hzT)
end SunDeep
namespace SunNewton
open NumberField MulAction Polynomial OeisA217785
open scoped Classical Pointwise
variable {p a n : ℕ} {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]

set_option maxHeartbeats 800000 in
lemma inertia_structure (hp : p.Prime) (hp3 : 3 < p) [Fact p.Prime]
    (hN : p ∣ n+1 ∨ p ∣ n+2)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) :
    let I := Q.inertia Gal(L/ℚ)
    ∃ b, (orbit I b).ncard = p-2 ∧ x b ∉ Q ∧
      (∀ i ∉ orbit I b, x i ∉ Q → p ∣ (orbit I i).ncard) ∧
      (∀ C : Set A, IsBlock I C → b ∈ C → ¬ C ⊆ orbit I b → (orbit I C).ncard = 1) := by
  intro I
  let a := ((n+2)*(n+2-1)).factorization p
  have ha : ((n+2)*(n+2-1)).factorization p = a := rfl
  have ha' : 1 ≤ a := by
    unfold a
    rw [show n+2-1 = n+1 by omega,← hp.dvd_iff_one_le_factorization (by positivity)]
    exact hp.dvd_mul.mpr hN.symm
  have hp2 : 2 < p := by omega
  obtain ⟨b,hb,hb'⟩ := level_orbit hp2 ha hc x hx hu he hr (show 0 < a from ha') Q
  rw [show width p 0 = p-2 from rfl] at hb hb'
  let M := (p*(p-1))^(Nat.card I)
  have hM : M.Coprime (p-2) := by
    have h₁ : p.Coprime (p-2) := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have h₂ : (p-1).Coprime (p-2) := by
      rw [show p-1 = p-2+1 by omega]
      simp [Nat.Coprime]
    exact (h₁.mul_left h₂).pow_left _
  have hk (σ : I) (i : A) (hi : i ∉ orbit I b) : (σ^M) • i = i := by
    apply hx
    rw [show x ((σ^M) • i) = (σ^M).val • x i from he _ _]
    by_cases h0 : x i ∈ Q
    · exact zero_fixed _ _ (hr i) h0
    have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
    apply ordinary_fixed (σ^M) hp2 ha ha' h0 (hr i) hw _
      (remove_primes _ σ (Nat.card I) orderOf_le_card)
    apply lt_of_le_of_ne _ (mt (hb' i).mpr hi)
    by_cases hd : ord Q (1-x i) = 0
    · simp [hd]
    obtain ⟨r,_,hv⟩ := root_order hp2 ha rfl (hr i) hw (Nat.pos_of_ne_zero hd)
    exact (Nat.mul_le_mul_right _ (width_mono hp2 (Nat.zero_le r))).trans hv.le
  have hlt : Fintype.card (orbit I b) < p := by
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card] at hb
    exact hb.trans_lt (by omega)
  have ht := SunLift.small_orbit Q (over_ne p Q) hlt (fun j => x j.val)
    (hx.comp Subtype.val_injective) (fun τ j => he τ.val j.val)

  refine ⟨b,hb,?_,?_,SunDeep.mixed b (hb.symm ▸ hM) ht hk⟩
  · intro hz
    have h1 : (orbit I b).ncard = 1 := by
      rw [Set.ncard_eq_one]
      refine ⟨b,Set.eq_singleton_iff_unique_mem.mpr ⟨mem_orbit_self _,?_⟩⟩
      rintro _ ⟨σ,rfl⟩
      apply hx
      rw [show x (σ • b) = σ.val • x b from he _ _]
      exact zero_fixed σ _ (hr b) hz
    have hh : p-2 = 1 := hb.symm.trans h1
    omega
  · intro i hi hz
    by_cases h : 1-x i ∈ Q
    · have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
      obtain ⟨r,hr',hv⟩ := root_order hp2 ha rfl (hr i) hw (hw.pos.mpr h)
      have h0 : r ≠ 0 := by rintro rfl; exact hi ((hb' i).mpr hv)
      obtain ⟨j,hj,hj'⟩ := level_orbit hp2 ha hc x hx hu he hr hr' Q
      have hij : orbit I i = orbit I j := orbit_eq_iff.mpr ((hj' i).mpr hv)
      rw [hij,hj,width,if_neg h0]
      exact dvd_mul_of_dvd_left (dvd_pow_self p h0) _
    · exact away hN x he hr i hz h
end SunNewton
namespace SunFrobBlocks
open MulAction Equiv
open scoped Pointwise
variable {G A : Type} [Group G] [MulAction G A] [Finite A]

lemma union_dvd [IsPretransitive G A] {B : Set A} (hb : IsBlock G B)
    (hn : B.Nonempty) (S : Set A) (hs : ∀ g : G, ∀ x ∈ g • B, x ∈ S → g • B ⊆ S) :
    B.ncard ∣ S.ncard := by
  classical
  induction S using WellFounded.induction (measure (fun t : Set A => t.ncard)).wf with
  | h S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · simp
    obtain ⟨b,hb'⟩ := hn
    obtain ⟨g,hg⟩ := exists_smul_eq G b a
    have ha' : a ∈ g • B := ⟨b,hb',hg⟩
    have hsub := hs g a ha' ha
    have hlt : S \ (g • B) ⊂ S := ⟨Set.sdiff_subset,fun h => (h ha).2 ha'⟩
    rw [← Set.ncard_sdiff_add_ncard_of_subset hsub, Set.ncard_smul_set]
    apply dvd_add _ (dvd_refl _)
    apply ih _ (Set.ncard_lt_ncard hlt)
    rintro f x hx ⟨hxS,hxg⟩ y hy
    refine ⟨hs f x hx hxS hy, fun hyg => hxg ?_⟩
    have heq : (f*g⁻¹) • g • B = g • B :=
      (hb.translate g).smul_eq_of_nonempty ⟨y,by rw [← mul_smul,inv_mul_cancel_right];exact hy,hyg⟩
    rw [← mul_smul,inv_mul_cancel_right] at heq
    rwa [← heq]

lemma fixed_block {g : G} {B : Set A} (hg : g • B = B) {x : A} (hx : x ∈ B) :
    g^B.ncard.factorial • x = x := by
  have h : ∀ a, toPerm g a ∈ B ↔ a ∈ B := by
    intro a
    have ht : g • a ∈ g • B ↔ a ∈ B := Set.smul_mem_smul_set_iff
    rw [hg] at ht
    exact ht
  have hc : (toPerm g).subtypePerm h ^ B.ncard.factorial = 1 := by
    have he := pow_card_eq_one' (x := (toPerm g).subtypePerm h)
    rwa [Nat.card_perm,Nat.card_coe_set_eq] at he
  rw [Perm.subtypePerm_pow] at hc
  have hh := congrArg (fun u : Perm B => (u ⟨x,hx⟩).val) hc
  change ((toPermHom G A g)^B.ncard.factorial) x = x at hh
  rw [← map_pow] at hh
  exact hh

lemma pow_of_dvd {F : Type} [Monoid F] {x : F} {d m : ℕ} (hd : d ∣ m) (hx : x^d = 1) :
    x^m = 1 := by
  obtain ⟨k,rfl⟩ := hd
  rw [pow_mul,hx,one_pow]

lemma fixed_dvd [IsPretransitive G A] {F : Type} [Field F]
    {B : Set A} (hb : IsBlock G B) (hn : B.Nonempty)
    {m p d : ℕ} (hm : m ≠ 0) (hp : 0 < p) (hd : d ∣ p-1)
    (hper : m.gcd (p^B.ncard.factorial-1) ∣ d)
    (r : A → F) (hr : ∀ i, r i^m = 1)
    (hf : ∀ i, r i ^ p = r i → ∃ g : G, g • i = i ∧ ∀ j, r (g • j) = r j^p) :
    B.ncard ∣ {i | r i ^ d = 1}.ncard := by
  apply union_dvd hb hn
  intro g i hi hdi j hj
  change r i ^ d = 1 at hdi
  have hi' : r i ^ p = r i := by
    have he := pow_of_dvd hd hdi
    calc
      _ = r i^(p-1)*r i := by rw [← pow_succ,Nat.sub_add_cancel hp]
      _ = _ := by rw [he,one_mul]
  obtain ⟨σ,hσ,hf'⟩ := hf i hi'
  have hs : σ • g • B = g • B := (hb.translate g).smul_eq_of_mem hi (by rwa [hσ])
  have he (k : ℕ) : r (σ^k • j) = r j^(p^k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' σ, mul_smul,hf',ih,pow_succ p,pow_mul]
  have hh := he B.ncard.factorial
  have hh' := fixed_block hs hj
  rw [Set.ncard_smul_set] at hh'
  rw [hh'] at hh
  have hr' : r j ≠ 0 := by
    intro hz
    have := hr j
    rw [hz,zero_pow hm] at this
    exact zero_ne_one this
  have hv : r j^(p^B.ncard.factorial-1) = 1 := by
    apply mul_right_cancel₀ hr'
    rw [← pow_succ,Nat.sub_add_cancel (pow_pos hp _),← hh,one_mul]
  exact pow_of_dvd ((Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one (hr j)) (orderOf_dvd_of_pow_eq_one hv)).trans hper)
    (pow_orderOf_eq_one (r j))
end SunFrobBlocks
namespace SunFrobBlocks
open Polynomial Finset NumberField MulAction
variable {A F : Type} [Fintype A] [Field F] {d p m : ℕ}

lemma roots_card [hp : Fact p.Prime] [CharP F p] (hd : d ∣ p-1) :
    (nthRootsFinset d (1 : F)).card = d := by
  have hf : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp.out]
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [hf] at hg
  have h : IsPrimitiveRoot (g : ZMod p) (p-1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hg)
  let f := ZMod.castHom (dvd_refl p) F
  have h' := h.map_of_injective f.injective
  obtain ⟨k,hk⟩ := hd
  rw [mul_comm] at hk
  have hprim := h'.pow (by have := hp.out.two_le;omega) hk
  exact hprim.card_nthRootsFinset
open scoped Classical in

lemma count_fixed [hp : Fact p.Prime] [CharP F p] (hp2 : 2 < p) (hmp : (m : F) ≠ 0)
    (hd : d ∣ p-1) (hm : d ∣ m)
    (r : A → F) {c : ℕ} (hf : (∏ i, (X - C (r i))) * (X - 1)^2 =
      X^c * ((X : F[X])^m - 1)^p) :
    {i | r i ^ d = 1}.ncard = p*d-2 := by
  let s := univ.filter fun i => r i ^ d = 1
  let t := nthRootsFinset d (1 : F)
  have hd' : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hmt : Set.MapsTo r s t := fun i hi =>
    (mem_nthRootsFinset hd' _).mpr (mem_filter.mp hi).2
  have he : {i | r i ^ d = 1} = (s : Set A) := by ext; simp [s]
  rw [he,Set.ncard_coe_finset,card_eq_sum_card_fiberwise hmt]
  have hc (b : F) (hb : b ∈ t) :
      (s.filter fun i => r i = b).card = if b = 1 then p-2 else p := by
    have hb' := (mem_nthRootsFinset hd' _).mp hb
    have hz : b ≠ 0 := fun h => zero_ne_one (α := F) (by rwa [h,zero_pow hd'.ne'] at hb')
    have h : s.filter (fun i => r i = b) = univ.filter (fun i => r i = b) := by
      ext i
      simp only [s,mem_filter,mem_univ,true_and]
      exact and_iff_right_of_imp (fun h => h.symm ▸ hb')
    rw [h]
    exact SunResidue.cluster_card hp2 hmp r hf b hz (pow_of_dvd hm hb')
  have h1 : (1 : F) ∈ t := (mem_nthRootsFinset hd' _).mpr (one_pow _)
  rw [← add_sum_erase _ _ h1,hc _ h1,if_pos rfl]
  have hsum : (∑ b ∈ t.erase 1, (s.filter fun i => r i = b).card) = (d-1)*p := by
    rw [sum_congr rfl (g := fun _ => p) (fun i hi =>
      (hc i (mem_erase.mp hi).2).trans (if_neg (mem_erase.mp hi).1)),
      sum_const,card_erase_of_mem h1,smul_eq_mul,show t.card = d from roots_card hd]
  rw [hsum,Nat.sub_mul,one_mul,mul_comm d p]
  have := Nat.le_mul_of_pos_right p hd'
  omega
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

lemma lift_frob [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ σ : Gal(L/ℚ), ∀ x : 𝓞 L, Ideal.Quotient.mk Q (σ • x) = (Ideal.Quotient.mk Q x)^p := by
  have h : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [← show Ideal.span {(p : ℤ)} = Q.under ℤ from Q.over_def _]
    rw [Nat.card_congr (Int.quotientSpanEquivZMod (p : ℤ)).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card,Int.natAbs_natCast]
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L/ℚ) Q
  refine ⟨σ,fun x => ?_⟩
  rw [← map_pow,Ideal.Quotient.eq]
  have hh : σ • x - x ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q := hσ x
  rwa [h] at hh
end SunFrobBlocks
namespace SunFrobBlocks
open SunResidue SunNewton Polynomial NumberField MulAction Finset
open scoped Classical
variable {A F : Type} [Fintype A] [Field F] {p n m d : ℕ}
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] [IsPretransitive Gal(L/ℚ) A]

set_option maxHeartbeats 1100000 in
lemma frob_test (hp : p.Prime) (hp2 : 2 < p) (hpm : ¬p ∣ m) (hN : n+2 = p*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L))
    {B : Set A} (hb : IsBlock Gal(L/ℚ) B) (hn : B.Nonempty)
    (hd : d ∣ p-1) (hm : d ∣ m) (hper : m.gcd (p^B.ncard.factorial-1) ∣ d) :
    B.ncard ∣ p*d-2 := by
  have hm' : m ≠ 0 := fun h => hpm (by rw [h];exact dvd_zero _)
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let r (i : A) := f (x i)
  let I := Q.inertia Gal(L/ℚ)
  have hpf : (p : K) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hmf : (m : K) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp (mt (under_nat (p := p) Q).mp hpm)
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hpf
  have hx1 (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  obtain ⟨c,hc'⟩ := mod_factor f hpf (Or.inr hN) hc x hx hx1 hr
  have hr' (i : A) : r i^m = 1 := by
    have heq : r i^(n+2) = 1 := by
      have h := congrArg f (hr i)
      have h0 : (((n+1 : ℕ) : K)+1) = 0 := by
        rw [← Nat.cast_succ,show (n+1).succ = n+2 from rfl,hN,Nat.cast_mul,hpf,zero_mul]
      rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,h0,zero_mul] at h
      change f (x i) ^ (n+2) = _
      linear_combination h - h0
    have hz : (r i^m-1)^p = 0 := by
      rw [sub_pow_char,one_pow,← pow_mul,mul_comm m p,← hN,heq,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  have hne (i : A) : r i ≠ 0 := fun h => zero_ne_one (α := K) (by
    have := hr' i; rwa [h,zero_pow hm'] at this)
  have hinv (σ : I) (i : A) : r (σ • i) = r i := by
    unfold r
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact Ideal.Quotient.eq.mpr (σ.prop _)
  obtain ⟨a,ha,_,hother⟩ := clusters hp2 Q hpm (Or.inr hN) hc x hx he hr ho
  have hfiber (i : A) : {j | r j = r i} = orbit I i := by
    symm
    have hs : orbit I i ⊆ {j | r j = r i} := by
      rintro _ ⟨σ,rfl⟩;exact hinv σ i
    apply Set.eq_of_subset_of_ncard_le hs
    have heq : {j | r j = r i} = (↑(univ.filter fun j => r j = r i) : Set A) := by ext; simp
    rw [heq,Set.ncard_coe_finset,cluster_card hp2 hmf r hc' _ (hne i) (hr' i)]
    by_cases hi : i ∈ orbit I a
    · rw [orbit_eq_iff.mpr hi,ha]
      split
      · exact le_rfl
      · rename_i h
        have hh := cluster_card hp2 hmf r hc' 1 one_ne_zero (one_pow _)
        rw [if_pos rfl] at hh
        obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (univ.filter fun j => r j = 1).card by omega)
        have hb' := (mem_filter.mp hb).2
        have hba : b ∉ orbit I a := by
          intro hba
          have hbi : b ∈ orbit I i := by rw [orbit_eq_iff.mpr hi];exact hba
          exact h ((show r b = r i from hs hbi).symm.trans hb')
        have hb'' := (hother b hba).resolve_left (fun h => hne b (Ideal.Quotient.eq_zero_iff_mem.mpr h.1))
        have hsub : (orbit I b).toFinset ⊆ univ.filter fun j => r j = 1 := by
          intro j hj
          obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hj
          exact mem_filter.mpr ⟨mem_univ _,(hinv σ b).trans hb'⟩
        have hle := card_le_card hsub
        rw [← Set.ncard_eq_toFinset_card',hb'',hh] at hle
        omega
    · rw [(hother i hi).resolve_left (fun h => hne i (Ideal.Quotient.eq_zero_iff_mem.mpr h.1))]
      split <;> omega
  rw [← count_fixed hp2 hmf hd hm r hc']
  apply fixed_dvd hb hn hm' hp.pos hd hper r hr'
  intro i hi
  obtain ⟨σ,hσ⟩ := lift_frob (p := p) Q
  have ht (j : A) : r (σ • j) = r j ^ p := by unfold r;rw [he];exact hσ _
  have hs : i ∈ orbit I (σ • i) := by
    rw [← hfiber]
    exact ((ht i).trans hi).symm
  obtain ⟨τ,hτ⟩ := hs
  exact ⟨τ.val * σ, by rw [mul_smul];exact hτ,fun j => by
    rw [mul_smul];exact (hinv τ _).trans (ht j)⟩
end SunFrobBlocks
namespace SunDeep
open SunPartitions SunNewton
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise
open SunBasic

set_option maxHeartbeats 850000 in
lemma strong_restrictions {n : ℕ} :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → ¬ IsPreprimitive (toPermHom f.Gal A).range A →
    ∃ b k : ℕ, 1 < b ∧ 1 < k ∧ b*k = n ∧
      (∀ p : ℕ, p.Prime → 3 < p →
        (p ∣ n+1 → p ∣ b+1 ∧ p ∣ k-1) ∧ (p ∣ n+2 → b ∣ p-2 ∨ p ∣ b+2)) ∧
      (∀ p m d : ℕ, p.Prime → 2 < p → ¬p ∣ m → n+2 = p*m →
        d ∣ p-1 → d ∣ m → m.gcd (p^b.factorial-1) ∣ d → b ∣ p*d-2) := by
  intro f A hi h
  let G := (toPermHom f.Gal A).range
  have ht : IsPretransitive G A := SunBlocks.gal_transitive f hi
  have hn : ∃ B : Set A, IsBlock G B ∧ ¬ IsTrivialBlock B := by
    by_contra! he
    exact h { toIsPretransitive := ht, isTrivialBlock_of_isBlock := fun {B} => he B }
  obtain ⟨B,hB,hnt⟩ := hn
  let L := f.SplittingField
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hi.separable
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  have hnat : Nat.card A = n := Nat.card_eq_fintype_card.trans hc
  have hfull : IsPretransitive Gal(L/ℚ) A := by
    constructor
    intro a b
    obtain ⟨g,hg⟩ := ht.exists_smul_eq a b
    obtain ⟨σ,hσ⟩ := g.prop
    exact ⟨σ,show (toPermHom f.Gal A σ) a = b by rw [hσ]; exact hg⟩
  have hblock : IsBlock Gal(L/ℚ) B := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    intro σ
    exact hB.smul_eq_or_disjoint ⟨_,σ,rfl⟩
  have hb : 1 < B.ncard := by
    by_contra! h'
    exact hnt (Or.inl (Set.ncard_le_one_iff_subsingleton.mp h'))
  obtain ⟨k,hk⟩ := hB.ncard_dvd_card ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
  have hk' : 1 < k := by
    by_contra! he
    exact hnt (Or.inr (hB.eq_univ_of_card_lt (by
      rw [hk]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))))
  have hbk := hk.symm.trans hnat
  refine ⟨B.ncard,k,hb,hk',hbk,?_,?_⟩
  rotate_left
  ·
    intro p m d hp hp2 hm hN hd hm' hper
    obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
    exact SunFrobBlocks.frob_test hp hp2 hm hN hc x hx he hr ho hblock
      ((Set.ncard_pos (Set.toFinite _)).mp (by omega)) hd hm' hper
  intro p hp hp3
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q P (p : ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨x,hx,he,hr,hz,ho⟩ := SunBlocks.reciprocal_data n
  let I := Q.inertia Gal(L/ℚ)
  have hne (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have hp2 : 2 < p := by omega
  constructor
  · intro hN
    obtain ⟨a,ha,ha',ho',hmix⟩ := inertia_structure hp hp3 (Or.inl hN) Q hc x hx hne he hr
    have hNQ : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
      exact (under_nat (p := p) Q).mpr hN
    obtain ⟨z,_,hz'⟩ := Ideal.IsPrime.prod_mem_iff.mp (hz.symm ▸ hNQ : (∏ i, -x i) ∈ Q)
    rw [neg_mem_iff] at hz'
    have hu (i : A) (h : x i ∈ Q) : i = z :=
      hx (SunBlocks.unique_zero Q (Nat.succ_pos n) hNQ _ _ h hz' (hr i) (hr z))
    have hz1 : (orbit I z).ncard = 1 := by
      rw [Set.ncard_eq_one]
      refine ⟨z,Set.eq_singleton_iff_unique_mem.mpr ⟨mem_orbit_self _,?_⟩⟩
      rintro _ ⟨σ,rfl⟩
      apply hu
      rw [show x (σ • z) = σ.val • x z from he _ _]
      exact (SunBlocks.inertia_mem Q σ.val σ.prop _).mpr hz'
    apply block_congruences hp hN hb hk' hbk
    rw [← hnat]
    exact with_simple I hp hp3 ha hz1 (fun i hi hiz =>
      ho' i hi (fun h => hiz (hu i h))) hmix hblock hb
  · intro hN
    obtain ⟨a,ha,_,ho',hmix⟩ := inertia_structure hp hp3 (Or.inr hN) Q hc x hx hne he hr
    have hu (i : A) : x i ∉ Q := by
      intro h'
      have hpow := Ideal.pow_mem_of_mem Q h' (n+2) (by omega)
      rw [hr] at hpow
      have h1 := Q.sub_mem (Ideal.mul_mem_left _ (((n+1 : ℕ) : 𝓞 L)+1) h') hpow
      rw [sub_sub_cancel] at h1
      have h2 : ((n+2 : ℕ) : 𝓞 L) ∈ Q := by
        exact (under_nat (p := p) Q).mpr hN
      have h3 : (1 : 𝓞 L) ∈ Q := by simpa [Nat.cast_succ] using Q.sub_mem h2 h1
      exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one Q).mpr h3)
    exact no_simple I hp hp2 ha (fun i hi => ho' i hi (hu i))
      hmix hblock hb
end SunDeep
namespace SunCensus

def test (b k : ℕ) : Bool :=
  let n := b*k
  (6*(b+1))^13 % (n+1) == 0 &&
    (n+2).minFac != n+2 &&
    (n+2).primeFactorsList.all (fun p => p ≤ 3 || (p-2)%b == 0 || (b+2)%p == 0)

def passes (b : ℕ) : List (ℕ × ℕ) :=
  ((List.range' 2 (10000/b-1)).filter (test b)).map (fun k => (b,k))

def check (a len : ℕ) : List (ℕ × ℕ) :=
  (List.range' a len).flatMap passes

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem b0 : check 2 20 = [(3,341)] := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem b1 : check 22 100 = [] := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem b2 : check 122 500 = [] := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem b3 : check 622 1000 = [] := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem b4 : check 1622 1000 = [] := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem b5 : check 2622 1000 = [] := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem b6 : check 3622 1379 = [] := by decide +kernel
end SunCensus
namespace SunCensus
open Polynomial OeisA217785 MulAction
open scoped Classical

lemma power_bound {N D : ℕ} (hN : 0 < N) (h : N ≤ 10002) (hD : 0 < D)
    (hp : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ D) :
    N ∣ D^13 := by
  rw [← Nat.factorization_le_iff_dvd hN.ne' (by positivity),Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases h0 : N.factorization p = 0
  · simp [h0]
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr h0)
  have hb := hp p hprime (Nat.dvd_of_factorization_pos h0)
  have hc := (hprime.dvd_iff_one_le_factorization hD.ne').mp hb
  have hle : N.factorization p ≤ 13 := by
    by_contra! he
    have h1 := Nat.le_of_dvd hN ((hprime.pow_dvd_iff_le_factorization hN.ne').mpr
      (show 14 ≤ N.factorization p from he))
    have h2 := Nat.pow_le_pow_left hprime.two_le 14
    norm_num at h2
    omega
  omega

set_option maxHeartbeats 2000000 in
lemma found {b k : ℕ} (hb : 1 < b) (hk : 1 < k) (h : b*k ≤ 10000) (ht : test b k) :
    b = 3 ∧ k = 341 := by
  have hb' : b ≤ 5000 := by have := Nat.mul_le_mul_left b hk;omega
  have hk' : k ≤ 10000/b := by rw [Nat.le_div_iff_mul_le (by omega),mul_comm];exact h
  have he (a len : ℕ) (ha : a ≤ b) (hl : b < a+len) : (b,k) ∈ check a len := by
    apply List.mem_flatMap.mpr
    refine ⟨b,List.mem_range'.mpr ⟨b-a,by omega,by omega⟩,?_⟩
    exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨k-2,by omega,by omega⟩,ht⟩,rfl⟩
  by_cases h1 : b < 22
  · have hv := he 2 20 hb h1
    rw [b0] at hv
    simpa using hv
  by_cases h2 : b < 122
  · have hv := he 22 100 (by omega) h2; rw [b1] at hv;exact (List.not_mem_nil hv).elim
  by_cases h3 : b < 622
  · have hv := he 122 500 (by omega) h3; rw [b2] at hv;exact (List.not_mem_nil hv).elim
  by_cases h4 : b < 1622
  · have hv := he 622 1000 (by omega) h4; rw [b3] at hv;exact (List.not_mem_nil hv).elim
  by_cases h5 : b < 2622
  · have hv := he 1622 1000 (by omega) h5; rw [b4] at hv;exact (List.not_mem_nil hv).elim
  by_cases h6 : b < 3622
  · have hv := he 2622 1000 (by omega) h6; rw [b5] at hv;exact (List.not_mem_nil hv).elim
  have hv := he 3622 1379 (by omega) (by omega); rw [b6] at hv;exact (List.not_mem_nil hv).elim

theorem primitive {n : ℕ} (hn : n ≤ 10000) (hM : ¬ (n+2).Prime) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → IsPreprimitive (toPermHom f.Gal A).range A := by
  intro f A hi
  by_contra h
  obtain ⟨b,k,hb,hk,hbk,ht,hf⟩ := SunDeep.strong_restrictions (n := n) hi h
  subst n
  have hp : b*k+1 ∣ (6*(b+1))^13 := by
    apply power_bound (by omega) (by omega) (by positivity)
    intro p hprime hd
    by_cases h3 : 3 < p
    · exact dvd_mul_of_dvd_right (((ht p hprime h3).1 hd).1) _
    have := hprime.two_le
    have h6 : p ∣ 6 := by interval_cases p <;> decide
    exact dvd_mul_of_dvd_left h6 _
  have hh : test b k := by
    have hm := (Nat.not_prime_iff_minFac_lt (show 2 ≤ b*k+2 by omega)).mp hM
    simp only [test,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Nat.mod_eq_zero_of_dvd hp,
      List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨⟨trivial,hm.ne⟩,?_⟩
    intro p hmem
    by_cases h3 : p ≤ 3
    · exact Or.inl (Or.inl h3)
    rcases (ht p (Nat.prime_of_mem_primeFactorsList hmem) (by omega)).2
      (Nat.dvd_of_mem_primeFactorsList hmem) with h|h
    · exact Or.inl (Or.inr (Nat.mod_eq_zero_of_dvd h))
    · exact Or.inr (Nat.mod_eq_zero_of_dvd h)
  obtain ⟨rfl,rfl⟩ := found hb hk hn hh
  have hbad := hf 41 25 5 (by decide) (by decide) (by decide) rfl
    (by decide) (by decide) (by decide)
  exact (by decide : ¬ 3 ∣ 41*5-2) hbad
end SunCensus
namespace SunCensus
end SunCensus
namespace SunBinary
open SunNewton
variable {p a M i k : ℕ}

lemma node_pos (hp : 2 ≤ p) (i : ℕ) : 2 ≤ node p i := by
  unfold node
  split
  · exact le_rfl
  · exact (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)

lemma node_eq (hp : p.Prime) (hM : 2 ≤ M) (hi0 : 0 < i)
    (hi : i ≤ (M*(M-1)).factorization p) :
    (M.choose (node p i)).factorization p + i = (M*(M-1)).factorization p := by
  rw [node,if_neg hi0.ne']
  exact choose_node hp hi0 hM (split_pow hp hM hi)
end SunBinary
namespace SunBinary
open SunNewton
variable {p a e d i j w : ℕ}

lemma node_step (hp : 2 ≤ p) (i : ℕ) : node p (i+1) = node p i + width p i := by
  simp only [node,width,Nat.succ_ne_zero,if_false,pow_succ]
  split
  · subst i
    simp only [pow_zero,one_mul]
    omega
  · rw [Nat.mul_sub,mul_one,Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (by omega))]

lemma width_mono (hp : 2 ≤ p) (h : i ≤ j) : width p i ≤ width p j := by
  unfold width
  split
  · split
    · exact le_rfl
    · exact (show p-2 ≤ p-1 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · rw [if_neg (by omega : j ≠ 0)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

lemma weight_step (hp : 2 ≤ p) (hi : i < a) :
    weight p a e d (i+1) + e = weight p a e d i + width p i*d := by
  unfold weight
  rw [node_step hp,add_mul,show a-i = a-(i+1)+1 by omega, add_mul,one_mul]
  omega

lemma two_low (hp : 2 ≤ p) (hi : Low p a e d i) (hj : Low p a e d j) (hij : i < j) :
    width p i*d = e := by
  have h₁ := hi.2 (i+1) (by have := hj.1; omega)
  have h₂ := hj.2 (j-1) (by have := hj.1; omega)
  have h₃ := weight_step (e := e) (d := d) hp (show i < a by have := hj.1; omega)
  have h₄ := weight_step (e := e) (d := d) hp (show j-1 < a by have := hj.1; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h₄
  have h₅ := Nat.mul_le_mul_right d (width_mono hp (by omega : i ≤ j-1))
  omega

lemma two_slopes (hp : 2 ≤ p) (hi : Low p a e d i) (hj : Low p a e d j) (h : i ≠ j) :
    ∃ t < a, width p t*d = e := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨i,lt_of_lt_of_le h hj.1,two_low hp hi hj h⟩
  · exact ⟨j,lt_of_lt_of_le h hi.1,two_low hp hj hi h⟩
end SunBinary
namespace SunBinary
open SunNewton
open NumberField Finset
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x t : 𝓞 L} {M a d e i k : ℕ}

lemma term_le (_hp2 : 2 ≤ p) (ha : (M*(M-1)).factorization p = a)
    (hd : 0 < d) (hi : Low p a e d i) (hk : 2 ≤ k) (hk' : k ≤ M) :
    weight p a e d i ≤ (M.choose k).factorization p * e + k*d ∧
    ((M.choose k).factorization p * e + k*d = weight p a e d i →
      ∃ j, Low p a e d j ∧ k = node p j) := by
  obtain ⟨j,hj,hjk,hv⟩ := dominates hp.out hk hk'
  rw [ha] at hj hv
  have hle := hi.2 j hj
  have hm := Nat.mul_le_mul_right e hv
  have hm' := Nat.mul_le_mul_right d hjk
  have ht : weight p a e d j ≤ (M.choose k).factorization p * e + k*d :=
    Nat.add_le_add hm hm'
  refine ⟨hle.trans ht,fun he => ⟨j,⟨hj,fun r hr => ht.trans (he.symm ▸ hi.2 r hr)⟩,?_⟩⟩
  apply le_antisymm _ hjk
  by_contra! hn
  have hlt := Nat.mul_lt_mul_of_pos_right hn hd
  unfold weight at *
  omega

set_option maxHeartbeats 600000 in
lemma minimum_terms (hp2 : 2 ≤ p) (ha0 : 0 < a) (he0 : 0 < e) (hM : 2 ≤ M) (hx : x ∉ P)
    (ha : (M*(M-1)).factorization p = a) (he : P.ramificationIdx ℤ = e)
    (ht : Exact P t d) (hd : 0 < d) (hi : Low p a e d i) :
    let S := (x+t)^M - x^M - M*x^(M-1)*t
    S ∈ P^(weight p a e d i) ∧
      (Exact P S (weight p a e d i) ∨ ∃ r < a, width p r*d = e) := by
  intro S
  let f := fun k => t^k*x^(M-k)*(M.choose k : 𝓞 L)
  have hf (k : ℕ) (hk : k ∈ Icc 2 M) : Exact P (f k) ((M.choose k).factorization p * e + k*d) :=
    he ▸ term_exact (p := p) hx ht (mem_Icc.mp hk).2
  have hS : S = ∑ k ∈ Icc 2 M, f k := (taylor x t hM).symm
  rw [hS]
  refine ⟨Ideal.sum_mem _ fun k hk => (hf k hk).lower
    (term_le hp2 ha hd hi (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).1,?_⟩
  by_cases hc : ∃ r < a, width p r*d = e
  · exact Or.inr hc
  left
  have hi' : i ≤ (M*(M-1)).factorization p := ha.symm ▸ hi.1
  have hmem := mem_Icc.mpr ⟨node_pos hp2 i,node_le hp.out hM hi'⟩
  have hi0 : 0 < i ∨ 2 < p := by
    by_contra! h
    have hi0 := Nat.eq_zero_of_le_zero h.1
    have hp' : p = 2 := by omega
    have hh := hi.2 1 ha0
    rw [hi0,hp'] at hh
    simp only [weight,node, ↓reduceIte, one_ne_zero, pow_one, Nat.sub_zero] at hh
    rw [Nat.sub_mul,one_mul] at hh
    have := Nat.le_mul_of_pos_left e ha0
    omega
  have heq := hi0.elim (fun h => node_eq hp.out hM h hi') (fun h => SunNewton.node_eq hp.out h hM hi')
  rw [ha] at heq
  have ht' : Exact P (f (node p i)) (weight p a e d i) := by
    unfold weight
    rw [show a-i = (M.choose (node p i)).factorization p by omega]
    exact hf _ hmem
  rw [← add_sum_erase _ f hmem]
  apply ht'.add_hi
  apply Ideal.sum_mem
  intro k hk
  obtain ⟨hne,hk'⟩ := mem_erase.mp hk
  obtain ⟨hle,hmin⟩ := term_le hp2 ha hd hi (mem_Icc.mp hk').1 (mem_Icc.mp hk').2
  apply (hf _ hk').lower
  by_contra! h
  obtain ⟨j,hj,rfl⟩ := hmin (by omega)
  exact hc (two_slopes hp2 hi hj (by rintro rfl; contradiction))
end SunBinary
namespace SunBinary
open SunNewton
variable {p a M j i k : ℕ}

lemma width_strict (hp : 2 ≤ p) (h : i < j) : width p i < width p j := by
  rw [width,width,if_neg (show j ≠ 0 by omega)]
  split
  · exact (show p-2 < p-1 by omega).trans_le (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega : 1 < p) h) (by omega)

lemma node_mono (hp : 2 ≤ p) (h : i ≤ j) : node p i ≤ node p j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [node_step hp]; exact ih.trans (Nat.le_add_right _ _)

lemma last_vertex (hp : 2 ≤ p) (hj : j < a) (hi : i ≤ a) :
    weight p a (width p j) 1 (j+1) ≤ weight p a (width p j) 1 i ∧
    (j+1 < i → weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 i) := by
  rcases le_or_gt i (j+1) with h|h
  · refine ⟨?_,fun ht => (not_lt_of_ge h ht).elim⟩
    suffices aux : ∀ r, i ≤ r → r ≤ j+1 →
        weight p a (width p j) 1 r ≤ weight p a (width p j) 1 i from aux _ h le_rfl
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r _ ih =>
      intro hl
      have hs := weight_step (d := 1) (e := width p j) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_mono hp (show r ≤ j by omega)
      exact le_trans (by omega) (ih (by omega))
  · suffices aux : weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 i from
      ⟨aux.le,fun _ => aux⟩
    have hl : j+1 ≤ i := h.le
    suffices aux : ∀ r, j+1 ≤ r → r ≤ a → j+1 < r →
        weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 r from aux _ hl hi (by omega)
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => omega
    | succ r hr ih =>
      intro hle _
      have hs := weight_step (d := 1) (e := width p j) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_strict hp (show j < r by omega)
      rcases hr.eq_or_lt with he|he
      · rw [he]
        omega
      · exact (ih (by omega) he).trans (by omega)

lemma last_coeff (hp : p.Prime) (hp2 : 2 ≤ p) (ha : (M*(M-1)).factorization p = a)
    (hj : j < a) (hk : 2 ≤ k) (hk' : k ≤ M) :
    let f := fun t => (M.choose t).factorization p * width p j + t
    f (node p (j+1)) ≤ f k ∧ (node p (j+1) < k → f (node p (j+1)) < f k) := by
  let : Fact p.Prime := ⟨hp⟩
  intro f
  have hi : Low p a (width p j) 1 (j+1) := ⟨hj, fun i hi => (last_vertex hp2 hj hi).1⟩
  have heq := node_eq hp (by omega : 2 ≤ M) (by omega) (by rw [ha]; exact hj : j+1 ≤ (M*(M-1)).factorization p)
  rw [ha] at heq
  have h : f (node p (j+1)) = weight p a (width p j) 1 (j+1) := by
    unfold f weight
    rw [show a-(j+1) = (M.choose (node p (j+1))).factorization p by omega,mul_one]
  rw [h]
  obtain ⟨hle,hm⟩ := term_le hp2 ha (show 0 < 1 by decide) hi hk hk'
  rw [mul_one] at hle hm
  refine ⟨hle,fun ht => hle.lt_of_ne fun he => ?_⟩
  obtain ⟨i,hii,rfl⟩ := hm he.symm
  have hgt : j+1 < i := lt_of_not_ge fun h => ht.not_ge (node_mono hp2 h)
  exact ((last_vertex hp2 hj hii.1).2 hgt).not_ge (hii.2 _ hj)
end SunBinary
namespace SunBinary
open SunNewton
open NumberField Finset Polynomial
variable {A R : Type} [Fintype A] [CommRing R] [IsDomain R] {n p j a : ℕ}
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]

lemma count_layers (hp2 : 2 ≤ p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : j < a) (s : Finset A)
    (hs : ∀ i, i ∈ s ↔ width p j * ord P (1-x i) < P.ramificationIdx ℤ) :
    n-s.card+2 = p^(j+1) := by
  classical
  let w (i : A) := ord P (1-x i)
  let f (k : ℕ) := ((n+2).choose k).factorization p
  have hw (i : A) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have h0 := over_ne p P
  have he := ((ram_exact (p := p) P).pos).mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hcoeff (k : ℕ) (hk : k ≤ n) :
      Exact P ((∏ i, (X + C (1-x i))).coeff k) (f (k+2)*P.ramificationIdx ℤ) := by
    rw [binomial_coeff hc x hx hu hr]
    exact nat_exact P (Nat.choose_pos (by omega)).ne'
  have hsmall := card_le_univ s
  rw [hc] at hsmall
  have hsum := threshold_exact h0 _ w hw s hs
  rw [hc] at hsum
  have hval := hsum.unique (hcoeff (n-s.card) (by omega))
  let b := node p (j+1)
  have hb : 2 ≤ b := node_pos hp2 _
  have hb' : b ≤ n+2 := node_le hp.out (by omega) (by rw [ha];exact hj)
  have ht := threshold_bound h0 _ w hw s hs (by rw [hc];omega : b-2 ≤ Fintype.card A)
    (hcoeff (b-2) (by omega))
  rw [hc,hval,Nat.sub_add_cancel hb] at ht
  have hh := count_at_vertex he f hb hb' (fun _ => last_coeff hp.out hp2 ha hj)
    (Nat.sub_le _ _) ht.1 ht.2
  simpa [b,node] using hh
end SunBinary
namespace SunBinary
open SunNewton
open NumberField
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x y : 𝓞 L} {n a d e w : ℕ}

lemma root_order (ha0 : 0 < a) (he0 : 0 < e) (hp2 : 2 ≤ p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : P.ramificationIdx ℤ = e)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (ht : Exact P (1-x) d) (hd : 0 < d) :
    ∃ r < a, width p r*d = e := by
  obtain ⟨i,hi⟩ := low_exists p a e d
  have ht' : Exact P (x-1) d := by
    constructor
    · simpa using (P^d).neg_mem ht.1
    · exact fun h => ht.2 (by simpa using (P^(d+1)).neg_mem h)
  have h₁ : (1 : 𝓞 L) ∉ P := fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have h := (minimum_terms hp2 ha0 he0 (by omega : 2 ≤ n+2) h₁ ha he ht' hd hi).2
  apply h.resolve_left
  intro h
  apply h.nz
  rw [add_sub_cancel,hr,one_pow,one_pow]
  push_cast
  ring
end SunBinary
namespace SunBinary
open SunNewton
open NumberField Finset MulAction
variable {p a j e n : ℕ} {A : Type} [Fintype A]

lemma level_count (hp : 2 ≤ p) (he : 0 < e) (w : A → ℕ)
    (hv : ∀ i, 0 < w i → ∃ r < a, width p r*w i = e)
    (hc : ∀ r < a, (univ.filter fun i => e ≤ width p r*w i).card + 2 = p^(r+1))
    (hj : j < a) :
    (univ.filter fun i => width p j*w i = e).card = width p j := by
  classical
  let S (r : ℕ) := univ.filter fun i => e ≤ width p r*w i
  have hm (r t : ℕ) (i : A) (h : r < t) (hi : 0 < w i) : width p r*w i < width p t*w i :=
    Nat.mul_lt_mul_of_pos_right (width_strict hp h) hi
  have hS (r i) : i ∈ S r ↔ e ≤ width p r*w i := by simp [S]
  have hC (r : ℕ) (h : r < a) : (S r).card + 2 = p^(r+1) := hc r h
  cases j with
  | zero =>
    have h : (univ.filter fun i => width p 0*w i = e) = S 0 := by
      ext i
      rw [hS,mem_filter]
      refine ⟨fun h => h.2.ge,fun h => ⟨mem_univ _,?_⟩⟩
      have hi : 0 < w i := by by_contra! ht; simp [Nat.eq_zero_of_le_zero ht] at h;omega
      obtain ⟨r,_,hr⟩ := hv i hi
      have hle := Nat.mul_le_mul_right (w i) (width_mono hp (Nat.zero_le r))
      omega
    have hh := hC 0 hj
    rw [pow_one] at hh
    rw [h,show width p 0 = p-2 from rfl]
    omega
  | succ j =>
    have hs : S j ⊆ S (j+1) := fun i hi =>
      (hS _ _).mpr (((hS _ _).mp hi).trans (Nat.mul_le_mul_right _ (width_mono hp (Nat.le_succ j))))
    have h : (univ.filter fun i => width p (j+1)*w i = e) = S (j+1) \ S j := by
      ext i
      rw [mem_sdiff,hS,hS,mem_filter]
      constructor
      · rintro ⟨_,ht⟩
        have hi : 0 < w i := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at ht;omega
        have := hm j (j+1) i (by omega) hi
        exact ⟨ht.ge,by omega⟩
      · rintro ⟨ht,ht'⟩
        have hi : 0 < w i := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at ht;omega
        obtain ⟨r,_,hr⟩ := hv i hi
        refine ⟨mem_univ _,le_antisymm ?_ ht⟩
        have hjr : j < r := by
          by_contra! h
          exact ht' (hr ▸ Nat.mul_le_mul_right _ (width_mono hp h))
        exact (Nat.mul_le_mul_right _ (width_mono hp hjr)).trans hr.le
    rw [h,card_sdiff_of_subset hs,width,if_neg (by omega : j+1 ≠ 0),Nat.mul_sub,mul_one]
    have h1 := hC j (by omega)
    have h2 := hC (j+1) hj
    rw [pow_succ p (j+1)] at h2
    omega
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {P : Ideal (𝓞 L)} [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
    [MulAction Gal(L/ℚ) A]

lemma level_orbit (hp2 : 2 ≤ p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj0 : 0 < j) (hj : j < a) (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ i : A, (orbit (P.inertia Gal(L/ℚ)) i).ncard = width p j ∧
       ∀ k, k ∈ orbit (P.inertia Gal(L/ℚ)) i ↔ width p j * ord P (1-x k) = P.ramificationIdx ℤ := by
  classical
  let w (i : A) := ord P (1-x i)
  let e := P.ramificationIdx ℤ
  have hpos : 0 < e := (ram_exact (p := p) P).pos.mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hw (i : A) : Exact P (1-x i) (w i) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have hv (i : A) (h : 0 < w i) := root_order (by omega : 0 < a) hpos hp2 ha rfl (hr i) (hw i) h
  let S := univ.filter fun i => width p j*w i = e
  have hcard : S.card = width p j := by
    refine level_count hp2 hpos w hv ?_ hj
    intro r h
    let t := univ.filter fun i => e ≤ width p r*w i
    have hh := count_layers (P := P) hp2 ha hc x hx hu hr h tᶜ (by
      intro i; simp [t,w,e])
    rw [card_compl,← hc,Nat.sub_sub_self (card_le_univ t)] at hh
    exact hh
  have hw' : 0 < width p j := by
    unfold width
    split
    · omega
    · exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (hcard.symm ▸ hw' : 0 < S.card)
  have hei := (mem_filter.mp hi).2
  let I := P.inertia Gal(L/ℚ)
  let T := (orbit I i).toFinset
  have he' (σ : Gal(L/ℚ)) (k : A) : 1-x (σ • k) = σ • (1-x k) := by rw [he,smul_sub,smul_one]
  have hd : e ∣ (orbit I i).ncard * w i := orbit_order p P (fun i => 1-x i) he' i (hw i)
  have hwi : 0 < w i := Nat.pos_of_ne_zero (fun h => by simp [h] at hei;omega)
  have hs : T ⊆ S := by
    intro k hk
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hk
    have ht : w (σ • i) = w i := by
      apply (hw _).unique
      rw [show 1-x (σ • i) = σ.val • (1-x i) from he' _ _]
      exact exact_smul σ (hw i)
    exact mem_filter.mpr ⟨mem_univ _,by rw [ht];exact hei⟩
  have hl := Nat.le_of_dvd (Nat.mul_pos ((Set.ncard_pos (Set.toFinite _)).mpr (show
      (orbit I i).Nonempty from ⟨i,mem_orbit_self i⟩)) hwi) hd
  have hec : T.card = (orbit I i).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hle : S.card ≤ T.card := by
    rw [hec,hcard]
    exact Nat.le_of_mul_le_mul_right (hei.le.trans hl) hwi
  have ht := eq_of_subset_of_card_le hs hle
  refine ⟨i,hec.symm.trans ((congrArg Finset.card ht).trans hcard),fun k => ?_⟩
  change k ∈ orbit I i ↔ width p j*w k = e
  rw [← Set.mem_toFinset,show (orbit I i).toFinset = S from ht]
  simp [S]
end SunBinary
namespace SunIndex
open Finset MulAction SunPartitions
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] [ht : IsPretransitive G A]

lemma labels (I : Subgroup G) {T : Set A} (hT : IsBlock G T) {z : A} (hz : z ∈ T) :
    ∃ f : A → Set (Set A), (∀ (g : I) (i : A), f (g • i) = f i) ∧
      (∀ i ∈ T, f i = orbit I T) ∧
      (∀ i, (f i).ncard ∣ (orbit I i).ncard) ∧
      ∀ i, {j | f j = f i}.ncard = T.ncard * (f i).ncard := by
  choose g hg using fun i : A => ht.exists_smul_eq z i
  let C (i : A) := g i • T
  have hi (i : A) : i ∈ C i := ⟨z,hz,hg i⟩
  have uniq (i : A) (σ : G) (h : i ∈ σ • T) : C i = σ • T :=
    isBlock_iff_smul_eq_smul_of_nonempty.mp hT ⟨i,hi i,h⟩
  let f (i : A) := orbit I (C i)
  refine ⟨f,?_,?_,fun i => orbit_dvd (hT.translate (g i)).subgroup (hi i),?_⟩
  · intro σ i
    have he : C (σ • i) = σ • C i := by
      change _ = σ.val • g i • T
      rw [← mul_smul]
      apply uniq
      rw [mul_smul]
      exact ⟨i,hi i,rfl⟩
    unfold f
    rw [he,orbit_smul]
  · intro i h
    have he := uniq i 1 (by simpa)
    rw [one_smul] at he
    simp [f,he]
  intro i
  have hc (S : Set A) (h : S ∈ f i) : ∃ g : G, S = g • T := by
    obtain ⟨σ,rfl⟩ := h
    exact ⟨σ.val*g i,(mul_smul σ.val (g i) T).symm⟩
  have hiff (j : A) : f j = f i ↔ ∃ S ∈ f i, j ∈ S := by
    constructor
    · intro he
      exact ⟨C j,he ▸ (show C j ∈ f j from mem_orbit_self _),hi j⟩
    · rintro ⟨S,hS,hj⟩
      obtain ⟨σ,rfl⟩ := hc _ hS
      apply orbit_eq_iff.mpr
      rw [uniq j σ hj]
      exact hS
  let W (S : Set A) := S.toFinset
  have hh : {j | f j = f i}.toFinset = (f i).toFinset.biUnion W := by
    ext j
    simp [W,hiff]
  have hdis : (↑(f i).toFinset : Set (Set A)).PairwiseDisjoint W := by
    intro S hS R hR hne
    obtain ⟨σ,rfl⟩ := hc S (Set.mem_toFinset.mp hS)
    obtain ⟨τ,rfl⟩ := hc R (Set.mem_toFinset.mp hR)
    apply Finset.disjoint_left.mpr
    exact fun _ h h' => Set.disjoint_left.mp (hT hne) (Set.mem_toFinset.mp h) (Set.mem_toFinset.mp h')
  rw [Set.ncard_eq_toFinset_card',hh,card_biUnion hdis,
    Set.ncard_eq_toFinset_card' (f i),mul_comm,← smul_eq_mul,← sum_const]
  refine sum_congr rfl ?_
  intro S hS
  obtain ⟨σ,rfl⟩ := hc S (Set.mem_toFinset.mp hS)
  exact (Set.ncard_eq_toFinset_card' _).symm.trans (Set.ncard_smul_set _ _)
end SunIndex
namespace SunIndex
open Finset
variable {s t : Finset ℕ} {p a b j d : ℕ}
end SunIndex
namespace SunIndex
open Finset
open scoped Classical
variable {a p b : ℕ} {ι : Type}
end SunIndex
namespace SunIndex
open Finset MulAction SunPartitions SunNewton
open scoped Classical Pointwise
variable {A G ι : Type} [Group G] [MulAction G A] [Fintype A] {p a b : ℕ}
end SunIndex
namespace SunIndex
open Finset MulAction SunPartitions SunNewton
open scoped Classical Pointwise
variable {A G ι : Type} [Group G] [MulAction G A] [Fintype A] {p a b : ℕ}
end SunIndex
namespace SunIndex
open Finset MulAction SunPartitions SunNewton
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] [IsPretransitive G A] {p a b : ℕ}
end SunIndex
namespace SunIndex
open SunPartitions SunNewton SunDeep Finset
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise
end SunIndex
namespace SunIndex
open Finset MulAction SunPartitions SunNewton
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] {p a b : ℕ}
end SunIndex
namespace SunIndex
open Finset MulAction SunPartitions
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] [IsPretransitive G A] {p a : ℕ}
end SunIndex
namespace SunIndex
open SunPartitions SunNewton SunDeep Finset
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise
end SunIndex
namespace SunIndex
variable {x a c : ℕ}
end SunIndex
namespace SunPower
open SunFamilies Polynomial OeisA217785
variable {r m b k n u v t : ℕ}
end SunPower
namespace SunPower
open SunFamilies Polynomial OeisA217785
variable {r m b k n u v t : ℕ}
end SunPower
namespace SunPower
open SunFamilies OeisA217785 Polynomial
open scoped Classical
open SunEarlier

lemma power_bounded {a m r L K : ℕ} (_ha : 0 < a) (hm : 0 < m) (hr : r.Prime) (hb : m^m+1 < r)
    (hL : 3 ≤ L) (hprod : L*K = m*r^a) (hnd : ¬ r ∣ L)
    (hs : (L : ZMod r)^(m*r^a) = 1 ∨ (L : ZMod r)^(m*r^a) = (-1)^(m*r^a)) : False := by
  let : Fact r.Prime := ⟨hr⟩
  have hc := (hr.coprime_iff_not_dvd.mpr hnd).symm
  have hd : L ∣ m := (hc.pow_right a).dvd_of_dvd_mul_right (hprod ▸ dvd_mul_right L K)
  have hu : L^m ≤ m^m := Nat.pow_le_pow_left (Nat.le_of_dvd hm hd) _
  have hv : 1 < L^m := Nat.one_lt_pow hm.ne' (by omega)
  have hF (x : ZMod r) (d : ℕ) : x^(r^d) = x := by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
  rw [mul_comm m,pow_mul,hF,pow_mul,hF] at hs
  have h : (L : ZMod r)^m = 1 ∨ (L : ZMod r)^m = -1 := by
    rcases m.even_or_odd with he|ho
    · rw [he.neg_one_pow,or_self] at hs
      exact Or.inl hs
    · rwa [ho.neg_one_pow] at hs
  rcases h with h|h
  · apply Nat.not_dvd_of_pos_of_lt (by omega : 0 < L^m-1) (by omega : L^m-1 < r)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hv.le,Nat.cast_pow,Nat.cast_one,h,sub_self]
  · apply Nat.not_dvd_of_pos_of_lt (by omega : 0 < L^m+1) (by omega : L^m+1 < r)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one,h,neg_add_cancel]

lemma power_irreducible {a m r n : ℕ} (ha : 0 < a) (hm : 0 < m) (hr : r.Prime) (hb : m^m+1 < r)
    (he : n+1 = m*r^a) : Irreducible ((polyS n).map (Int.castRingHom ℚ)) := by
  have hd : r ∣ m*r^a := dvd_mul_of_dvd_right (dvd_pow_self r ha.ne') _
  have hn : 1 ≤ n := by
    have := Nat.le_of_dvd (by omega : 0 < n+1) (he.symm ▸ hd : r ∣ n+1)
    have := hr.two_le
    omega
  by_contra h
  obtain ⟨A,B,hA,hB,hp,hc,hw⟩ := SunResultantProof.leading_obstruction hn h
  rw [he] at hp hw
  by_cases h' : r ∣ A
  · have hB' : ¬r ∣ B := fun hh => hr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h' hh)
    exact power_bounded ha hm hr hb hB ((mul_comm B A).trans hp) hB'
      (hw B _ r (Or.inr rfl) (Or.inl rfl) hd
        (hr.coprime_iff_not_dvd.mpr hB').symm)
  · exact power_bounded ha hm hr hb hA hp h'
      (hw A _ r (Or.inl rfl) (Or.inl rfl) hd
        (hr.coprime_iff_not_dvd.mpr h').symm)
end SunPower
namespace SunPower
open SunFamilies OeisA217785 Polynomial
open scoped Classical
open SunEarlier
variable {n m r a : ℕ}

lemma classify (hn : 1 ≤ n) (h : Nonexceptional n → {p | Witness n p}.Infinite) :
    (∀ p : ℕ, p.Prime → ¬ Irreducible ((polyS n).map (Int.castRingHom (ZMod p)))) ↔
      ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) := by
  refine ⟨fun hh => ?_,exceptional n hn⟩
  by_contra hx
  obtain ⟨p,hp,hv⟩ := (h hx).nonempty
  exact hh p hp hv
end SunPower
namespace SunPower
variable {r m b k n u v t l : ℕ}
end SunPower
namespace SunPower
open SunFamilies OeisA217785 Polynomial
variable {r m b k n u v : ℕ}
end SunPower
namespace SunPower
open SunFamilies OeisA217785 Polynomial
variable {r m b k n u v : ℕ}
end SunPower
namespace SunIndex
open SunFamilies OeisA217785 Polynomial SunPower
variable {p a n b k : ℕ}
end SunIndex
namespace SunIndex
variable {p a n : ℕ}

lemma three_neighbor (ha : 1 < a) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ 3^a+1 := by
  have h8 : ¬ 8 ∣ 3^a+1 := by
    have h : 3^a % 8 = 1 ∨ 3^a % 8 = 3 := by
      clear ha
      induction a with
      | zero => decide
      | succ a ih =>
        rw [pow_succ,Nat.mul_mod]
        rcases ih with h|h <;> rw [h] <;> decide
    omega
  have h3 : ¬ 3 ∣ 3^a+1 := by
    intro h
    exact Nat.prime_three.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 3 (by omega : a ≠ 0))).mp h)
  by_contra! hn
  have he : 3^a+1 = 2^(3^a+1).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by positivity)
    intro q hp hd
    have := hp.two_le
    have hh : q ≠ 3 := by rintro rfl; contradiction
    by_contra hh'
    exact hn q hp (by omega) hd
  have hl := Nat.pow_le_pow_right (by decide : 0 < 3) ha
  have hlt : 3 ≤ (3^a+1).primeFactorsList.length := by
    by_contra! hh
    interval_cases h : (3^a+1).primeFactorsList.length <;> norm_num at he <;> omega
  apply h8
  conv_rhs => rw [he]
  exact pow_dvd_pow 2 hlt

lemma two_neighbor (ha : 1 < a) (hne : a ≠ 3) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ 2^a+1 := by
  have h2 : ¬ 2 ∣ 2^a+1 := by
    intro h
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a ≠ 0))).mp h)
  by_contra! hn
  let m := (2^a+1).primeFactorsList.length
  have he : 2^a+1 = 3^m := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by positivity)
    intro q hp hd
    have := hp.two_le
    have hh : q ≠ 2 := by rintro rfl; contradiction
    by_contra hh'
    exact hn q hp (by omega) hd
  have hm : 0 < m := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,pow_zero] at he;have := Nat.two_pow_pos a;omega
  have hd : 3 ∣ 2^a+1 := by rw [he];exact dvd_pow_self _ hm.ne'
  have ho : Odd a := by
    rcases a.even_or_odd with h|h
    · rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,
        show (2:ZMod 3) = -1 by decide,h.neg_one_pow] at hd
      exact ((by decide : (1:ZMod 3)+1 ≠ 0) hd).elim
    exact h
  have h5 : 5 ≤ a := by obtain ⟨l,hl⟩ := ho;omega
  have hbig : 3*a < 2^a+1 := by
    clear he hd ho hm hn h2 ha hne m
    induction a,h5 using Nat.le_induction with
    | base => decide
    | succ a h ih => rw [pow_succ];omega
  have hv := padicValNat.pow_add_pow (by decide : Odd 3) (by decide : 3 ∣ 2+1)
    (by decide : ¬3 ∣ 2) ho
  rw [one_pow,he,← Nat.factorization_def _ Nat.prime_three,Nat.prime_three.factorization_pow,
    Finsupp.single_eq_same,show 2+1 = 3 from rfl,padicValNat.self (by decide : 1 < 3)] at hv
  have hle : 3^padicValNat 3 a ≤ a :=
    Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  rw [he,hv,pow_add,pow_one] at hbig
  omega
end SunIndex
namespace SunIndex
open SunFamilies Polynomial OeisA217785 SunPower
open SunEarlier
open scoped Classical
variable {p a n : ℕ}
end SunIndex
namespace SunIndex
open Finset
open scoped Classical
variable {p a b k : ℕ} {T U : Finset ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {a d : ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {a d r s m n : ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {n k b q p a u g : ℕ}
end SunIndex
namespace SunIndex
open Finset SunFamilies Polynomial OeisA217785 SunPower
variable {p n b k a r s : ℕ} {T U : Finset ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {a d : ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {a : ℕ}
end SunIndex
namespace SunIndex
open Finset SunFamilies Polynomial OeisA217785 SunPower
variable {p n b k a d m e l q : ℕ} {T U V W R S : Finset ℕ}
end SunIndex
namespace SunIndex
open Finset SunFamilies Polynomial OeisA217785 SunPower
variable {p n b k a r : ℕ} {T U : Finset ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {p q b k n : ℕ}
end SunIndex
namespace SunIndex
open SunFamilies
variable {p n : ℕ}
end SunIndex
namespace SunIndex
open Finset SunFamilies SunPower Polynomial OeisA217785
variable {n p : ℕ}
end SunIndex
namespace SunIndex
open Finset
end SunIndex
namespace SunTwelve
variable {R : Type} [CommRing R]
end SunTwelve
namespace SunIndex
open Finset SunTwelve
end SunIndex
namespace SunIndex
open Finset
end SunIndex
namespace SunIndex
open Finset SunFamilies SunPower Polynomial OeisA217785
variable {n p : ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {T U : Finset ℕ} {a d m s t l : ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {p a d s k : ℕ}
end SunIndex
namespace SunIndex
open Finset
variable {p q l d s : ℕ}
end SunIndex
namespace SunIndex
open Finset SunFamilies SunPower Polynomial OeisA217785
variable {p n l : ℕ}
end SunIndex
namespace SunIndex
open Finset
end SunIndex
namespace SunIndex
variable {p x y : ℕ}
end SunIndex
namespace SunIndex
variable {q p d e : ℕ} {a b : ℤ}
end SunIndex
namespace SunIndex
variable {q p d e : ℕ} {a b : ℤ}
end SunIndex
namespace SunIndex
open Finset
variable {p d e f m l : ℕ} {R S : Finset ℕ}
end SunIndex
namespace SunIndex
open Finset SunFamilies Polynomial OeisA217785 SunPower
variable {p n b k a : ℕ} {T U : Finset ℕ}
end SunIndex
namespace SunPowers
open SunIndex SunFamilies SunPower Polynomial OeisA217785
end SunPowers
namespace SunShift
open SunFamilies OeisA217785 Polynomial
variable {p n : ℕ}
end SunShift
namespace SunShift
open SunFamilies OeisA217785 Polynomial
open SunEarlier
variable {p n : ℕ}
end SunShift
namespace SunShift
open Polynomial OeisA217785 SunResultantProof
end SunShift
namespace SunShift
open Polynomial OeisA217785 SunResultantProof MulAction NumberField
open scoped Classical
open SunBasic
end SunShift
namespace SunShift
open Polynomial OeisA217785 SunResultantProof

lemma factor_pair {n : ℕ} (hn : 1 ≤ n)
    (hi : ¬ Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    ∃ a b : ℤ[X], polyS n = a*b ∧ 0 < a.natDegree ∧ a.natDegree ≤ b.natDegree := by
  by_contra hex
  apply hi
  let f := polyS n
  have hd : f.natDegree = n := sunDegree n
  have hc : f.coeff 0 = 1 := by simp [f,polyS,finsetSum_coeff,coeff_X_pow]
  have hunit (a : ℤ[X]) (ha : a ∣ f) (h : a.natDegree = 0) : IsUnit a := by
    obtain ⟨b,hb⟩ := ha
    rw [eq_C_of_natDegree_eq_zero h]
    apply isUnit_C.mpr
    exact isUnit_of_dvd_one ⟨b.coeff 0, by simpa [hb,coeff_mul] using hc.symm⟩
  have hprim : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro r hr
    exact isUnit_C.mp (hunit _ hr (natDegree_C _))
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  refine ⟨fun hu => (show 0 < n from hn).ne' (hd ▸ natDegree_eq_zero_of_isUnit hu), ?_⟩
  intro a b hab
  by_contra! hu
  have ha := Nat.pos_of_ne_zero (fun h => hu.1 (hunit a ⟨b,hab⟩ h))
  have hb := Nat.pos_of_ne_zero (fun h => hu.2 (hunit b ⟨a,hab.trans (mul_comm ..)⟩ h))
  rcases le_total a.natDegree b.natDegree with he|he
  · exact hex ⟨a,b,hab,ha,he⟩
  · exact hex ⟨b,a,hab.trans (mul_comm ..),hb,he⟩
end SunShift
namespace SunShift
open Polynomial OeisA217785
variable {n p a : ℕ}

lemma final_level (hp : p.Prime) (ha : 0 < a) (he : n+2 = p^a) :
    ((n+2)*(n+2-1)).factorization p = a := by
  have hd : p ∣ n+2 := by rw [he];exact dvd_pow_self _ ha.ne'
  have hn : ¬ p ∣ n+1 := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hd)
  rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
    show n+2-1 = n+1 by omega,Nat.factorization_eq_zero_of_not_dvd hn,add_zero,
    he,hp.factorization_pow,Finsupp.single_eq_same]
end SunShift
namespace SunShift
open Finset
variable {p b a j : ℕ} {s : Finset ℕ}

lemma upper_digits (hp : 2 < p) (hs : s.Nonempty)
    (_hj : j ∈ s) (hle : ∀ i ∈ s, j ≤ i)
    (he : b*p^j = ∑ i ∈ s, p^i) :
    ∃ r : ℕ, p^r ≤ b ∧ b*(p-1) < p^(r+1) := by
  let m := s.max' hs
  have hm : m ∈ s := max'_mem _ _
  have hsub : s ⊆ range (m+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' s i hi))
  have ht : (∑ i ∈ s, p^i)*(p-1) < p^(m+1) := by
    have hu := Nat.mul_le_mul_right (p-1)
      (sum_le_sum_of_subset_of_nonneg (f := fun i => p^i) hsub (fun _ _ _ => by omega))
    rw [geom_sum_mul_of_one_le (by omega : 1 ≤ p)] at hu
    have : 0 < p^(m+1) := by positivity
    omega
  have hpos : 0 < p^j := by positivity
  refine ⟨m-j,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hpos
    rw [he,← pow_add,Nat.sub_add_cancel (hle m hm)]
    exact single_le_sum (f := fun i => p^i) (fun _ _ => by omega) hm
  · apply lt_of_mul_lt_mul_right _ hpos.le
    rw [mul_right_comm,he,← pow_add,show m-j+1+j = m+1 by have := hle m hm;omega]
    exact ht

lemma low_width {i : ℕ} (hp : 2 < p) :
    SunNewton.width p i + (if i = 0 then 1 else 0) = p^i*(p-1) := by
  by_cases hi : i = 0
  · subst i;simp [SunNewton.width];omega
  · simp [SunNewton.width,hi]

lemma low_count (hp : 2 < p) (hs : 0 ∈ s) :
    (∑ i ∈ s, SunNewton.width p i) + 1 = (∑ i ∈ s, p^i)*(p-1) := by
  rw [sum_mul]
  simp_rw [← low_width hp]
  simp [sum_add_distrib,hs]

lemma low_digits (hp : 2 < p) (hs : 0 ∈ s)
    (he : b = ∑ i ∈ s, SunNewton.width p i) (h : ∃ j ∈ s, 0 < j) :
    ∃ m : ℕ, p^m*(p-1) ≤ b ∧ b < p^(m+1) := by
  let m := s.max' ⟨0,hs⟩
  have hm : m ∈ s := max'_mem _ _
  obtain ⟨j,hj,hj'⟩ := h
  have hm0 : m ≠ 0 := (hj'.trans_le (le_max' s j hj)).ne'
  have hsub : s ⊆ range (m+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' s i hi))
  refine ⟨m,?_,?_⟩
  · rw [he,← show SunNewton.width p m = p^m*(p-1) by simp [SunNewton.width,hm0]]
    exact single_le_sum (f := SunNewton.width p) (fun _ _ => by omega) hm
  · have hu := Nat.mul_le_mul_right (p-1)
      (sum_le_sum_of_subset_of_nonneg (f := fun i => p^i) hsub (fun _ _ _ => by omega))
    rw [geom_sum_mul_of_one_le (by omega : 1 ≤ p),← low_count hp hs,← he] at hu
    omega

lemma digit_conflict (hp : 2 < p) (hlo : ∃ m : ℕ, p^m*(p-1) ≤ b ∧ b < p^(m+1))
    (hup : ∃ r : ℕ, p^r ≤ b ∧ b*(p-1) < p^(r+1)) : False := by
  obtain ⟨m,hm,hm'⟩ := hlo
  obtain ⟨r,hr,hr'⟩ := hup
  have hle : r ≤ m := by
    by_contra! h
    exact (Nat.pow_le_pow_right (by omega : 0 < p) (show m+1 ≤ r by omega)).not_gt (hr.trans_lt hm')
  have hx : p ≤ (p-1)*(p-1) := by nlinarith [show p-1+1=p by omega]
  have ht := Nat.mul_le_mul_right (p-1) hm
  rw [mul_assoc] at ht
  have hu := (Nat.mul_le_mul_left (p^m) hx).trans ht
  rw [← pow_succ] at hu
  exact (Nat.pow_le_pow_right (by omega : 0 < p) (Nat.succ_le_succ hle)).not_gt (hu.trans_lt hr')
end SunShift
namespace SunShift
open Finset SunNewton
variable {p b a c k : ℕ} {s : Finset ℕ}

lemma coprime_width (hp : p.Prime) (h2 : 2 < p) (ha : 0 < a)
    (hbk : b*k+2 = p^a) (j : ℕ) : b.Coprime (p^j*(p-1)) := by
  have hbp : p.Coprime b := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    have ht := dvd_pow_self p ha.ne'
    rw [← hbk] at ht
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) h2
      ((Nat.dvd_add_right (dvd_mul_of_dvd_left hd k)).mp ht))
  refine (hbp.symm.pow_right j).mul_right ?_
  apply Nat.coprime_of_dvd'
  intro q _ hq hq'
  have hd : q ∣ p^a-1 := hq'.trans ⟨_, (geom_sum_mul_of_one_le (by omega : 1 ≤ p) a).symm.trans (mul_comm ..)⟩
  rw [← hbk,show b*k+2-1 = b*k+1 by omega] at hd
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hq k)).mp hd

lemma other_fiber (hp : p.Prime) (h2 : 2 < p) (ha : 0 < a)
    (hbk : b*k+2 = p^a) (hs : s.Nonempty) (hs0 : 0 ∉ s)
    (hd : ∀ i ∈ s, c ∣ width p i)
    (he : b*c = ∑ i ∈ s, width p i) :
    ∃ r : ℕ, p^r ≤ b ∧ b*(p-1) < p^(r+1) := by
  let j := s.min' hs
  have hj : j ∈ s := min'_mem _ _
  have hl : ∀ i ∈ s, j ≤ i := fun i hi => min'_le _ i hi
  have hw (i : ℕ) (hi : i ∈ s) : width p i = p^i*(p-1) := by
    exact if_neg (by rintro rfl;contradiction)
  have hc : c = p^j*(p-1) := by
    apply Nat.dvd_antisymm ((hw _ hj) ▸ hd j hj)
    apply (coprime_width hp h2 ha hbk j).symm.dvd_of_dvd_mul_left
    rw [he]
    apply dvd_sum
    intro i hi
    rw [hw i hi]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow p (hl i hi)) _
  apply upper_digits h2 hs hj hl
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < p-1)
  rw [mul_assoc,← hc,he,sum_mul]
  exact sum_congr rfl hw

lemma central_fiber (hp : p.Prime) (h2 : 2 < p) (hs : 0 ∈ s)
    (hd : ∀ i ∈ s, c ∣ width p i)
    (he : b*c = ∑ i ∈ s, width p i) :
    b ≤ p-2 ∨ (c = 1 ∧ ∃ m : ℕ, p^m*(p-1) ≤ b ∧ b < p^(m+1)) := by
  by_cases h : ∃ j ∈ s, 0 < j
  · right
    obtain ⟨j,hj,hj'⟩ := h
    have hc0 : c ∣ p-2 := hd 0 hs
    have hcj := hd j hj
    rw [width,if_neg hj'.ne'] at hcj
    have hcp : p.Coprime (p-2) := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hcp' : (p-2).Coprime (p-1) := by
      rw [show p-1=p-2+1 by omega,Nat.coprime_self_add_right]
      exact Nat.coprime_one_right _
    have hc := Nat.eq_one_of_dvd_coprimes ((hcp.symm.pow_right j).mul_right hcp') hc0 hcj
    rw [hc,mul_one] at he
    exact ⟨hc,low_digits h2 hs he ⟨j,hj,hj'⟩⟩
  · left
    have h0 : s = {0} := by
      ext i
      simp only [mem_singleton]
      exact ⟨fun hi => by by_contra hn;exact h ⟨i,hi,by omega⟩,by rintro rfl;exact hs⟩
    rw [h0,sum_singleton] at he
    exact Nat.le_of_dvd (by omega : 0 < p-2) ⟨c,he.symm⟩
end SunShift
namespace SunShift
open Finset MulAction SunPartitions SunNewton SunIndex
open scoped Classical Pointwise
variable {A G ι : Type} [Group G] [MulAction G A] [Fintype A] {p a b : ℕ}

lemma width_sum (hp : 2 < p) (ha : 0 < a) :
    (∑ i ∈ range a, width p i) + 2 = p^a := by
  have h := low_count hp (mem_range.mpr ha)
  rw [geom_sum_mul_of_one_le (by omega : 1 ≤ p)] at h
  omega

lemma fiber_count (hp : 2 < p) (ha : 0 < a) (hc : Fintype.card A + 2 = p^a)
    (x : ℕ → A) (hx : ∀ i < a, (orbit G (x i)).ncard = width p i)
    (f : A → ι) (hf : ∀ (g : G) (i : A), f (g • i) = f i) (y : ι) :
    {i | f i = y}.ncard = ∑ j ∈ (range a).filter (fun j => f (x j) = y), width p j := by
  let L (i : ℕ) := (orbit G (x i)).toFinset
  have hL (i : ℕ) (hi : i < a) : (L i).card = width p i := by
    unfold L
    rw [← Set.ncard_eq_toFinset_card',hx i hi]
  have hdis (s : Finset ℕ) (hs : s ⊆ range a) : (↑s : Set ℕ).PairwiseDisjoint L := by
    intro i hi j hj hij
    have hi' := mem_range.mp (hs hi)
    have hj' := mem_range.mp (hs hj)
    have hne : Disjoint (orbit G (x i)) (orbit G (x j)) := by
      apply (orbit.eq_or_disjoint _ _).resolve_left
      intro he
      have hw := hx i hi'
      rw [he,hx _ hj'] at hw
      rcases lt_or_gt_of_ne hij with hl|hl
      · exact (width_strict (by omega : 2 < p) hl).ne hw.symm
      · exact (width_strict (by omega : 2 < p) hl).ne hw
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    exact Set.disjoint_left.mp hne (Set.mem_toFinset.mp hk) (Set.mem_toFinset.mp hk')
  have hcnt (s : Finset ℕ) (hs : s ⊆ range a) :
      (s.biUnion L).card = ∑ i ∈ s, width p i := by
    rw [card_biUnion (hdis _ hs)]
    exact sum_congr rfl fun i hi => hL i (mem_range.mp (hs hi))
  have hall : (range a).biUnion L = univ := by
    rw [← card_eq_iff_eq_univ,hcnt _ (Subset.refl _)]
    exact Nat.add_right_cancel ((width_sum hp ha).trans hc.symm)
  have hf' (j : ℕ) (i : A) (hi : i ∈ L j) : f i = f (x j) := by
    obtain ⟨g,rfl⟩ := Set.mem_toFinset.mp hi
    exact hf _ _
  let s := (range a).filter (fun j => f (x j) = y)
  rw [Set.ncard_eq_toFinset_card',← hcnt s (filter_subset _ _)]
  congr 1
  ext i
  rw [Set.mem_toFinset,Set.mem_ofPred,mem_biUnion]
  constructor
  · intro he
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp (show i ∈ (range a).biUnion L by rw [hall]; simp)
    exact ⟨j,mem_filter.mpr ⟨hj,(hf' j i hij).symm.trans he⟩,hij⟩
  · rintro ⟨j,hj,hi⟩
    exact (hf' j i hi).trans (mem_filter.mp hj).2
end SunShift
namespace SunShift
open Finset MulAction SunPartitions SunNewton SunIndex
open scoped Classical Pointwise
variable {A G ι : Type} [Group G] [MulAction G A] [Fintype A] {p a b k : ℕ}

lemma impossible_fibers (hp : p.Prime) (h2 : 2 < p) (ha : 1 < a)
    (hb : 1 < b) (hk : 1 < k) (hbk : b*k+2 = p^a) (F : ℕ → ι) (D : ι → ℕ)
    (hd : ∀ i < a, D (F i) ∣ width p i)
    (he : ∀ i, b*D (F i) = ∑ j ∈ (range a).filter (fun j => F j = F i), width p j) :
    False := by
  let S (i : ℕ) := (range a).filter (fun j => F j = F i)
  have h0 : 0 ∈ S 0 := mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩
  have hd' (i : ℕ) : ∀ j ∈ S i, D (F i) ∣ width p j := by
    intro j hj
    obtain ⟨hj,hji⟩ := mem_filter.mp hj
    rw [← hji]
    exact hd j (mem_range.mp hj)
  have hc := central_fiber hp h2 h0 (hd' 0) (he 0)
  by_cases h : ∀ j < a, F j = F 0
  · have hs : S 0 = range a := filter_true_of_mem (fun j hj => h _ (mem_range.mp hj))
    have hl : b*D (F 0) = ∑ j ∈ S 0, width p j := he 0
    rw [hs] at hl
    have hh := width_sum h2 (by omega : 0 < a)
    rw [← hl] at hh
    have hk' : D (F 0) = k := Nat.eq_of_mul_eq_mul_left (by omega) (by omega : b*D (F 0) = b*k)
    have h1 := hd 1 ha
    rw [h 1 ha,hk',width,if_neg (by decide : 1 ≠ 0)] at h1
    have hcp := coprime_width hp h2 (by omega : 0 < a)
      (show k*b+2 = p^a by rw [mul_comm,hbk]) 1
    have hk1 := Nat.eq_one_of_dvd_coprimes hcp (dvd_refl k) h1
    omega
  · push Not at h
    obtain ⟨j,hj,hj'⟩ := h
    have hsj : (S j).Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,rfl⟩⟩
    have hs0 : 0 ∉ S j := fun hs => hj' (mem_filter.mp hs).2.symm
    have hu := other_fiber hp h2 (by omega : 0 < a) hbk hsj hs0 (hd' j) (he j)
    rcases hc with hc|⟨_,hc⟩
    · obtain ⟨r,hr,hr'⟩ := hu
      by_cases hz : r = 0
      · subst r
        rw [zero_add,pow_one] at hr'
        have := Nat.mul_le_mul_right (p-1) (show 2 ≤ b by omega)
        omega
      · have := Nat.le_self_pow hz p
        omega
    · exact digit_conflict h2 hc hu

lemma no_blocks [IsPretransitive G A] (I : Subgroup G)
    (hp : p.Prime) (h2 : 2 < p) (ha : 1 < a) (hc : Fintype.card A + 2 = p^a)
    (hl : ∀ j < a, ∃ i : A, (orbit I i).ncard = width p j)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) (hk : 1 < k)
    (hbk : B.ncard*k = Fintype.card A) : False := by
  obtain ⟨z,hz⟩ := (Set.ncard_pos (Set.toFinite B)).mp (by omega)
  obtain ⟨f,hf,_,hfD,hfC⟩ := labels I hB hz
  let x (i : ℕ) := if h : i < a then (hl i h).choose else z
  have hx (i : ℕ) (hi : i < a) : (orbit I (x i)).ncard = width p i := by
    rw [show x i = _ from dif_pos hi]
    exact (hl i hi).choose_spec
  apply impossible_fibers hp h2 ha hb hk (hbk ▸ hc : B.ncard*k + 2 = p^a) (fun i => f (x i)) Set.ncard
  · intro i hi
    rw [← hx i hi]
    exact hfD _
  · intro i
    exact (hfC _).symm.trans (fiber_count h2 (by omega : 0 < a) hc x hx f hf _)
end SunShift
namespace SunShift
open SunNewton NumberField Polynomial MulAction OeisA217785 SunFamilies
open scoped Classical Pointwise

set_option maxHeartbeats 1000000 in
theorem shift_primitive {p n a : ℕ} (hp : p.Prime) (h2 : 2 < p) (ha : 1 < a)
    (he : n+2 = p^a) (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    Primitive n := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  by_contra h
  let G := (toPermHom f.Gal A).range
  have ht : IsPretransitive G A := SunBlocks.gal_transitive f hi
  have hn : ∃ B : Set A, IsBlock G B ∧ ¬ IsTrivialBlock B := by
    by_contra! he
    exact h { toIsPretransitive := ht, isTrivialBlock_of_isBlock := fun {B} => he B }
  obtain ⟨B,hB,hnt⟩ := hn
  let L := f.SplittingField
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hi.separable
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  have hnat : Nat.card A = n := Nat.card_eq_fintype_card.trans hc
  have hfull : IsPretransitive Gal(L/ℚ) A := by
    constructor
    intro a b
    obtain ⟨g,hg⟩ := ht.exists_smul_eq a b
    obtain ⟨σ,hσ⟩ := g.prop
    exact ⟨σ,show (toPermHom f.Gal A σ) a = b by rw [hσ]; exact hg⟩
  have hblock : IsBlock Gal(L/ℚ) B := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    intro σ
    exact hB.smul_eq_or_disjoint ⟨_,σ,rfl⟩
  have hb : 1 < B.ncard := by
    by_contra! h'
    exact hnt (Or.inl (Set.ncard_le_one_iff_subsingleton.mp h'))
  obtain ⟨k,hk⟩ := hB.ncard_dvd_card ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
  have hk' : 1 < k := by
    by_contra! he
    exact hnt (Or.inr (hB.eq_univ_of_card_lt (by
      rw [hk]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))))
  have hbk := hk.symm.trans hnat
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he',hr,_,ho⟩ := SunBlocks.reciprocal_data n
  let I := Q.inertia Gal(L/ℚ)
  have hne (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have hl (j : ℕ) (hj : j < a) : ∃ i : A, (orbit I i).ncard = width p j := by
    obtain ⟨i,hi,_⟩ := level_orbit h2 (final_level hp (by omega) he) hc x hx hne he' hr hj Q
    exact ⟨i,hi⟩
  exact no_blocks I hp h2 ha (by rw [hc,he]) hl hblock hb hk' (hbk.trans hc.symm)
end SunShift
namespace SunShift
variable {p a : ℕ}
end SunShift
namespace SunFrob
open NumberField MulAction Polynomial OeisA217785 SunNewton Finset Equiv
open SunBasic
open scoped Classical
variable {n p : ℕ} {A R K : Type} [CommRing R] [IsDomain R] [Field K]

lemma different (f : R →+* K) (x : A → R) (hx : Function.Injective x)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R))
    (hN : ((n+1 : ℕ) : K) ≠ 0) (hM : ((n+2 : ℕ) : K) ≠ 0)
    (hu : ∀ i, f (x i) ≠ 1) : Function.Injective (fun i => f (x i)) := by
  intro i j hij
  change f (x i) = f (x j) at hij
  by_contra h
  have hs : (∑ k ∈ range (n+2), x i^k * x j^(n+2-1-k)) = ((n+2 : ℕ) : R) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hx.ne h))
    rw [geom_sum₂_mul,hr,hr]
    push_cast;ring
  have ht := congrArg f hs
  simp only [map_sum,map_mul,map_pow,← hij,map_natCast,geom_sum₂_self] at ht
  have ht' : f (x i)^(n+1) = 1 := by
    apply mul_left_cancel₀ hM
    rwa [mul_one]
  have hv := congrArg f (hr i)
  rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,pow_succ,ht'] at hv
  apply hu i
  apply mul_left_cancel₀ hN
  linear_combination -hv

set_option maxHeartbeats 800000 in
theorem lift (hp : p.Prime) (hpN : ¬p ∣ n+1) (hpM : ¬p ∣ n+2) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Fintype.card A = n ∧
    ∃ (σ : Perm A), σ ∈ (toPermHom f.Gal A).range ∧
    ∃ (K : Type) (_ : Field K) (_ : CharP K p) (r : A → K),
      Function.Injective r ∧ (∀ i, r i ≠ 1) ∧
      (∀ i, r i ^ (n+2) = ((n+2 : ℕ) : K)*r i - ((n+1 : ℕ) : K)) ∧
      ∀ d i, r ((σ^d) i) = r i ^ (p^d) := by
  intro f A
  let L := f.SplittingField
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact p.Prime := ⟨hp⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let q := Ideal.Quotient.mk Q
  have hpf : (p : K) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hpf
  have hN : ((n+1 : ℕ) : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p _).mp hpN
  have hM : ((n+2 : ℕ) : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p _).mp hpM
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  let r (i : A) := q (x i)
  have hu (i : A) : r i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-r i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    have h := congrArg q ho
    simp only [map_mul,map_prod,map_sub,map_one,map_natCast] at h
    rw [ht,mul_zero] at h
    exact mul_ne_zero hN hM h.symm
  obtain ⟨τ,hτ⟩ := SunFrobBlocks.lift_frob (p := p) Q
  let σ : Perm A := toPermHom f.Gal A τ
  refine ⟨hc,σ,⟨τ,rfl⟩,K,inferInstance,inferInstance,r,different q x hx hr hN hM hu,hu,?_,?_⟩
  · intro i
    have h := congrArg q (hr i)
    rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,← Nat.cast_succ] at h
    exact h
  · intro d i
    induction d with
    | zero => simp
    | succ d ih =>
      have h (j : A) : r (σ j) = r j ^ p := by
        change q (x (τ • j)) = _
        rw [he]; exact hτ _
      rw [pow_succ',Perm.mul_apply,h,ih,← pow_mul,pow_succ]
end SunFrob
namespace SunFrob
open Equiv Equiv.Perm Finset Polynomial OeisA217785 MulAction SunFamilies
open scoped Classical

lemma six_root {K : Type} [Field K] [CharP K 3] (x : K)
    (hx : x ≠ 1) (he : x^8 = ((8 : ℕ) : K)*x - ((7 : ℕ) : K)) :
    x^9 ≠ x ∧ x^27 ≠ x := by
  have h3 : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have hf : x^8 + x + 1 = 0 := by
    norm_num at he
    linear_combination he + (3*x-2)*h3
  have hn : x ≠ 0 := by rintro rfl;simp at hf
  constructor
  · intro h
    have h₁ : x^8 = 1 := mul_right_cancel₀ hn (by rw [← pow_succ,one_mul,h])
    apply hx
    linear_combination hf - h₁ - h3
  · intro h
    have h₁ : x^26 = 1 := mul_right_cancel₀ hn (by rw [← pow_succ,one_mul,h])
    have ht : x^5+x^2+1 = 0 := by
      have h₂ : x^8 = -(x+1) := by linear_combination hf
      rw [show 26 = 8*3+2 by decide,pow_add,pow_mul,h₂,neg_pow,add_pow_char,one_pow] at h₁
      linear_combination -h₁
    apply hx
    linear_combination (x^2+x-1)*hf + (-x^5-x^4+x^3+x^2+x)*ht - (x^3+x^2)*h3

lemma six_perm {A : Type} [Fintype A] (hc : Fintype.card A = 6) (σ : Perm A)
    (h : ∀ i, (σ^2) i ≠ i ∧ (σ^3) i ≠ i) :
    σ.IsCycleOn (univ : Finset A) := by
  have hf (i : A) : σ i ≠ i := fun e => (h i).1 (pow_apply_eq_self_of_apply_eq_self e 2)
  have hmem (i : A) : i ∈ (σ.cycleOf i).support :=
    (mem_support_cycleOf_iff' (hf i)).mpr (SameCycle.refl _ _)
  have hl (i : A) : 4 ≤ (σ.cycleOf i).support.card := by
    have hv := (σ.isCycleOn_support_cycleOf i).pow_card_apply (hmem i)
    have hh := card_pos.mpr (show (σ.cycleOf i).support.Nonempty from ⟨_,hmem i⟩)
    by_contra! ht
    interval_cases hn : (σ.cycleOf i).support.card
    · exact hf i (by simpa [hn] using hv)
    · exact (h i).1 (by simpa [hn] using hv)
    · exact (h i).2 (by simpa [hn] using hv)
  refine ⟨by simp,fun i _ j _ => ?_⟩
  have ha := card_union_add_card_inter (σ.cycleOf i).support (σ.cycleOf j).support
  have hb := card_le_univ ((σ.cycleOf i).support ∪ (σ.cycleOf j).support)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((σ.cycleOf i).support ∩ (σ.cycleOf j).support).card
    by have := hl i;have := hl j;omega)
  exact ((mem_support_cycleOf_iff' (hf i)).mp (mem_inter.mp hk).1).trans
    ((mem_support_cycleOf_iff' (hf j)).mp (mem_inter.mp hk).2).symm

theorem six : Cycle 6 := by
  obtain ⟨hc,σ,hσ,K,hK,hpK,x,_,hu,hx,hf⟩ := lift (n := 6) (p := 3) (by decide) (by decide) (by decide)
  apply SunCycles.lift_cycle hσ
  apply six_perm hc
  intro i
  obtain ⟨h2,h3⟩ := six_root (x i) (hu i) (hx i)
  constructor
  · intro h;exact h2 ((hf 2 i).symm.trans (congrArg x h))
  · intro h;exact h3 ((hf 3 i).symm.trans (congrArg x h))
end SunFrob
namespace SunShift
open Polynomial OeisA217785 SunFamilies
open SunEarlier
variable {p n a : ℕ}
end SunShift
namespace SunWindow
open Polynomial OeisA217785 SunResultantProof

lemma radial (t : ℝ) (ht : 0 ≤ t) (z : ℂ) (hz : ‖z‖ < 1) :
    t * ‖1-z‖ < ‖(t:ℂ)+1 - (t:ℂ)*z‖ := by
  have h : z.re < 1 := (Complex.re_le_norm z).trans_lt hz
  suffices (t * ‖1-z‖)^2 < ‖(t:ℂ)+1 - (t:ℂ)*z‖^2 by
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this
  rw [mul_pow,Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  nlinarith [mul_nonneg ht (sub_nonneg.mpr h.le)]

lemma root {n : ℕ} (z : ℂ) (hz : aeval z (polyS n) = 0) :
    ((n:ℝ)+1) * ‖1-z‖ * ‖z‖^(n+1) < 1 := by
  have hz' : aeval z ((polyS n).map (Int.castRingHom ℚ)) = 0 := by
    rw [aeval_def,eval₂_map,show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ by ext;simp]
    exact hz
  have he := SunBlocks.reciprocal_eq z hz'
  have hz0 : z ≠ 0 := by
    intro h
    rw [h,inv_zero,zero_pow (by omega : n+2 ≠ 0),mul_zero,zero_sub] at he
    exact (Nat.cast_ne_zero.mpr (by omega : n+1 ≠ 0)) (neg_eq_zero.mp he.symm)
  have h1 : (1 : ℂ) = ((n:ℂ)+1+1 - ((n:ℂ)+1)*z)*z^(n+1) := by
    push_cast at he
    rw [inv_pow] at he
    field_simp at he
    apply mul_left_cancel₀ hz0
    linear_combination he
  have h := congrArg norm h1
  rw [norm_one,norm_mul,norm_pow] at h
  apply lt_of_lt_of_eq _ h.symm
  apply mul_lt_mul_of_pos_right _ (pow_pos (norm_pos_iff.mpr hz0) _)
  simpa using radial ((n:ℝ)+1) (by positivity) z (root_norm_lt_one n z hz)

lemma product {n : ℕ} (s : Multiset ℂ) (hs : s ≠ 0)
    (h : ∀ z ∈ s, aeval z (polyS n) = 0) :
    ((n:ℝ)+1)^s.card * ‖(s.map (1 - ·)).prod‖ * ‖s.prod‖^(n+1) < 1 := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons z t ih =>
    have hz := root z (h z (Multiset.mem_cons_self _ _))
    have ht : ((n:ℝ)+1)^t.card * ‖(t.map (1 - ·)).prod‖ * ‖t.prod‖^(n+1) ≤ 1 := by
      by_cases h0 : t = 0
      · simp [h0]
      exact (ih h0 (fun x hx => h x (Multiset.mem_cons_of_mem hx))).le
    rw [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
      norm_mul,norm_mul,mul_pow ‖z‖,pow_succ _ t.card]
    have hu := mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ ((n:ℝ)+1) * ‖1-z‖ * ‖z‖^(n+1))
    rw [mul_one] at hu
    exact lt_of_eq_of_lt (by ring) (hu.trans_lt hz)
end SunWindow
namespace SunWindow
open Polynomial OeisA217785 SunResultantProof

theorem value {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n)
    (hd : 0 < a.natDegree) :
    (n+1)^a.natDegree * (a.eval 1).natAbs < a.leadingCoeff.natAbs^(n+2) := by
  obtain ⟨b,hb⟩ := ha
  have hc0 : (polyS n).coeff 0 = 1 := by simp [polyS, finsetSum_coeff,coeff_X_pow]
  have hunit : IsUnit (a.coeff 0) := isUnit_of_dvd_one ⟨b.coeff 0, by simpa [hb, coeff_mul] using hc0.symm⟩
  let j := Int.castRingHom ℂ
  let A := a.map j
  have hsplit : A.Splits := IsAlgClosed.splits _
  have had : A.natDegree = a.natDegree := natDegree_map_eq_of_injective Int.cast_injective a
  have hsmall : ((n:ℝ)+1)^a.natDegree * ‖(A.roots.map (1 - ·)).prod‖ * ‖A.roots.prod‖^(n+1) < 1 := by
    rw [← had,hsplit.natDegree_eq_card_roots]
    apply product
    · intro hz
      rw [← had,hsplit.natDegree_eq_card_roots,hz,Multiset.card_zero] at hd
      omega
    intro z hz
    rw [hb,map_mul]
    have he := (mem_roots'.mp hz).2
    have hev : aeval z a = 0 := by simpa [A,j,IsRoot.def,eval_map,aeval_def] using he
    simp [hev]
  have habs : ‖j (a.coeff 0)‖ = 1 := by
    rcases Int.isUnit_iff.mp hunit with h | h <;> simp [j,h]
  have he := congrArg norm hsplit.coeff_zero_eq_leadingCoeff_mul_prod_roots
  have hlead : A.leadingCoeff = j a.leadingCoeff := leadingCoeff_map_of_injective Int.cast_injective a
  have hc : A.coeff 0 = j (a.coeff 0) := coeff_map ..
  rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,hlead,hc,habs] at he
  have hl : ‖j a.leadingCoeff‖ = (a.leadingCoeff.natAbs : ℝ) := by
    simp [j,Complex.norm_intCast]
  have hp : 0 < ‖j a.leadingCoeff‖ := by
    apply norm_pos_iff.mpr
    intro hz
    rw [hz,norm_zero,zero_mul] at he
    norm_num at he
  have hv : ((a.eval 1).natAbs : ℝ) = ‖j a.leadingCoeff‖ * ‖(A.roots.map (1 - ·)).prod‖ := by
    have ht := congrArg norm (hsplit.eval_eq_prod_roots 1)
    have hv : A.eval 1 = j (a.eval 1) := by simp [A,j,eval_map]
    rw [hv,norm_mul,hlead] at ht
    simpa [j,Complex.norm_intCast] using ht
  have hr : ((n:ℝ)+1)^a.natDegree * ((a.eval 1).natAbs : ℝ) < (a.leadingCoeff.natAbs : ℝ)^(n+2) := by
    rw [hv,← hl,pow_succ]
    have ht := mul_lt_mul_of_pos_right hsmall (mul_pos (pow_pos hp (n+1)) hp)
    rw [one_mul] at ht
    refine lt_of_eq_of_lt ?_ ht
    have ht1 : ‖A.roots.prod‖^(n+1)*‖j a.leadingCoeff‖^(n+1) = 1 := by
      rw [← mul_pow,mul_comm,← he,one_pow]
    conv_lhs => rw [← mul_one (((n:ℝ)+1)^a.natDegree * _)];rhs;rw [← ht1]
    ring
  exact_mod_cast hr

lemma lower {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n) (hd : 0 < a.natDegree) :
    (n+1)^a.natDegree < a.leadingCoeff.natAbs^(n+2) := by
  have h : a.eval 1 ≠ 0 := by
    intro h0
    have hz : aeval (1:ℂ) (polyS n) = 0 := by
      obtain ⟨b,hb⟩ := ha
      have hv : aeval (1:ℂ) a = 0 := by
        have hh := congrArg (Int.castRingHom ℂ) h0
        simpa [aeval_def,← eval_map,eval_map_apply] using hh
      rw [hb,map_mul,hv,zero_mul]
    simpa using root_norm_lt_one n 1 hz
  exact (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr h)).trans_lt (value ha hd)
end SunWindow
namespace SunWindow
open Polynomial NumberField OeisA217785 SunNewton
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {p : ℕ} [Fact p.Prime]
    {Q : Ideal (𝓞 L)} [Q.LiesOver (Ideal.span {(p : ℤ)})]

omit [Fact p.Prime] in
lemma misses (a : ℤ[X]) (hl : ¬ p ∣ a.leadingCoeff.natAbs)
    (z : L) (hz : z ≠ 0) (ha : aeval z (a.map (Int.castRingHom ℚ)) = 0)
    (x : 𝓞 L) (hx : (x : L) = z⁻¹) : x ∉ Q := by
  have ha' : eval₂ (Int.castRingHom L) z a = 0 := by
    rwa [aeval_def,eval₂_map,show (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L by ext;simp] at ha
  let : Invertible z := invertibleOfNonzero hz
  have hv := (eval₂_reverse_eq_zero_iff _ _ _).mpr ha'
  rw [invOf_eq_inv,← hx] at hv
  have hr : aeval x a.reverse = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_zero,aeval_def,hom_eval₂]
    rw [show (algebraMap (𝓞 L) L).comp (algebraMap ℤ (𝓞 L)) = Int.castRingHom L by ext;simp]
    exact hv
  intro hq
  have ht := congrArg (Ideal.Quotient.mk Q) hr
  rw [map_zero,aeval_def,hom_eval₂,Ideal.Quotient.eq_zero_iff_mem.mpr hq,eval₂_at_zero,
    coeff_zero_reverse,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem] at ht
  apply hl
  apply (under_nat (p := p) Q).mp
  rcases Int.natAbs_eq a.leadingCoeff with h|h
  · rw [h] at ht
    simpa using ht
  · rw [h] at ht
    simpa using ht
end SunWindow
namespace SunWindow
open Polynomial OeisA217785 SunNewton NumberField MulAction SunBlocks
open scoped Classical
open SunBasic

lemma divisor_set {f g : ℚ[X]} (hs : f.Separable) (hdv : g ∣ f) :
    let L := f.SplittingField
    let A := f.rootSet L
    ∃ S : Finset A, S.card = g.natDegree ∧
      (∀ i ∈ S, aeval i.val g = 0) ∧
      (∀ (σ : Gal(L/ℚ)) (i : A), σ • i ∈ S ↔ i ∈ S) := by
  intro L A
  have hf := hs.ne_zero
  have hg := hs.of_dvd hdv
  have hsp : (g.map (algebraMap ℚ L)).Splits :=
    (SplittingField.splits f).of_dvd (Polynomial.map_ne_zero hf) (Polynomial.map_dvd _ hdv)

  let S := Finset.univ.filter (fun i : A => i.val ∈ g.rootSet L)
  have hs' (i : A) : i ∈ S ↔ i.val ∈ g.rootSet L := by simp [S]
  have heq : S.card = g.natDegree := by
    let e : ↑S → g.rootSet L := fun i => ⟨i.val.val,(hs' _).mp i.prop⟩
    have hinj : Function.Injective e := fun i j h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : g.rootSet L => z.val) h))
    have hsur : Function.Surjective e := by
      intro z
      let u : A := ⟨z.val,mem_rootSet.mpr ⟨hf,by
        obtain ⟨q,hq⟩ := hdv
        exact (congrArg (aeval z.val) hq).trans (by rw [map_mul,(mem_rootSet.mp z.prop).2,zero_mul])⟩⟩
      exact ⟨⟨u,(hs' u).mpr z.prop⟩,rfl⟩
    have hh := Fintype.card_congr (Equiv.ofBijective e ⟨hinj,hsur⟩)
    rwa [Fintype.card_coe,card_rootSet_eq_natDegree hg hsp] at hh
  refine ⟨S,heq,fun i hi => (mem_rootSet.mp ((hs' i).mp hi)).2,?_⟩
  intro σ i
  rw [hs',hs',mem_rootSet,mem_rootSet]
  change (_ ∧ aeval (σ i.val) g = 0) ↔ _
  rw [aeval_algHom_apply,← map_zero σ,σ.injective.eq_iff,map_zero]

lemma reciprocal_identified (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let L := f.SplittingField
    let A := f.rootSet L
    ∃ x : A → 𝓞 L, Function.Injective x ∧ (∀ i, (x i : L) = i.val⁻¹) ∧
      (∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i) ∧
      (∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) ∧
      2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) := by
  classical
  intro f L A
  have he (i : A) := reciprocal_eq (n := n) i.val (mem_rootSet.mp i.prop).2
  let x (i : A) : 𝓞 L := ⟨i.val⁻¹, integral_recip _ (Nat.succ_pos n) (he i)⟩
  refine ⟨x,fun i j h => Subtype.ext (inv_injective (congrArg Subtype.val h)),fun _ => rfl,?_,?_,?_⟩
  · intro σ i
    apply Subtype.ext
    change (σ i.val)⁻¹ = σ i.val⁻¹
    exact (map_inv₀ σ i.val).symm
  · intro i
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one]
    exact he i
  · apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_mul,map_ofNat,map_prod,map_mul,map_natCast,map_natCast]
    simp only [map_sub,map_one]
    change 2 * (∏ i : A, (1 - i.val⁻¹)) = _
    rw [SunTame.translated_product n (SplittingField.splits f)]
    push_cast
    ring
end SunWindow
namespace SunWindow
open SunNewton NumberField MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {p n : ℕ} [Fact p.Prime]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]

lemma count_units (hp : p.Prime) (hp2 : 2 < p) (hN : p ∣ n+1 ∨ p ∣ n+2)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (S : Set A) (hs : ∀ (σ : Gal(L/ℚ)) (i : A), σ • i ∈ S ↔ i ∈ S)
    (hz : ∀ i ∈ S, x i ∉ Q) :
    p ∣ S.ncard ∨ p ∣ S.ncard+2 := by
  let I := Q.inertia Gal(L/ℚ)
  let a := ((n+2)*(n+2-1)).factorization p
  have ha : ((n+2)*(n+2-1)).factorization p = a := rfl
  have ha' : 1 ≤ a := by
    unfold a
    rw [show n+2-1 = n+1 by omega,← hp.dvd_iff_one_le_factorization (by positivity)]
    exact hp.dvd_mul.mpr hN.symm
  obtain ⟨b,hb,hb'⟩ := level_orbit hp2 ha hc x hx hu he hr (show 0 < a from ha') Q
  have ho (i : A) (hi : i ∉ orbit I b) (hi' : i ∈ S) : p ∣ (orbit I i).ncard := by
    by_cases h : 1-x i ∈ Q
    · have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
      obtain ⟨r,hr',hv⟩ := root_order hp2 ha rfl (hr i) hw (hw.pos.mpr h)
      have h0 : r ≠ 0 := by rintro rfl; exact hi ((hb' i).mpr hv)
      obtain ⟨j,hj,hj'⟩ := level_orbit hp2 ha hc x hx hu he hr hr' Q
      have hij : orbit I i = orbit I j := orbit_eq_iff.mpr ((hj' i).mpr hv)
      rw [hij,hj,width,if_neg h0]
      exact dvd_mul_of_dvd_left (dvd_pow_self p h0) _
    · exact away hN x he hr i (hz i hi') h
  by_cases h : b ∈ S
  · right
    have hsub : orbit I b ⊆ S := by
      rintro _ ⟨σ,rfl⟩
      exact (hs σ.val b).mpr h
    have hd : p ∣ (S \ orbit I b).ncard := by
      apply SunDeep.count (G := I) _ _ (fun i hi => ho i hi.2 hi.1)
      intro σ i
      have h' : σ • i ∈ orbit I b ↔ i ∈ orbit I b := by
        rw [← orbit_eq_iff,orbit_smul,orbit_eq_iff]
      simp only [Set.mem_sdiff,h',show σ • i ∈ S ↔ i ∈ S from hs σ.val i]
    rw [← Set.ncard_sdiff_add_ncard_of_subset hsub,hb,show width p 0 = p-2 from rfl,
      add_assoc,Nat.sub_add_cancel (by omega : 2 ≤ p)]
    exact dvd_add hd (dvd_refl _)
  · left
    apply SunDeep.count (G := I) S (fun σ i => hs σ.val i)
    intro i hi
    apply ho i _ hi
    rintro ⟨σ,rfl⟩
    exact h ((hs σ.val b).mp hi)
end SunWindow
namespace SunWindow
open SunNewton NumberField MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {p n : ℕ} [Fact p.Prime]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]

lemma count_all (hp : p.Prime) (hN : p ∣ n+1 ∨ p ∣ n+2)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (S : Set A) (hs : ∀ (σ : Gal(L/ℚ)) (i : A), σ • i ∈ S ↔ i ∈ S)
    (hz : ∀ i ∈ S, x i ∉ Q) :
    p ∣ S.ncard ∨ p ∣ S.ncard+2 := by
  by_cases h : 2 < p
  · exact count_units hp h hN Q hc x hx hu he hr S hs hz
  have hp2 := hp.two_le
  let a := ((n+2)*(n+2-1)).factorization p
  have ha : ((n+2)*(n+2-1)).factorization p = a := rfl
  have ha' : 1 ≤ a := by
    unfold a
    rw [show n+2-1 = n+1 by omega,← hp.dvd_iff_one_le_factorization (by positivity)]
    exact hp.dvd_mul.mpr hN.symm
  have hrm : 0 < Q.ramificationIdx ℤ :=
    (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  left
  apply SunDeep.count (G := Q.inertia Gal(L/ℚ)) S (fun σ i => hs σ.val i)
  intro i hi
  by_cases hv : 1-x i ∈ Q
  · have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
    have hd := hw.pos.mpr hv
    obtain ⟨r,_,hr'⟩ := SunBinary.root_order ha' hrm hp2 ha rfl (hr i) hw hd
    have ho := orbit_order p Q (fun i => 1-x i) (by
      intro σ j;rw [he,smul_sub,smul_one]) i hw
    rw [← hr'] at ho
    apply dvd_trans _ (Nat.dvd_of_mul_dvd_mul_right hd ho)
    by_cases h0 : r = 0
    · rw [width,if_pos h0,Nat.sub_eq_zero_of_le (by omega)]
      exact dvd_zero _
    rw [width,if_neg h0]
    exact dvd_mul_of_dvd_left (dvd_pow_self p h0) _
  · exact away hN x he hr i (hz i hi) hv
end SunWindow
namespace SunWindow
open Polynomial OeisA217785 SunResultantProof MulAction NumberField
open scoped Classical
open SunBasic

theorem residue {n p : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n)
    (hp : p.Prime) (hN : p ∣ n+1 ∨ p ∣ n+2) (hl : ¬ p ∣ a.leadingCoeff.natAbs) :
    p ∣ a.natDegree ∨ p ∣ a.natDegree+2 := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let L := f.SplittingField
  let A := f.rootSet L
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,hxi,he,hr,ho⟩ := reciprocal_identified n
  have hne (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  obtain ⟨S,hcard,hroot,hstab⟩ := divisor_set hs (Polynomial.map_dvd _ ha)
  rw [natDegree_map_eq_of_injective Int.cast_injective] at hcard
  have hn (i : A) : i.val ≠ 0 := by
    intro h
    have ht := (mem_rootSet.mp i.prop).2
    rw [h,SunTame.series_values n |>.1] at ht
    exact one_ne_zero ht
  have hz (i : A) (hi : i ∈ S) : x i ∉ Q :=
    misses a hl i.val (hn i) (hroot i hi) (x i) (hxi i)
  have ht := count_all hp hN Q hc x hx hne he hr (↑S : Set A) hstab hz
  rwa [Set.ncard_coe_finset,hcard] at ht
end SunWindow
namespace SunWindow
open Polynomial OeisA217785 SunResultantProof
end SunWindow
namespace SunWindow
open Polynomial OeisA217785 SunResultantProof
variable {n A B d e : ℕ}
end SunWindow
namespace SunWindow
open Polynomial OeisA217785 SunResultantProof
variable {n A B d e : ℕ}
end SunWindow
namespace SunTower
open NumberField SunNewton MulAction
open scoped Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

lemma lift_residue (Q : Ideal (𝓞 L)) [Q.IsMaximal] (x : 𝓞 L) :
    ∃ c : 𝓞 L, (∀ σ : Q.inertia Gal(L/ℚ), σ.val • c = c) ∧ x-c ∈ Q := by
  let I := Q.inertia Gal(L/ℚ)
  let M := IntermediateField.fixedField I
  let q := Q.under (𝓞 M)
  let : q.IsMaximal := Ideal.IsMaximal.under _ Q
  let : Field (𝓞 M ⧸ q) := Ideal.Quotient.field _
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field _
  have htop : Q.inertia Gal(L/M) = ⊤ := by
    let e := IntermediateField.subgroupEquivAlgEquiv I
    apply top_unique
    intro g _
    obtain ⟨σ,rfl⟩ := e.surjective g
    intro y
    exact σ.prop y
  have hs : stabilizer Gal(L/M) Q = ⊤ := top_unique
    (htop ▸ (Ideal.inertia_le_stabilizer (M := Gal(L/M)) Q))
  have hc := Ideal.card_stabilizer_eq_card_inertia_mul_finrank q Q (G := Gal(L/M))
  rw [htop,hs,Subgroup.card_top] at hc
  have he : Q.inertiaDeg (𝓞 M) = 1 :=
    (mul_eq_left₀ (Nat.card_pos (α := Gal(L/M))).ne').mp hc.symm
  rw [Ideal.inertiaDeg_eq_of_isMaximal q Q] at he
  obtain ⟨y,hy⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp he).2 (Ideal.Quotient.mk Q x)
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨algebraMap (𝓞 M) (𝓞 L) z,?_,Ideal.Quotient.eq.mp hy.symm⟩
  intro σ
  exact Subtype.ext ((IntermediateField.mem_fixedField_iff I _).mp z.val.prop σ.val σ.prop)
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s d w : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

lemma fixed_dvd (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] {b : 𝓞 L}
    (hb : ∀ σ : Q.inertia Gal(L/ℚ), σ.val • b = b) (hd : Exact Q b d) :
    Q.ramificationIdx ℤ ∣ d := by
  let I := Q.inertia Gal(L/ℚ)
  let M := IntermediateField.fixedField I
  have h : (b : L) ∈ M := by
    apply (IntermediateField.mem_fixedField_iff I _).mpr
    intro σ hσ
    exact congrArg (fun y : 𝓞 L => (y : L)) (hb ⟨σ,hσ⟩)
  let m : M := ⟨b,h⟩
  have hm : IsIntegral ℤ m :=
    (isIntegral_algebraMap_iff (algebraMap M L).injective).mp b.prop
  exact order_fixed p Q ⟨m,hm⟩ d hd

include p in
lemma sub_order {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {C : A} {z : 𝓞 L}
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) C).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs : 0 < s)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • C = C → σ.val • z = z)
    (hd : Exact Q z d) : w ∣ d := by
  let I := Q.inertia Gal(L/ℚ)
  let B := orbit I C
  choose g hg using (show ∀ x : B, ∃ σ : I, σ • C = x.val from fun x => x.prop)
  let b (x : B) := (g x).val • z
  have he (σ : I) (x : B) : σ.val • b x = b (σ • x) := by
    have ht : ((g (σ • x))⁻¹ * (σ*g x)) • C = C := by
      rw [mul_smul,mul_smul,hg]
      exact inv_smul_eq_iff.mpr (hg (σ • x)).symm
    have hu := h _ ht
    rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_eq_iff,Subgroup.coe_mul,mul_smul] at hu
    exact hu
  let : Fintype B := Fintype.ofFinite _
  have hv : ∀ x : B, Exact Q (b x) d := fun x => exact_smul _ hd
  have hb : Exact Q (∏ x, b x) (s*d) := by
    have hcard : Fintype.card B = s := by
      rw [← Nat.card_eq_fintype_card]
      exact hsize
    rw [← hcard,← card_univ,← smul_eq_mul,← sum_const]
    exact exact_prod (over_ne p Q) b (fun _ => d) hv univ
  have hi (σ : I) : σ.val • (∏ x, b x) = ∏ x, b x := by
    rw [Finset.smul_prod']
    simp_rw [he]
    exact Equiv.prod_comp (MulAction.toPerm σ : Equiv.Perm B) b
  have hu := fixed_dvd p Q hi hb
  rw [← hidx] at hu
  exact Nat.dvd_of_mul_dvd_mul_left hs hu
end SunTower
namespace SunTower
open NumberField SunNewton MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s d w : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]

include p in
lemma precision {C : A} {v z : 𝓞 L}
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) C).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs : 0 < s)
    (hv : ∀ σ : Q.inertia Gal(L/ℚ), σ • C = C → σ.val • v = v)
    (hw : Exact Q v w)
    (hz : ∀ σ : Q.inertia Gal(L/ℚ), σ • C = C → σ.val • z = z)
    (σ : Q.inertia Gal(L/ℚ)) (h : σ.val • v - v ∈ Q^d) :
    σ.val • z - z ∈ Q^d := by
  have step (k : ℕ) (hd : d ≤ k) (r : ℕ) (hr : d ≤ k+r) (a : 𝓞 L)
      (ha : ∀ τ : Q.inertia Gal(L/ℚ), τ • C = C → τ.val • a = a)
      (hm : a ∈ Q^r) : σ.val • a - a ∈ Q^d := by
    clear hd
    induction k generalizing r a with
    | zero =>
      have hm' := Ideal.pow_le_pow_right (show r ≥ d by omega) hm
      exact (Q^d).sub_mem (SunLift.preserves σ d hm') hm'
    | succ k ih =>
      by_cases h0 : a = 0
      · simp [h0]
      have he := exact_ord Q h0
      have hl : r ≤ ord Q a := by
        by_contra! hl
        exact he.2 (Ideal.pow_le_pow_right hl hm)
      obtain ⟨j,hj⟩ := sub_order (p := p) hsize hidx hs ha he
      have ht := hw.pow (over_ne p Q) j
      rw [mul_comm,← hj] at ht
      obtain ⟨b,hb⟩ := expand ht he.1 (over_ne p Q)
      obtain ⟨c,hc,hbc⟩ := lift_residue Q b
      have hmem : a-c*v^j ∈ Q^(ord Q a+1) := by
        have hm' := Ideal.mul_mem_mul ht.1 hbc
        rw [← pow_succ] at hm'
        convert (Q^(ord Q a+1)).add_mem hb hm' using 1
        ring
      have hh := ih (ord Q a+1) (by omega) (a-c*v^j) (by
        intro τ hτ
        rw [smul_sub,smul_mul',smul_pow',ha τ hτ,hc τ,hv τ hτ]) hmem
      have hv' : (σ.val • v)^j - v^j ∈ Q^d :=
        Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) h
      rw [smul_sub,smul_mul',smul_pow',hc σ] at hh
      convert (Q^d).add_mem hh (Ideal.mul_mem_left _ c hv') using 1
      ring
  exact step d le_rfl 0 (by omega) z hz (by simp)
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Finset Polynomial
open scoped Classical Pointwise
variable {A R : Type} [Fintype A] [CommRing R]

noncomputable def onRoots (y : A → R) (S : Set A) : R[X] :=
  ∏ i ∈ S.toFinset, (X - C (y i))

lemma onRoots_eval (y : A → R) (S : Set A) (x : R) :
    (onRoots y S).eval x = ∏ i ∈ S.toFinset, (x-y i) := by
  simp [onRoots,eval_prod]

lemma onRoots_deriv (y : A → R) {S : Set A} {i : A} (hi : i ∈ S) :
    (derivative (onRoots y S)).eval (y i) = ∏ j ∈ S.toFinset.erase i, (y i-y j) := by
  rw [onRoots,derivative_prod_finset,eval_finsetSum,sum_eq_single i]
  · simp only [derivative_X_sub_C,mul_one,eval_prod,eval_sub,eval_X,eval_C]
  · intro j _ hj
    rw [eval_mul,eval_prod,prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,Set.mem_toFinset.mpr hi⟩),zero_mul]
    simp
  · simp [hi]

lemma onRoots_map {T : Type} [CommRing T] (f : R →+* T) (y : A → R) (S : Set A) :
    (onRoots y S).map f = onRoots (f ∘ y) S := by
  simp [onRoots,Polynomial.map_prod]

lemma onRoots_reduction {Q : Ideal R} (y : A → R) {S : Set A} (h : ∀ i ∈ S, y i ∈ Q) :
    (onRoots y S).map (Ideal.Quotient.mk Q) = X^S.ncard := by
  rw [onRoots_map,onRoots,Set.ncard_eq_toFinset_card',← prod_const]
  apply prod_congr rfl
  intro i hi
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr (h i (Set.mem_toFinset.mp hi))]

lemma eval_error {Q : Ideal R} {d : ℕ} {z : R} (hz : z ∈ Q)
    (F : R[X]) (hf : ∀ k, F.coeff k ∈ Q^d) :
    F.eval z - F.coeff 0 ∈ Q^(d+1) := by
  rw [eval_eq_sum_range,← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos _)),
    pow_zero,mul_one,add_sub_cancel_left]
  apply Ideal.sum_mem
  intro i hi
  rw [pow_succ]
  exact Ideal.mul_mem_mul (hf i) (Ideal.pow_mem_of_mem _ hz i
    (Nat.pos_of_ne_zero (mem_erase.mp hi).1))
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
    [MulAction (Q.inertia Gal(L/ℚ)) A]

lemma coeff_move (y : A → 𝓞 L)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (S : Set A) (σ : Q.inertia Gal(L/ℚ)) (k : ℕ) :
    (onRoots y (σ • S)).coeff k = σ.val • (onRoots y S).coeff k := by
  let f := MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val
  change _ = f _
  rw [← coeff_map,onRoots_map]
  congr 1
  unfold onRoots
  symm
  apply prod_bij (fun i _ => σ • i)
  · intro i hi
    exact Set.mem_toFinset.mpr (Set.smul_mem_smul_set (Set.mem_toFinset.mp hi))
  · exact fun _ _ _ _ h => MulAction.injective σ h
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Set.mem_toFinset.mp hj
    exact ⟨i,Set.mem_toFinset.mpr hi,rfl⟩
  · intro i _
    rw [he]
    rfl
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s d w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

include p in
lemma rounded {S : Set A} {z : 𝓞 L}
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*d = Q.ramificationIdx ℤ) (hs : 0 < s)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • S = S → σ.val • z = z)
    (hm : z ∈ Q) : z ∈ Q^d := by
  by_cases hz : z = 0
  · simp [hz]
  have he := exact_ord Q hz
  exact Ideal.pow_le_pow_right (Nat.le_of_dvd (he.pos.mpr hm)
    (sub_order (p := p) hsize hidx hs h he)) he.1

include p in
lemma inner {S : Set A} (ht : S.ncard = t) (htp : ¬ p ∣ t) (ht0 : 0 < t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ i ∈ S, Exact Q (y i) w) {i : A} (hi : i ∈ S) :
    Exact Q (∏ j ∈ S.toFinset.erase i, (y i-y j)) ((t-1)*w) := by
  let F := onRoots y S - X^t
  have hred : F.map (Ideal.Quotient.mk Q) = 0 := by
    rw [show F = onRoots y S - X^t from rfl,Polynomial.map_sub,Polynomial.map_pow,map_X,
      onRoots_reduction y (fun i hi => (hy i hi).pos.mp hw),ht,sub_self]
  have hc (k : ℕ) : F.coeff k ∈ Q^(t*w) := by
    apply rounded (p := p) hsize hidx hs
    · intro σ hσ
      unfold F
      rw [coeff_sub,smul_sub,← coeff_move y he,hσ,coeff_X_pow]
      simp only [apply_ite (fun z : 𝓞 L => σ.val • z),smul_one,smul_zero]
    · apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [← coeff_map,hred,coeff_zero]
  have hd : (derivative F).eval (y i) ∈ Q^(t*w) := by
    rw [eval_eq_sum_range]
    apply Ideal.sum_mem
    intro j _
    rw [coeff_derivative]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (hc (j+1)))
  have hx : (t-1)*w+1 ≤ t*w := by
    have heq : (t-1)*w+w=t*w := by rw [← Nat.succ_mul,show (t-1).succ=t by omega]
    omega
  have h0 : (t : 𝓞 L) ∉ Q := mt (under_nat (p := p) Q).mp htp
  have hv := (unit h0).mul ((hy i hi).pow (over_ne p Q) (t-1)) (over_ne p Q)
  rw [zero_add] at hv
  have hu := hv.add_hi (Ideal.pow_le_pow_right hx hd)
  rw [← onRoots_deriv y hi]
  unfold F at hu
  rwa [map_sub,derivative_X_pow,eval_sub,eval_mul,eval_C,eval_pow,eval_X,add_sub_cancel] at hu
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s d w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

lemma exact_prod_on {B R : Type} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [hP : P.IsMaximal] (h0 : P ≠ ⊥) {f : B → R} {g : B → ℕ}
    {s : Finset B} (ha : ∀ i ∈ s, Exact P (f i) (g i)) :
    Exact P (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact unit (fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (ha i (mem_insert_self ..)).mul (ih (fun j hj => ha j (mem_insert_of_mem hj))) h0

include p in
omit [IsGalois ℚ L] [MulAction (Q.inertia Gal(L/ℚ)) A] in
lemma constant_order {S : Set A} (ht : S.ncard = t)
    (y : A → 𝓞 L) (hy : ∀ i ∈ S, Exact Q (y i) w) :
    Exact Q ((onRoots y S).coeff 0) (t*w) := by
  rw [coeff_zero_eq_eval_zero,onRoots_eval,← ht,Set.ncard_eq_toFinset_card',
    ← smul_eq_mul,← sum_const]
  apply exact_prod_on (over_ne p Q)
  intro i hi
  have hz := hy i (Set.mem_toFinset.mp hi)
  simpa [Exact] using hz

include p in
lemma neighbor {S D : Set A} (ht : S.ncard = t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L) (hinj : Function.Injective y)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ i ∈ S, Exact Q (y i) w) {i : A} (hi : i ∈ S)
    (hD : D ∈ orbit (Q.inertia Gal(L/ℚ)) S) (hni : i ∉ D) :
    ∃ d : ℕ, Exact Q ((onRoots y D).coeff 0 - (onRoots y S).coeff 0) d ∧
      Exact Q (∏ j ∈ D.toFinset, (y i-y j)) d := by
  let F := onRoots y D - onRoots y S
  have heq : F.eval (y i) = ∏ j ∈ D.toFinset, (y i-y j) := by
    unfold F
    rw [eval_sub,onRoots_eval,onRoots_eval,prod_eq_zero (Set.mem_toFinset.mpr hi) (sub_self _),sub_zero]
  have hn : F.eval (y i) ≠ 0 := by
    rw [heq]
    apply prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (hinj.ne (by rintro rfl;exact hni (Set.mem_toFinset.mp hj)))
  have hc (k : ℕ) (h : F.coeff 0 ∈ Q^k) (l : ℕ) : F.coeff l ∈ Q^k := by
    obtain ⟨σ,rfl⟩ := hD
    unfold F at h ⊢
    rw [coeff_sub,coeff_move y he S σ] at h ⊢
    have hf (j : ℕ) (τ : Q.inertia Gal(L/ℚ)) (hτ : τ • S = S) :
        τ.val • (onRoots y S).coeff j = (onRoots y S).coeff j := by
      rw [← coeff_move y he,hτ]
    exact precision (p := p) hsize hidx hs (hf 0) (constant_order (p := p) ht y hy) (hf l) σ h
  have hu (k : ℕ) (h : F.coeff 0 ∈ Q^k) :=
    eval_error ((hy i hi).pos.mp hw) F (hc k h)
  have hv : F.coeff 0 ≠ 0 := by
    intro h0
    have hh := exact_ord Q hn
    have ht := hu _ (show F.coeff 0 ∈ Q^(ord Q (F.eval (y i))) by simp [h0])
    rw [h0,sub_zero] at ht
    exact hh.2 ht
  have hd := exact_ord Q hv
  have hz := hd.add_hi (hu _ hd.1)
  rw [add_sub_cancel,heq] at hz
  exact ⟨_,by simpa only [F,coeff_sub] using hd,hz⟩
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise

lemma matching_prod {B R : Type} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [hP : P.IsMaximal] (h0 : P ≠ ⊥) {f g : B → R}
    {s : Finset B} (ha : ∀ i ∈ s, ∃ d, Exact P (f i) d ∧ Exact P (g i) d) :
    ∃ d, Exact P (∏ i ∈ s, f i) d ∧ Exact P (∏ i ∈ s, g i) d := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    have h := unit (show (1:R) ∉ P from fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
    exact ⟨0,h,h⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    obtain ⟨a,hf,hg⟩ := ha i (mem_insert_self ..)
    obtain ⟨b,hf',hg'⟩ := ih (fun j hj => ha j (mem_insert_of_mem hj))
    exact ⟨_,hf.mul hf' h0,hg.mul hg' h0⟩
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

include p in
lemma outer {S : Set A} (ht : S.ncard = t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L) (hinj : Function.Injective y)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ i ∈ S, Exact Q (y i) w) {i : A} (hi : i ∈ S)
    (hB : IsBlock (Q.inertia Gal(L/ℚ)) S) :
    let V := (orbit (Q.inertia Gal(L/ℚ)) S).toFinset.erase S
    ∃ d : ℕ, t*w ∣ d ∧ Exact Q (∏ D ∈ V, ∏ j ∈ D.toFinset, (y i-y j)) d := by
  intro V
  let I := Q.inertia Gal(L/ℚ)
  let b (D : Set A) := (onRoots y D).coeff 0
  have ha (D : Set A) (hD : D ∈ V) :
      ∃ d, Exact Q (b D-b S) d ∧ Exact Q (∏ j ∈ D.toFinset, (y i-y j)) d := by
    obtain ⟨hne,hD⟩ := mem_erase.mp hD
    have hD' := Set.mem_toFinset.mp hD
    apply neighbor (p := p) ht hsize hidx hs hw y hinj he hy hi hD'
    obtain ⟨τ,rfl⟩ := hD'
    rintro ⟨j,hj,hji⟩
    change τ • j = i at hji
    exact hne (hB.smul_eq_of_mem hj (by rw [hji]; exact hi))
  obtain ⟨d,hf,hg⟩ := matching_prod (over_ne p Q) ha
  refine ⟨d,sub_order (p := p) hsize hidx hs ?_ hf,hg⟩
  intro σ hσ
  have hmem (D : Set A) : σ • D ∈ V ↔ D ∈ V := by
    have heq : σ • D = S ↔ D = S := by
      conv_lhs => rhs;rw [← hσ]
      exact (MulAction.injective σ).eq_iff
    simp only [V,mem_erase,ne_eq,heq,Set.mem_toFinset,← orbit_eq_iff,orbit_smul]
  rw [Finset.smul_prod']
  apply prod_bij (fun D _ => σ • D)
  · exact fun D hD => (hmem D).mpr hD
  · exact fun _ _ _ _ h => MulAction.injective σ h
  · intro D hD
    exact ⟨σ⁻¹ • D,(hmem _).mp (by simpa),smul_inv_smul _ _⟩
  · intro D _
    unfold b
    rw [smul_sub,← coeff_move y he,← coeff_move y he S,hσ]
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {A G : Type} [Fintype A] [Group G] [MulAction G A]

lemma partition (G : Type) [Group G] [MulAction G A] {S : Set A} {i : A}
    (hi : i ∈ S) (hsub : S ⊆ orbit G i) (hb : IsBlock G S) :
    let T := (orbit G S).toFinset
    (↑T : Set (Set A)).PairwiseDisjoint (fun D => D.toFinset) ∧
      (orbit G i).toFinset = T.biUnion (fun D => D.toFinset) := by
  intro T
  constructor
  · intro B hB D hD hne
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hB
    obtain ⟨τ,rfl⟩ := Set.mem_toFinset.mp hD
    apply Finset.disjoint_left.mpr
    exact fun _ h h' => Set.disjoint_left.mp (hb hne) (Set.mem_toFinset.mp h) (Set.mem_toFinset.mp h')
  ext j
  simp only [T,mem_biUnion,Set.mem_toFinset]
  constructor
  · rintro ⟨σ,rfl⟩
    exact ⟨_,mem_orbit S σ,Set.smul_mem_smul_set hi⟩
  · rintro ⟨D,⟨σ,rfl⟩,⟨k,hk,rfl⟩⟩
    obtain ⟨τ,rfl⟩ := hsub hk
    exact ⟨σ*τ,mul_smul σ τ _⟩

lemma orbit_sizes {S : Set A} {i : A}
    (hi : i ∈ S) (hsub : S ⊆ orbit G i) (hb : IsBlock G S) :
    (orbit G i).ncard = (orbit G S).ncard * S.ncard := by
  obtain ⟨hd,he⟩ := partition G hi hsub hb
  rw [Set.ncard_eq_toFinset_card',he,card_biUnion hd,
      Set.ncard_eq_toFinset_card' (orbit G S),← smul_eq_mul,← sum_const]
  refine sum_congr rfl ?_
  intro D hD
  obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hD
  exact (Set.ncard_eq_toFinset_card' _).symm.trans (Set.ncard_smul_set _ _)

lemma orbit_product {S : Set A} {i : A}
    (hi : i ∈ S) (hsub : S ⊆ orbit G i) (hb : IsBlock G S)
    {R : Type} [CommMonoid R] (z : A → R) :
    (∏ j ∈ (orbit G i).toFinset.erase i, z j) =
      (∏ j ∈ S.toFinset.erase i, z j) *
        ∏ D ∈ (orbit G S).toFinset.erase S, ∏ j ∈ D.toFinset, z j := by
  obtain ⟨hd,he⟩ := partition G hi hsub hb
  let T := (orbit G S).toFinset
  let F (D : Set A) := D.toFinset.erase i
  have hd' : (↑T : Set (Set A)).PairwiseDisjoint F := by
    intro D hD B hB hne
    exact (hd hD hB hne).mono (erase_subset _ _) (erase_subset _ _)
  have he' : (orbit G i).toFinset.erase i = T.biUnion F := by
    ext j
    simp only [he,mem_erase,mem_biUnion,F]
    aesop
  have hs : S ∈ T := Set.mem_toFinset.mpr (mem_orbit_self S)
  rw [he',prod_biUnion hd',← mul_prod_erase T _ hs]
  congr 1
  refine prod_congr rfl ?_
  intro D hD
  have hnot : i ∉ D.toFinset := fun h =>
    Finset.disjoint_left.mp (hd (mem_erase.mp hD).2 hs (mem_erase.mp hD).1) h (Set.mem_toFinset.mpr hi)
  unfold F
  rw [erase_eq_of_notMem hnot]
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

include p in
theorem tame_obstruction {S : Set A} (ht : S.ncard = t) (htp : ¬ p ∣ t) (ht0 : 1 < t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L) (hinj : Function.Injective y)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ i ∈ S, Exact Q (y i) w) {i : A} (hi : i ∈ S)
    (hsub : S ⊆ orbit (Q.inertia Gal(L/ℚ)) i) (hB : IsBlock (Q.inertia Gal(L/ℚ)) S)
    {d : ℕ} (hd : Exact Q (∏ j ∈ (orbit (Q.inertia Gal(L/ℚ)) i).toFinset.erase i, (y i-y j)) d)
    (hdiv : t*w ∣ d) : False := by
  have hin := inner (p := p) ht htp (by omega) hsize hidx hs hw y he hy hi
  obtain ⟨v,hv,hout⟩ := outer (p := p) ht hsize hidx hs hw y hinj he hy hi hB
  rw [orbit_product hi hsub hB] at hd
  have hsum := hd.unique (hin.mul hout (over_ne p Q))
  rw [hsum] at hdiv
  have h := (Nat.dvd_add_left hv).mp hdiv
  exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos (by omega : 0 < t-1) hw)
    (Nat.mul_lt_mul_of_pos_right (by omega) hw) h
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {A R : Type} [Fintype A] [CommRing R] [IsDomain R] {n : ℕ}

lemma identity (hc : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) (i : A) :
    x i*(x i-1)*(∏ j ∈ univ.erase i, (x i-x j)) = (((n+2)*(n+1) : ℕ) : R) := by
  have hf := SunResidue.sparse_factor hc x hx hu hr
  have he := congrArg (fun f : R[X] => (derivative f).eval (x i)) hf
  have hz : (∏ j, (X-C (x j))).eval (x i) = 0 := by
    rw [eval_prod,prod_eq_zero (mem_univ i)]
    simp
  have hd : (derivative (∏ j, (X-C (x j)))).eval (x i) = ∏ j ∈ univ.erase i, (x i-x j) := by
    simpa [onRoots] using onRoots_deriv x (Set.mem_univ i)
  simp only [derivative_mul,map_add,map_sub,derivative_C,derivative_X_pow,derivative_X,
    eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_one,eval_zero,hz,hd,zero_mul,
    mul_one,add_zero,zero_add,show n+2-1 = n+1 by omega] at he
  apply mul_right_cancel₀ (sub_ne_zero.mpr (hu i))
  calc
    _ = x i * ((∏ j ∈ univ.erase i, (x i-x j))*(x i-1)^2) := by ring
    _ = _ := by
      rw [he]
      push_cast
      have h := hr i
      push_cast at h
      linear_combination ((n:R)+2)*h

omit [IsDomain R] in
lemma flip {P : Ideal R} {r : R} {d : ℕ} (h : Exact P (1-r) d) : Exact P (r-1) d := by
  rw [← neg_sub]
  simp only [Exact,neg_mem_iff]
  exact h
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {p s d w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

include p in
lemma distant (x : A → 𝓞 L)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hu : ∀ i, x i ≠ 1)
    (i : A) (hw : Exact Q (1-x i) w) :
    let D := univ.filter fun k => ord Q (1-x k) < w
    ∃ d, Q.ramificationIdx ℤ ∣ d ∧ Exact Q (∏ k ∈ D, (x i-x k)) d := by
  intro D
  let f := fun k => ord Q (1-x k)
  have hf (k : A) : Exact Q (1-x k) (f k) := exact_ord Q (sub_ne_zero.mpr (hu k).symm)
  have h0 := over_ne p Q
  refine ⟨∑ k ∈ D, f k,?_,?_⟩
  · have hp' := exact_prod h0 (fun k => 1-x k) f hf D
    apply fixed_dvd p Q _ hp'
    intro σ
    have hmem (k : A) : σ • k ∈ D ↔ k ∈ D := by
      have he' : f (σ • k) = f k := by
        apply (hf _).unique
        rw [show x (σ • k) = σ.val • x k from he _ _]
        simpa only [smul_sub,smul_one] using exact_smul σ (hf k)
      simp only [D,mem_filter,mem_univ,true_and]
      change f (σ • k) < w ↔ f k < w
      rw [he']
    rw [Finset.smul_prod']
    apply prod_bij (fun k _ => σ • k)
    · exact fun k hk => (hmem k).mpr hk
    · exact fun _ _ _ _ h => MulAction.injective σ h
    · intro k hk
      exact ⟨σ⁻¹ • k,(hmem _).mp (by simpa),smul_inv_smul _ _⟩
    · intro k _
      rw [smul_sub,smul_one,show x (σ • k) = σ.val • x k from he _ _]
  · apply exact_prod_on h0
    intro k hk
    have hh : f k < w := (mem_filter.mp hk).2
    have h := (hf k).add_hi ((flip hw).lower hh)
    rwa [show 1-x k+(x i-1) = x i-x k by ring] at h

include p in
omit [IsGalois ℚ L] [Fintype A] [MulAction Gal(L/ℚ) A] in
lemma near (x : A → 𝓞 L) (hu : ∀ i, x i ≠ 1)
    (i : A) (hw : Exact Q (1-x i) w) (T : Finset A)
    (hT : ∀ k ∈ T, w < ord Q (1-x k)) :
    Exact Q (∏ k ∈ T, (x i-x k)) (T.card*w) := by
  rw [← smul_eq_mul,← sum_const]
  apply exact_prod_on (over_ne p Q)
  intro k hk
  have h := (flip hw).add_hi ((exact_ord Q (sub_ne_zero.mpr (hu k).symm)).lower (hT k hk))
  rwa [show x i-1+(1-x k) = x i-x k by ring] at h
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {p n a j w : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

set_option maxHeartbeats 900000 in
lemma layer_order (hp : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : 0 < j) (hj' : j < a) (hw : 0 < w)
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (i : A) (hi : Exact Q (1-x i) w)
    (ho : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^j*(p-1))
    (hf : ∀ k, k ∈ orbit (Q.inertia Gal(L/ℚ)) i ↔ ord Q (1-x k) = w) :
    ∃ d, Exact Q (∏ k ∈ (orbit (Q.inertia Gal(L/ℚ)) i).toFinset.erase i, (x i-x k)) d ∧
      (p-1)*w ∣ d := by
  let D := univ.filter fun k => ord Q (1-x k) < w
  let O := (orbit (Q.inertia Gal(L/ℚ)) i).toFinset
  let T := Dᶜ \ O
  have ho' (k : A) : k ∈ O ↔ ord Q (1-x k) = w := Set.mem_toFinset.trans (hf k)
  have hd' (k : A) : k ∈ D ↔ ord Q (1-x k) < w := by simp [D]
  have hs : O ⊆ Dᶜ := fun k hk => mem_compl.mpr (fun h => (hd' k |>.mp h).ne ((ho' k).mp hk))
  have ht (k : A) (hk : k ∈ T) : w < ord Q (1-x k) := by
    simp only [T,mem_sdiff,mem_compl,ho',hd'] at hk
    omega
  have hcard : T.card+2 = p^j := by
    have hv := count_layers (P := Q) hp ha hc x hx hu hr hj' D (by
      intro k
      rw [hd',width,if_neg hj.ne',← hidx]
      exact (mul_lt_mul_iff_right₀ (Nat.mul_pos (by positivity : 0 < p^j) (by omega : 0 < p-1))).symm)
    have heq := card_sdiff_add_card_eq_card hs
    change T.card+O.card = Dᶜ.card at heq
    rw [card_compl,hc] at heq
    have hO : O.card = p^j*(p-1) := (Set.ncard_eq_toFinset_card' _).symm.trans ho
    rw [pow_succ] at hv
    rw [Nat.mul_sub,mul_one] at hO
    have := Nat.le_mul_of_pos_right (p^j) (by omega : 0 < p)
    omega
  obtain ⟨r,hrd,hD⟩ := distant (p := p) x he hu i hi
  have hT := near (p := p) x hu i hi T ht
  have hiO : i ∈ O := Set.mem_toFinset.mpr (mem_orbit_self _)
  have hprod : univ.erase i = D ∪ (T ∪ O.erase i) := by
    ext k
    by_cases h : k = i
    · subst k
      simp [T,hiO,mem_compl.mp (hs hiO)]
    have := fun (h : k ∈ O) => mem_compl.mp (hs h)
    simp only [mem_erase,mem_univ,mem_union,T,mem_sdiff,mem_compl]
    tauto
  have hdis : Disjoint T (O.erase i) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_erase.mp h').2
  have hdis' : Disjoint D (T ∪ O.erase i) := by
    refine disjoint_left.mpr ?_
    intro k hk hk'
    rcases mem_union.mp hk' with h|h
    · exact mem_compl.mp (mem_sdiff.mp h).1 hk
    · exact mem_compl.mp (hs (mem_erase.mp h).2) hk
  have hne : (∏ k ∈ O.erase i, (x i-x k)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr (hx.ne (mem_erase.mp hk).1.symm)
  have hd := exact_ord Q hne
  refine ⟨_,hd,?_⟩
  have h0 := over_ne p Q
  have hxi : x i ∉ Q := by
    intro h
    have h1 := Q.add_mem (hi.pos.mp hw) h
    rw [sub_add_cancel] at h1
    exact (inferInstance : Q.IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have htot := ((unit hxi).mul (flip hi) h0).mul (hD.mul (hT.mul hd h0) h0) h0
  have heq := identity hc x hx hu hr i
  rw [hprod,prod_union hdis',prod_union hdis] at heq
  rw [heq,zero_add] at htot
  have hn := nat_exact (p := p) Q (by positivity : (n+2)*(n+1) ≠ 0)
  have hv := htot.unique hn
  have hq : (p-1)*w ∣ Q.ramificationIdx ℤ := by rw [← hidx,mul_assoc];exact dvd_mul_left _ _
  have h1 := dvd_mul_of_dvd_right hq (((n+2)*(n+1)).factorization p)
  rw [← hv,show w+(r+(T.card*w+_)) = r+((T.card+1)*w+ord Q (∏ k ∈ O.erase i, (x i-x k))) by ring] at h1
  have ht1 : p-1 ∣ T.card+1 := by
    rw [show T.card+1 = p^j-1 by omega]
    exact ⟨_,(geom_sum_mul_of_one_le (by omega : 1 ≤ p) j).symm.trans (mul_comm ..)⟩
  exact (Nat.dvd_add_right (Nat.mul_dvd_mul_right ht1 w)).mp
    ((Nat.dvd_add_right (hq.trans hrd)).mp h1)
end SunTower
namespace SunTower
open Finset MulAction SunPartitions
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] [ht : IsPretransitive G A]

omit [IsPretransitive G A] [Fintype A] in
lemma cut {C : Set A} {i : A} (hC : IsBlock G C) (hi : i ∈ C) :
    IsBlock G (C ∩ orbit G i) ∧ (orbit G (C ∩ orbit G i)).ncard = (orbit G C).ncard := by
  refine ⟨hC.inter (.orbit i),?_⟩
  let u (B : Set A) := B ∩ orbit G i
  have he : orbit G (C ∩ orbit G i) = u '' (orbit G C) := by
    ext S
    constructor
    · rintro ⟨σ,rfl⟩
      exact ⟨_,mem_orbit C σ,by simp only [u,Set.smul_set_inter,smul_orbit]⟩
    · rintro ⟨_,⟨σ,rfl⟩,rfl⟩
      exact ⟨σ,by simp only [u,Set.smul_set_inter,smul_orbit]⟩
  rw [he]
  apply Set.InjOn.ncard_image
  rintro _ ⟨σ,rfl⟩ _ ⟨τ,rfl⟩ h
  have hmem : σ • i ∈ u (τ • C) := h ▸ (show σ • i ∈ u (σ • C) from
    ⟨Set.smul_mem_smul_set hi,mem_orbit i σ⟩)
  exact isBlock_iff_smul_eq_smul_of_nonempty.mp hC ⟨_,Set.smul_mem_smul_set hi,hmem.1⟩
end SunTower
namespace SunTower
open SunIndex Finset MulAction SunPartitions
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] [IsPretransitive G A] {p a : ℕ}
end SunTower
namespace SunTower
open SunIndex Finset MulAction
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A] [IsPretransitive G A] {p a : ℕ}
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {p n a j w : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
end SunTower
namespace SunTower
open SunPartitions SunNewton SunDeep Finset SunFamilies SunIndex SunPower
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise
end SunTower
namespace SunWild
open SunTower SunNewton NumberField Polynomial Finset
open scoped Classical Pointwise
variable {R A : Type} [CommRing R] [IsDomain R] [Fintype A] {n : ℕ}

noncomputable def diff (x : A → R) (i : A) : Option A → R
  | none => x i - 1
  | some k => if k = i then x i - 1 else x i - x k

omit [IsDomain R] [Fintype A] in
lemma diff_ne (x : A → R) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (i : A) (k : Option A) : diff x i k ≠ 0 := by
  cases k with
  | none => exact sub_ne_zero.mpr (hu i)
  | some k =>
    by_cases h : k = i
    · simpa [diff,h] using sub_ne_zero.mpr (hu i)
    · simpa [diff,h] using sub_ne_zero.mpr (hx.ne (Ne.symm h))

omit [IsDomain R] in
lemma augmented (x : A → R) (i : A) {M : Type} [CommMonoid M] (g : R → M) :
    (∏ k, g (diff x i k)) = g (x i-1)^2 * ∏ k ∈ univ.erase i, g (x i-x k) := by
  rw [Fintype.prod_option,← mul_prod_erase _ _ (mem_univ i),pow_two,← mul_assoc]
  simp only [diff,if_true]
  congr 1
  exact prod_congr rfl (fun k hk => by rw [if_neg (mem_erase.mp hk).1])

lemma centered (hc : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) (i : A)
    (k : ℕ) (hk : 1 ≤ k) :
    (∏ j, (X + C (diff x i j))).coeff k =
      x i ^ (n+2-(k+1)) * ((n+2).choose (k+1) : R) := by
  have h := congrArg (fun f : R[X] => f.comp (X + C (x i))) (SunResidue.sparse_factor hc x hx hu hr)
  simp only [mul_comp,Polynomial.prod_comp,sub_comp,X_comp,C_comp,one_comp,pow_comp,add_comp] at h
  simp only [← add_sub_assoc] at h
  rw [← mul_prod_erase _ _ (mem_univ i),add_sub_cancel_right] at h
  rw [← coeff_mul_X,augmented x i (fun r => X+C r)]
  simp only [map_sub,map_one,← add_sub_assoc]
  rw [show (X + C (x i) - 1)^2 * (∏ j ∈ univ.erase i, (X + C (x i) - C (x j))) * X =
      X * (∏ j ∈ univ.erase i, (X + C (x i) - C (x j))) * (X + C (x i) - 1)^2 by ring,
      h,coeff_sub,coeff_add,coeff_X_add_C_pow,coeff_C,if_neg (by omega),coeff_C_mul,
      coeff_add,coeff_X,coeff_C]
  simp [show k ≠ 0 by omega]
end SunWild
namespace SunWild
open SunNewton Finset
variable {a l i M k u e : ℕ}

lemma convex (hl : l < a) (hi : i ≤ a)
    (hu : 2^l ≤ u) (hu' : u ≤ 2^(l+1)) :
    (a-(l+1))*u + 2^(l+1) ≤ (a-i)*u + 2^i ∧
      (u < 2^(l+1) → l+1 < i → (a-(l+1))*u + 2^(l+1) < (a-i)*u + 2^i) := by
  rcases le_or_gt i (l+1) with h|h
  · refine ⟨?_,by omega⟩
    suffices ∀ j, i ≤ j → j ≤ l+1 → (a-j)*u + 2^j ≤ (a-i)*u + 2^i from this _ h le_rfl
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      have hh := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ l)).trans hu
      specialize ih (by omega)
      rw [show a-j = a-(j+1)+1 by omega,add_mul,one_mul] at ih
      rw [pow_succ]
      omega
  have step (j : ℕ) (hj : l+1 ≤ j) (ha : j+1 ≤ a) :
      (a-j)*u + 2^j ≤ (a-(j+1))*u + 2^(j+1) ∧
      (u < 2^(l+1) → (a-j)*u + 2^j < (a-(j+1))*u + 2^(j+1)) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    rw [show a-j = a-(j+1)+1 by omega,add_mul,one_mul,pow_succ 2 j]
    omega
  have hh : l+1 ≤ i := h.le
  clear h
  induction i,hh using Nat.le_induction with
  | base => exact ⟨le_rfl,by omega⟩
  | succ i h ih =>
    have hle := (ih (by omega)).1
    exact ⟨hle.trans (step i h hi).1,fun h' _ => hle.trans_lt ((step i h hi).2 h')⟩

lemma vertex (ha : (M*(M-1)).factorization 2 = a) (hl : l < a)
    (hk : k+1 ≤ M) (hu : 2^l ≤ u) (hu' : u ≤ 2^(l+1)) (he : 0 < e)
    {v : ℕ} (hv : (k = 0 → a*e ≤ v) ∧
      (0 < k → (M.choose (k+1)).factorization 2 * e ≤ v)) :
    u*((a-(l+1))*e)+(2^(l+1)-1)*e ≤ u*v+k*e ∧
    (u < 2^(l+1) → 2^(l+1)-1 < k → u*((a-(l+1))*e)+(2^(l+1)-1)*e < u*v+k*e) := by
  obtain ⟨i,hi,hk',hv'⟩ : ∃ i ≤ a, 2^i ≤ k+1 ∧ (a-i)*e ≤ v := by
    by_cases h : k = 0
    · exact ⟨0,by omega,by simp,hv.1 h⟩
    obtain ⟨i,hi,hk',hv'⟩ := dominates Nat.prime_two (by omega : 2 ≤ k+1) hk
    rw [ha] at hi hv'
    refine ⟨i,hi,?_,(Nat.mul_le_mul_right _ hv').trans (hv.2 (by omega))⟩
    unfold node at hk'
    split at hk'
    · subst i; simp
    · exact hk'
  have hpos : 0 < 2^(l+1) := by positivity
  have h1 : u*((a-(l+1))*e)+(2^(l+1)-1)*e + e = ((a-(l+1))*u+2^(l+1))*e := by
    rw [add_assoc,← Nat.succ_mul,show Nat.succ (2^(l+1)-1) = 2^(l+1) by omega];ring
  have h2 : (a-i)*u*e ≤ u*v := by rw [mul_right_comm,mul_comm];exact Nat.mul_le_mul_left _ hv'
  have hh := convex hl hi hu hu'
  have h3 := Nat.mul_le_mul_right e hh.1
  rw [add_mul ((a-i)*u)] at h3
  have h4 := Nat.mul_le_mul_right e hk'
  rw [add_mul,one_mul] at h4
  constructor
  · omega
  intro h hlt
  rcases hk'.eq_or_lt with hh'|hh'
  · have hlt' : l+1 < i := lt_of_not_ge fun hn => by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
      omega
    have h5 := Nat.mul_lt_mul_of_pos_right (hh.2 h hlt') he
    rw [add_mul ((a-i)*u)] at h5
    omega
  have h5 := Nat.mul_lt_mul_of_pos_right hh' he
  rw [add_mul,one_mul] at h5
  omega
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Polynomial Finset
open scoped Classical Pointwise
variable {R A : Type} [CommRing R] [IsDedekindDomain R] [Fintype A]
    {Q : Ideal R} [Q.IsMaximal] {a l M e : ℕ}

set_option maxHeartbeats 700000 in
lemma closest (h0 : Q ≠ ⊥) (he : 0 < e) (hc : Fintype.card A + 1 = M)
    (ha : (M*(M-1)).factorization 2 = a) (hl : l < a)
    (x : A → R) (w : A → ℕ) (hw : ∀ i, Exact Q (x i) (w i))
    (hlo : ∀ k ≤ Fintype.card A, ∀ v, Exact Q ((∏ i, (X+C (x i))).coeff k) v →
      (k = 0 → a*e ≤ v) ∧ (0 < k → (M.choose (k+1)).factorization 2*e ≤ v))
    (hv : Exact Q ((∏ i, (X+C (x i))).coeff (2^(l+1)-1)) ((a-(l+1))*e))
    (s : Finset A) (hs : ∀ i, i ∈ s ↔ 2^l*w i < e) :
    Fintype.card A - s.card + 1 = 2^(l+1) ∧
    (∑ i ∈ s, w i) = (a-(l+1))*e ∧ (∀ i ∈ s, 2^(l+1)*w i ≤ e) := by
  have hM : 2 ≤ M := by
    by_contra! hh
    rw [show M = 1 by omega] at ha
    simp at ha
    omega
  have ht : 2^(l+1) ≤ M := by
    simpa only [node,if_neg (Nat.succ_ne_zero l)] using
      (node_le Nat.prime_two hM (by rw [ha];omega : l+1 ≤ _))
  have hv' := threshold_exact h0 x w hw s hs
  have ht' := threshold_bound h0 x w hw s hs (by omega : 2^(l+1)-1 ≤ Fintype.card A) hv
  have hu : 2^l < 2^(l+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hc' := vertex ha hl (by omega : Fintype.card A - s.card + 1 ≤ M) le_rfl hu.le he
    (hlo _ (Nat.sub_le _ _) _ hv')
  have hcard : Fintype.card A - s.card = 2^(l+1)-1 := by
    rcases lt_trichotomy (Fintype.card A - s.card) (2^(l+1)-1) with h|h|h
    · exact (hc'.1.not_gt (ht'.2 h)).elim
    · exact h
    · exact (ht'.1.not_gt (hc'.2 hu h)).elim
  rw [hcard] at hv'
  have heq := hv'.unique hv
  refine ⟨by omega,heq,?_⟩
  let t := univ.filter (fun i => 2^(l+1)*w i < e)
  have htf (i : A) : i ∈ t ↔ 2^(l+1)*w i < e := by simp [t]
  have hv'' := threshold_exact h0 x w hw t htf
  have hle := (vertex ha hl (by omega : Fintype.card A - t.card + 1 ≤ M) hu.le le_rfl he
    (hlo _ (Nat.sub_le _ _) _ hv'')).1
  rw [← heq,← hcard,scaled_cost,scaled_cost] at hle
  intro i hi
  by_contra! h
  apply hle.not_gt
  apply sum_lt_sum
  · intro k _
    split_ifs with hh hh' hh'
    · exact le_rfl
    · exact ((htf _).mp hh).le
    · exact le_of_not_gt (mt (htf _).mpr hh)
    · exact le_rfl
  · exact ⟨i,mem_univ i,by rw [if_pos hi,if_neg (mt (htf i).mp (by omega))];exact h⟩
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    {n a w l e : ℕ}
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Polynomial Finset MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    {n a w l e : ℕ}
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical Pointwise
variable {A L : Type} [Fintype A] [Field L] [NumberField L]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {r : ℕ}
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical Pointwise
variable {A : Type} {i : A} {e l : ℕ}
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical Pointwise
variable {A L : Type} [Fintype A] [Field L] [NumberField L]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    [MulAction (Q.inertia Gal(L/ℚ)) A] {n a w h l e r d : ℕ}
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical Pointwise
variable {A G : Type} [Group G] [MulAction G A] [Fintype A]
    {i r : A} {s t : ℕ} {C S : Set A}
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Finset MulAction Polynomial
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical Pointwise
variable {A L : Type} [Fintype A] [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    [MulAction (Q.inertia Gal(L/ℚ)) A] {n a w h l j e : ℕ}
end SunWild
namespace SunWild
open SunIndex
end SunWild
namespace SunWild
open SunIndex Finset
open scoped Classical
variable {a b k : ℕ} {ι : Type}
end SunWild
namespace SunWild
open SunPartitions SunNewton SunDeep Finset SunFamilies SunIndex SunPower
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise
end SunWild
namespace SunSimple
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] {Q : Ideal R} {p m e w : ℕ} {x u v : R}

lemma mem_mul {r s : ℕ} (hu : u ∈ Q^r) (hv : v ∈ Q^s) :
    u*v ∈ Q^(r+s) := by rw [pow_add];exact Ideal.mul_mem_mul hu hv

lemma mem_pow (hu : u ∈ Q^w) (k : ℕ) : u^k ∈ Q^(k*w) := by
  rw [mul_comm,pow_mul]
  exact Ideal.pow_mem_pow hu k

lemma linear (x : R) (hu : u ∈ Q^w) (m : ℕ) :
    (x+u)^m-x^m-(m:R)*x^(m-1)*u ∈ Q^(2*w) := by
  by_cases hm : 2 ≤ m
  · rw [← taylor x u hm]
    apply Ideal.sum_mem
    intro k hk
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
      (Ideal.pow_le_pow_right (Nat.mul_le_mul_right _ (mem_Icc.mp hk).1) (mem_pow hu k)))
  · interval_cases m <;> simp

lemma raise (hp : p.Prime) (he : (p:R) ∈ Q^e) (hu : u ∈ Q^w) :
    ((u+1)^p-1)-(u^p+p*u) ∈ Q^(e+2*w) := by
  obtain ⟨c,hc⟩ := expansion_p hp u
  rw [hc,show u^p+(p:R)*u*(1+u*c)-(u^p+p*u) = p*(u^2*c) by ring]
  exact mem_mul he (Ideal.mul_mem_right _ _ (mem_pow hu 2))

lemma raise_error (hp : p.Prime) (he : (p:R) ∈ Q^e) (hw : p*w = e)
    (h : u-v ∈ Q^(2*w)) : u^p-v^p ∈ Q^(e+2*w) := by
  let z := u-v
  have hz : z ∈ Q^(2*w) := h
  have hsum := taylor v z hp.two_le
  have hs : (∑ k ∈ Icc 2 p, z^k*v^(p-k)*(p.choose k : R)) ∈ Q^(e+2*w) := by
    apply Ideal.sum_mem
    intro k hk
    obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
    rcases hk'.eq_or_lt with h'|h'
    · subst k
      have hle : e+2*w ≤ p*(2*w) := by
        rw [mul_left_comm,hw]
        have := Nat.mul_le_mul_right w hp.two_le
        omega
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.pow_le_pow_right hle (mem_pow hz p)))
    obtain ⟨b,hb⟩ := hp.dvd_choose_self (by omega) h'
    rw [hb,Nat.cast_mul,mul_comm _ ((p:R)*(b:R))]
    refine mem_mul (Ideal.mul_mem_right _ _ he) (Ideal.mul_mem_right _ _ ?_)
    exact Ideal.pow_mem_of_mem _ hz k (by omega)
  rw [hsum,show v+z=u by unfold z;ring] at hs
  have hl := mem_mul (Ideal.mul_mem_right (v^(p-1)) _ he) hz
  simpa using (Q^(e+2*w)).add_mem hs hl
end SunSimple
namespace SunSimple
open SunTower SunNewton Finset
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p m e w : ℕ} {x y a : R}

lemma cancel (h0 : Q ≠ ⊥) (hx : Exact Q x e) (h : x*y ∈ Q^(e+w)) : y ∈ Q^w := by
  by_cases hy : y = 0
  · simp [hy]
  have hd := exact_ord Q hy
  apply hd.lower
  by_contra! hn
  exact (hx.mul hd h0).2 (Ideal.pow_le_pow_right (by omega : e+ord Q y+1 ≤ e+w) h)

omit [IsDedekindDomain R] [Q.IsMaximal] in
lemma linear_x (hm : 0 < m) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) : (m:R)*(x-a)-a*y ∈ Q^(2*w) := by
  have h := linear a hu m
  rw [add_sub_cancel] at h
  have hh := (Q^(2*w)).add_mem h ha
  have h1 := Ideal.mul_mem_left _ (-a) hh
  have h2 := Ideal.mul_mem_left _ (-(m:R)*(x-a)) ha
  convert (Q^(2*w)).add_mem h1 h2 using 1
  rw [hy]
  have he : a^m = a*a^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel hm]
  linear_combination ((m:R)*(x-a))*he

lemma formula_left (h0 : Q ≠ ⊥) (hp : p.Prime) (he : (p:R) ∈ Q^e) (hw : p*w = e)
    (hm : 0 < m) (hm' : (m:R) ∉ Q) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) (hy' : y ∈ Q^w)
    (hx : x*((y+1)^p-1) = p*m*(x-1)) :
    a*y^p - (p:R)*(a-1)*(m-y) ∈ Q^(e+2*w) := by
  let J := Q^(e+2*w)
  have ht := linear_x hm hu ha hy
  have ht' : (m:R)*(x-a)-x*y ∈ Q^(2*w) := by
    have h := mem_mul hu hy'
    rw [← two_mul] at h
    convert (Q^(2*w)).sub_mem ht h using 1
    ring
  have hr := Ideal.mul_mem_left _ x (raise hp he hy')
  rw [mul_sub, hx] at hr
  have h1 : x*y^p-(p:R)*m*(a-1) ∈ J := by
    convert J.sub_mem (mem_mul he ht') hr using 1
    ring
  have hpow := mem_pow hy' p
  rw [hw] at hpow
  apply cancel (w := e+2*w) h0 (unit hm')
  rw [zero_add]
  convert J.sub_mem (Ideal.mul_mem_left _ ((m:R)-y) h1) (mem_mul hpow ht') using 1
  ring

omit [IsDedekindDomain R] [Q.IsMaximal] in
lemma formula_right (hp : p.Prime) (he : (p:R) ∈ Q^e)
    (hm : 0 < m) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) (hy' : y ∈ Q^w)
    (hx : (y+1)^p-1 = p*m*(x-1)) :
    y^p - (p:R)*(a-1)*(m+y) ∈ Q^(e+2*w) := by
  have ht := linear_x hm hu ha hy
  have hr := raise hp he hy'
  rw [hx] at hr
  convert (Q^(e+2*w)).sub_mem (mem_mul he ht) hr using 1
  ring
end SunSimple
namespace SunSimple
open SunTower SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p e w : ℕ} {x y u v b d c m ε : R}

lemma compare (h0 : Q ≠ ⊥) (hp : p.Prime) (he : Exact Q (p:R) e) (hw : p*w = e)
    (hm : m ∉ Q) (hε : ε ∉ Q) (hu : u ∉ Q) (hd : d ∉ Q)
    (hx : Exact Q x w) (hw' : 0 < w)
    (h1 : u*x^p-p*b*(m+ε*x) ∈ Q^(e+2*w))
    (h2 : v*y^p-p*d*(m+ε*y) ∈ Q^(e+2*w))
    (hc : y-c*x ∈ Q^(2*w))
    (hfix : v*c^p*b-u*d ∈ Q → v*c^p*b-u*d ∈ Q^e) : v*b-u*d ∈ Q := by
  let J := Q^(e+2*w)
  let K := Q^(2*w)
  let D := v*c^p*b-u*d
  have hpow := raise_error hp he.1 hw hc
  rw [mul_pow] at hpow
  have hlin : D*m+ε*((v*c^p*b)*x-(u*d)*y) ∈ K := by
    apply cancel h0 he
    have h := J.sub_mem (J.sub_mem (Ideal.mul_mem_left _ u h2)
      (Ideal.mul_mem_left _ (v*c^p) h1)) (Ideal.mul_mem_left _ (u*v) hpow)
    convert h using 1
    unfold D
    ring
  have hd' : D ∈ Q := by
    have hx' := hx.pos.mp hw'
    have hy : y ∈ Q := by
      have ht := Ideal.pow_le_pow_right (show 1 ≤ 2*w by omega) hc
      rw [pow_one] at ht
      simpa using Q.add_mem ht (Ideal.mul_mem_left Q c hx')
    have ht := Ideal.pow_le_pow_right (show 1 ≤ 2*w by omega) hlin
    rw [pow_one] at ht
    have h' := Q.sub_mem ht (Ideal.mul_mem_left Q ε (Q.sub_mem
      (Ideal.mul_mem_left Q (v*c^p*b) hx') (Ideal.mul_mem_left Q (u*d) hy)))
    rw [add_sub_cancel_right] at h'
    exact (Ideal.IsPrime.mem_or_mem inferInstance h').resolve_right hm
  have hD : D ∈ K := Ideal.pow_le_pow_right
    (by rw [← hw];exact Nat.mul_le_mul_right _ hp.two_le : 2*w ≤ e) (hfix hd')
  have hlast : ε*(u*d)*(1-c)*x ∈ K := by
    have h3 := K.sub_mem hlin (Ideal.mul_mem_right (m+ε*x) K hD)
    convert K.add_mem h3 (Ideal.mul_mem_left K (ε*(u*d)) hc) using 1
    unfold D
    ring
  have hε' : ε*(u*d) ∉ Q := fun h => (Ideal.IsPrime.mem_or_mem inferInstance
    ((Ideal.IsPrime.mem_or_mem inferInstance h).resolve_left hε)).elim hu hd
  have hcx : (1-c)*x ∈ Q^(w+w) := by
    rw [mul_assoc] at hlast
    apply cancel h0 (unit hε')
    rw [zero_add,← two_mul];exact hlast
  rw [mul_comm] at hcx
  have h1c : 1-c ∈ Q := by
    have ht := Ideal.pow_le_pow_right (show 1 ≤ w from hw') (cancel h0 hx hcx)
    simpa using ht
  have hh := Ideal.mem_of_dvd Q (sub_dvd_pow_sub_pow 1 c p) h1c
  rw [one_pow] at hh
  convert Q.add_mem hd' (Ideal.mul_mem_left Q (v*b) hh) using 1
  ring
end SunSimple
namespace SunSimple
open SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m e w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

include p in
lemma fixed_high (h : ∀ σ : Q.inertia Gal(L/ℚ), σ.val • x = x)
    (hx : x ∈ Q) : x ∈ Q^(Q.ramificationIdx ℤ) := by
  by_cases h0 : x = 0
  · simp [h0]
  have hv := exact_ord Q h0
  exact hv.lower (Nat.le_of_dvd (hv.pos.mpr hx) (fixed_dvd p Q h hv))

lemma point_order (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hidx : p*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (hx : x ∈ Q) : x ∈ Q^w := by
  by_cases h0 : x = 0
  · simp [h0]
  have hv := exact_ord Q h0
  exact hv.lower (Nat.le_of_dvd (hv.pos.mpr hx) (sub_order (p := p) hs hidx hp.out.pos h hv))

lemma ratio (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hidx : p*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (h' : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • y = y)
    (hx : Exact Q x w) (hy : Exact Q y w) :
    ∃ c : 𝓞 L, (∀ σ : Q.inertia Gal(L/ℚ), σ.val • c = c) ∧ y-c*x ∈ Q^(2*w) := by
  obtain ⟨b,hb⟩ := expand hx hy.1 (over_ne p Q)
  obtain ⟨c,hc,hbc⟩ := lift_residue Q b
  refine ⟨c,hc,?_⟩
  have hmem : y-c*x ∈ Q^(w+1) := by
    have hm := Ideal.mul_mem_mul hx.1 hbc
    rw [← pow_succ] at hm
    convert (Q^(w+1)).add_mem hb hm using 1
    ring
  by_cases h0 : y-c*x = 0
  · simp [h0]
  have hv := exact_ord Q h0
  obtain ⟨d,hd⟩ := sub_order (p := p) hs hidx hp.out.pos (by
    intro σ hσ
    rw [smul_sub,smul_mul',h σ hσ,h' σ hσ,hc σ]) hv
  have hlt : w < ord Q (y-c*x) :=
    lt_of_not_ge (fun hn => hv.2 (Ideal.pow_le_pow_right (Nat.succ_le_succ hn) hmem))
  have hd' : 2 ≤ d := by
    by_contra! hn
    have := Nat.mul_le_mul_left w (by omega : d ≤ 1)
    omega
  apply hv.lower
  rw [hd,mul_comm 2]
  exact Nat.mul_le_mul_left _ hd'

lemma constant (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hidx : p*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (hy : x^m-1 ∈ Q) :
    ∃ a : 𝓞 L, (∀ σ : Q.inertia Gal(L/ℚ), σ.val • a = a) ∧ x-a ∈ Q^w ∧
      a^m-1 ∈ Q^(2*w) := by
  obtain ⟨a,ha,hxa⟩ := lift_residue Q x
  refine ⟨a,ha,point_order hs hidx (fun σ hσ => by rw [smul_sub,h σ hσ,ha σ]) hxa,?_⟩
  have hm : a^m-1 ∈ Q := by
    have h1 := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow x a m) hxa
    simpa using Q.sub_mem hy h1
  apply Ideal.pow_le_pow_right (show 2*w ≤ Q.ramificationIdx ℤ from
    hidx ▸ Nat.mul_le_mul_right w hp.out.two_le)
  exact fixed_high (p := p) (by intro σ;rw [smul_sub,smul_pow',smul_one,ha σ]) hm
end SunSimple
namespace SunSimple
open SunTower SunNewton NumberField
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {n p m : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})] {x : 𝓞 L}

omit [NumberField L] hp in
lemma equations (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L)) :
    (n+1 = p*m → x*((x^m-1+1)^p-1) = p*m*(x-1)) ∧
    (n+2 = p*m → (x^m-1+1)^p-1 = p*m*(x-1)) := by
  constructor <;> intro h <;> rw [sub_add_cancel,← pow_mul,mul_comm m,← h,← Nat.cast_mul,← h]
  · rw [mul_sub,← pow_succ',hr];ring
  · rw [hr];push_cast;ring

lemma uniform (hm : ¬ p ∣ m) (hN : n+1 = p*m ∨ n+2 = p*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∉ Q) (hx' : 1-x ∉ Q) :
    ∃ w, 0 < w ∧ p*w = Q.ramificationIdx ℤ ∧ Exact Q (x^m-1) w := by
  let e := Q.ramificationIdx ℤ
  have h0 := over_ne p Q
  have hxi : x-1 ∉ Q := fun h => hx' (by simpa using Q.neg_mem h)
  have ht := ((ram_exact (p := p) Q).mul
    (unit (show (m:𝓞 L) ∉ Q from mt (under_nat (p := p) Q).mp hm)) h0).mul (unit hxi) h0
  rw [add_zero,add_zero] at ht
  have hv : Exact Q ((x^m)^p-1) e := by
    rcases hN with h|h
    · rw [← (equations hr).1 h,sub_add_cancel] at ht
      exact (ht.div (unit hx) h0).2
    rw [← (equations hr).2 h,sub_add_cancel] at ht
    exact ht
  have hd := exact_ord Q (show x^m-1 ≠ 0 from fun h =>
    hv.nz (by rw [sub_eq_zero.mp h,one_pow,sub_self]))
  have hpos : 0 < e := (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hw : 0 < ord Q (x^m-1) := by
    apply hd.pos.mpr
    obtain ⟨c,hc⟩ := expansion_p hp.out (x^m-1)
    rw [sub_add_cancel] at hc
    apply hQ.isPrime.mem_of_pow_mem p
    have hh := hv.pos.mp hpos
    rw [hc] at hh
    exact (Q.add_mem_iff_left (Ideal.mul_mem_right _ _
      (Ideal.mul_mem_right _ _ ((under_nat (p := p) Q).mpr (dvd_refl p))))).mp hh
  refine ⟨_,hw,?_,hd⟩
  rcases raise_step (p := p) (rfl : Q.ramificationIdx ℤ = e) hd hw hv with h|h|h <;>
    change p*ord Q (x^m-1) = e <;> omega
end SunSimple
namespace SunSimple
open SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p n m : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

set_option maxHeartbeats 1000000 in
lemma twins (hm : ¬ p ∣ m) (hN : n+1 = p*m ∨ n+2 = p*m)
    (x : A → 𝓞 L) (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), x (σ • i) = σ.val • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i j : A) (hi : x i ∉ Q) (hi' : 1-x i ∉ Q) (hj : x j ∉ Q) (hj' : 1-x j ∉ Q)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hfix : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ • j = j) :
    x i-x j ∈ Q := by
  let I := Q.inertia Gal(L/ℚ)
  obtain ⟨w,hw,hidx,hx⟩ := uniform hm hN (hr i) hi hi'
  obtain ⟨w',_,hidx',hy⟩ := uniform hm hN (hr j) hj hj'
  have hh := Nat.eq_of_mul_eq_mul_left hp.out.pos (hidx.trans hidx'.symm)
  subst w'
  have hmQ : (m:𝓞 L) ∉ Q := mt (under_nat (p := p) Q).mp hm
  have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hxi (σ : I) (h : σ • i = i) : σ.val • x i = x i := by rw [← he,h]
  have hxj (σ : I) (h : σ • i = i) : σ.val • x j = x j := by rw [← he,hfix σ h]
  obtain ⟨a,ha,hia,ha'⟩ := constant hs hidx hxi (hx.pos.mp hw)
  obtain ⟨b,hb,hjb,hb'⟩ := constant hs hidx hxj (hy.pos.mp hw)
  obtain ⟨c,hc,hc'⟩ := ratio hs hidx (fun σ h => by rw [smul_sub,smul_pow',hxi σ h,smul_one])
    (fun σ h => by rw [smul_sub,smul_pow',hxj σ h,smul_one]) hx hy
  have hia' : x i-a ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hia
  have hjb' : x j-b ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hjb
  have hau : a ∉ Q := fun h => hi (by simpa using Q.add_mem hia' h)
  have hbu : b-1 ∉ Q := fun h => hj' (by simpa using Q.neg_mem (Q.add_mem hjb' h))
  have h1 : (1:𝓞 L) ∉ Q := fun h => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have h0 := over_ne p Q
  have hp' := ram_exact (p := p) Q
  have hab : a-b ∈ Q := by
    rcases hN with hn|hn
    · have h2 := formula_left h0 hp.out hp'.1 hidx hm' hmQ hia ha' rfl hx.1 ((equations (hr i)).1 hn)
      have h3 := formula_left h0 hp.out hp'.1 hidx hm' hmQ hjb hb' rfl hy.1 ((equations (hr j)).1 hn)
      have h4 := SunSimple.compare (ε := -1) (v := b) (b := a-1) h0 hp.out hp' hidx hmQ (by simpa using h1) hau
        hbu hx hw (by simpa [sub_eq_add_neg] using h2) (by simpa [sub_eq_add_neg] using h3)
        hc' (fixed_high (p := p) (fun σ => by
          simp only [smul_sub,smul_mul',smul_pow',smul_one,ha σ,hb σ,hc σ]))
      convert h4 using 1
      ring
    · have h2 := formula_right hp.out hp'.1 hm' hia ha' rfl hx.1 ((equations (hr i)).2 hn)
      have h3 := formula_right hp.out hp'.1 hm' hjb hb' rfl hy.1 ((equations (hr j)).2 hn)
      have h4 := SunSimple.compare (ε := 1) (v := 1) (b := a-1) h0 hp.out hp' hidx hmQ h1 h1
        hbu hx hw (by simpa using h2) (by simpa using h3) hc'
        (fixed_high (p := p) (fun σ => by simp only [smul_sub,smul_mul',smul_pow',smul_one,ha σ,hb σ,hc σ]))
      simpa using h4
  convert Q.sub_mem (Q.add_mem hia' hab) hjb' using 1
  ring
end SunSimple
namespace SunSimple
open SunResidue
open NumberField SunBlocks MulAction Polynomial Finset
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {A : Type}
    [Fintype A] [MulAction Gal(L/ℚ) A]

set_option maxHeartbeats 900000 in
omit [IsGalois ℚ L] in
lemma peripheral {n p m : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hm : ¬ p ∣ m) (hN : n+1 = p*m ∨ n+2 = p*m) (hc : Fintype.card A = n)
    (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L)) :
    let I := Q.inertia Gal(L/ℚ)
    ∀ i, (orbit I i).ncard = p → x i ∉ Q ∧ 1-x i ∉ Q ∧
      ∀ j, x i-x j ∈ Q → j ∈ orbit I i := by
  intro I
  let F := 𝓞 L ⧸ Q
  let : Field F := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let r (i : A) := f (x i)
  have hpQ : (p : 𝓞 L) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
  have hmQ : (m : 𝓞 L) ∉ Q := by
    intro h
    have h' : (m : ℤ) ∈ Ideal.span {(p : ℤ)} :=
      (Ideal.mem_of_liesOver Q _ (m : ℤ)).mpr (by simpa using h)
    exact hm (by exact_mod_cast Ideal.mem_span_singleton.mp h')
  have hpf : (p : F) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpQ
  have hmf : (m : F) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp hmQ
  have hx1 (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  obtain ⟨d,hd⟩ := mod_factor f hpf hN hc x hx hx1 hr
  have hinv (σ : I) (i : A) : r (σ • i) = r i := by
    unfold r
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact Ideal.Quotient.eq.mpr (σ.prop _)
  intro i hi
  have hn (k : A) (hk : r k = 0) : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
    have ht := congrArg f (hr k)
    rw [map_pow,map_sub,map_mul,show f (x k) = 0 from hk,zero_pow (by omega),mul_zero,
      zero_sub,eq_neg_iff_add_eq_zero,zero_add] at ht
    exact Ideal.Quotient.eq_zero_iff_mem.mp ht
  have hi0 : r i ≠ 0 := by
    intro h0
    have hs : (orbit I i).Subsingleton := by
      have hz (k : A) (hk : k ∈ orbit I i) : i = k := by
        obtain ⟨σ,rfl⟩ := hk
        exact hx (unique_zero Q (Nat.succ_pos n) (hn i h0) _ _
          (Ideal.Quotient.eq_zero_iff_mem.mp h0)
          (Ideal.Quotient.eq_zero_iff_mem.mp ((hinv σ i).trans h0)) (hr i) (hr _))
      exact fun _ h _ h' => (hz _ h).symm.trans (hz _ h')
    have hh := Set.ncard_le_one_iff_subsingleton.mpr hs
    omega
  let T := univ.filter fun j => r j = r i
  have hsub : (orbit I i).toFinset ⊆ T := by
    intro j hj
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hj
    exact mem_filter.mpr ⟨mem_univ _,hinv σ i⟩
  rw [Set.ncard_eq_toFinset_card'] at hi
  have hle := card_le_card hsub
  have hv : eval (r i) (∏ j, (X - C (r j))) = 0 := by
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  change (∏ j, (X - C (r j))) * _ = _ at hd
  have ht := congrArg (eval (r i)) hd
  rw [eval_mul,hv,zero_mul,eval_mul,eval_pow,eval_X,eval_pow,eval_sub,
    eval_pow,eval_X,eval_one] at ht
  have hr' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero _ hi0)))
  have hcard : T.card = if r i = 1 then p-2 else p := cluster_card hp2 hmf r hd (r i) hi0 hr'
  have h1 : r i ≠ 1 := by intro h;rw [if_pos h] at hcard;omega
  rw [if_neg h1] at hcard
  refine ⟨mt Ideal.Quotient.eq_zero_iff_mem.mpr hi0,?_,?_⟩
  · intro h
    have hh := (Ideal.Quotient.eq_zero_iff_mem (I := Q)).mpr h
    rw [map_sub,map_one,sub_eq_zero] at hh
    exact h1 hh.symm
  intro j hj
  apply Set.mem_toFinset.mp
  rw [eq_of_subset_of_card_le hsub (by omega)]
  exact mem_filter.mpr ⟨mem_univ _,(Ideal.Quotient.eq.mpr hj).symm⟩
end SunSimple
namespace SunSimple
open SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p : ℕ} {a : A}

lemma one_point (hp : p.Prime) {C : Set A} (hC : IsBlock G C)
    (hc : (orbit G C).ncard = p) {i : A} (hi : i ∈ C) (ho : (orbit G i).ncard = p)
    {j : A} (hj : j ∈ C) (hij : j ∈ orbit G i) : i = j := by
  obtain ⟨hb,he⟩ := cut hC hi
  have hi' : i ∈ C ∩ orbit G i := ⟨hi,mem_orbit_self _⟩
  have h := orbit_sizes hi' Set.inter_subset_right hb
  rw [he,hc,ho] at h
  have h1 : (C ∩ orbit G i).ncard = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_one];exact h.symm)
  exact Set.ncard_le_one_iff_subsingleton.mp h1.le hi' ⟨hj,hij⟩

lemma fixed_block (hp : p.Prime) (hp2 : 2 < p) (ha : (orbit G a).ncard = p-2)
    (hor : ∀ i ∉ orbit G a, (orbit G i).ncard = 1 ∨ (orbit G i).ncard = p)
    (htwin : ∀ i j : A, (orbit G i).ncard = p → (orbit G j).ncard = p →
      (∀ σ : G, σ • i = i → σ • j = j) → j ∈ orbit G i)
    {C : Set A} (hC : IsBlock G C) (hb : 1 < C.ncard)
    {i : A} (hi : i ∈ C) (hi' : i ∉ orbit G a) : (orbit G C).ncard = 1 := by
  have hd := orbit_dvd hC hi
  rcases hor i hi' with ho|ho
  · exact Nat.eq_one_of_dvd_one (ho ▸ hd)
  rw [ho] at hd
  refine ((Nat.dvd_prime hp).mp hd).resolve_right (fun he => ?_)
  have hj (j : A) (hj : j ∈ C) : i = j := by
    have hd' := orbit_dvd hC hj
    rw [he] at hd'
    have hne : j ∉ orbit G a := by
      intro h
      rw [orbit_eq_iff.mpr h,ha] at hd'
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd'
    have ho' := (hor j hne).resolve_left (fun h => hp.not_dvd_one (h ▸ hd'))
    apply one_point hp hC he hi ho hj
    apply htwin i j ho ho'
    intro σ h
    have hσ := hC.smul_eq_of_mem hi (by rw [h];exact hi)
    have hmem : σ • j ∈ C := hσ ▸ (show σ • j ∈ σ • C from Set.smul_mem_smul_set hj)
    exact (one_point hp hC he hj ho' hmem (mem_orbit j σ)).symm
  exact hb.not_ge (Set.ncard_le_one_iff_subsingleton.mpr
    (fun j h k h' => (hj j h).symm.trans (hj k h')))
end SunSimple
namespace SunSimple
open SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] [ht : IsPretransitive G A]
    {p : ℕ} {a : A}

set_option maxHeartbeats 700000 in
lemma force (I : Subgroup G) (hp : p.Prime) (hp3 : 3 < p)
    (ha : (orbit I a).ncard = p-2) (hc : p-2 < Nat.card A) (hn : ¬p ∣ Nat.card A)
    (hor : ∀ i ∉ orbit I a, (orbit I i).ncard = 1 ∨ (orbit I i).ncard = p)
    (hu : ∀ i j : A, (orbit I i).ncard = 1 → (orbit I j).ncard = 1 → i = j)
    (htwin : ∀ i j : A, (orbit I i).ncard = p → (orbit I j).ncard = p →
      (∀ σ : I, σ • i = i → σ • j = j) → j ∈ orbit I i)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) : B = Set.univ := by
  have hfixed := fun {C : Set A} (hC : IsBlock G C) (hb' : 1 < C.ncard) {i : A}
    (hi : i ∈ C) (hi' : i ∉ orbit I a) =>
      fixed_block hp (by omega) ha hor htwin hC.subgroup hb' hi hi'
  have all (T : Set A) (hT : IsBlock G T) (hb' : 1 < T.ncard) {i : A}
      (hi : i ∈ T) (hi' : i ∉ orbit I a) : a ∈ T := by
    have hst := hfixed hT hb' hi hi'
    by_contra hnT
    have hdis (j : A) (hj : j ∈ T) : j ∉ orbit I a := by
      rintro ⟨σ,rfl⟩
      exact hnT ((stable hst σ _).mp hj)
    have hz : ∃ z ∈ T, (orbit I z).ncard = 1 := by
      by_contra! hh
      have hd : p ∣ T.ncard := count T (stable hst)
        (fun j hj => (hor j (hdis j hj)).resolve_left (hh j hj))
      exact hn (hd.trans (hT.ncard_dvd_card ⟨i,hi⟩))
    obtain ⟨z,hz,hz'⟩ := hz
    have hrest (j : A) (hj : j ∉ orbit I a) (hj' : j ≠ z) : (orbit I j).ncard = p :=
      (hor j hj).resolve_left (fun h => hj' (hu j z h hz'))
    have hd : p ∣ (T \ {z}).ncard := by
      refine count _ ?_ (fun j hj => hrest j (hdis j hj.1) hj.2)
      intro σ j
      have hσ : σ • z = z := Set.ncard_le_one_iff_subsingleton.mp hz'.le
        (mem_orbit _ _) (mem_orbit_self _)
      have hf : σ • j = z ↔ j = z := by
        conv_lhs => rhs;rw [← hσ]
        exact (MulAction.injective σ).eq_iff
      simp only [Set.mem_sdiff,stable hst,Set.mem_singleton_iff,hf]
    have hcard := Set.ncard_sdiff_singleton_add_one hz
    have hlarge : p-2 < T.ncard := by
      have := Nat.le_of_dvd (by omega : 0 < (T \ {z}).ncard) hd
      omega
    obtain ⟨g,hg⟩ := ht.exists_smul_eq z a
    let C := g • T
    have hC : IsBlock G C := hT.translate g
    have haC : a ∈ C := ⟨z,hz,hg⟩
    have hzC : z ∉ C := fun h => hnT ((hT.smul_eq_of_nonempty ⟨z,h,hz⟩) ▸ haC)
    have hct : C.ncard = T.ncard := Set.ncard_smul_set _ _
    have hne : ¬ C ⊆ orbit I a := fun h => hlarge.not_ge
      (hct ▸ (Set.ncard_le_ncard h).trans ha.le)
    obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp hne
    have hst' := hfixed hC (by omega) hj hj'
    have hd' := main_orbit (by omega : 2 < p) ha haC hst'
      (fun k hk h => hrest k h (fun h' => hzC (h' ▸ hk)))
    have h3 : p ∣ 3 := by
      rw [show 3 = C.ncard+2 - (T \ {z}).ncard by omega]
      exact Nat.dvd_sub hd' hd
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp3 h3
  have hx : ∃ i, i ∉ orbit I a := by
    by_contra! h
    rw [Set.eq_univ_of_forall h,Set.ncard_univ] at ha
    omega
  obtain ⟨i,hi⟩ := hx
  obtain ⟨T,hT,hiT,hcard⟩ := translate_to hB hb i
  have hbt : 1 < T.ncard := by omega
  have hst := hfixed hT hbt hiT hi
  have hat := all T hT hbt hiT hi
  have htall : T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro j
    by_cases hj : j ∈ orbit I a
    · obtain ⟨σ,rfl⟩ := hj
      exact (stable hst σ a).mpr hat
    obtain ⟨g,hg⟩ := ht.exists_smul_eq i j
    have hj' : j ∈ g • T := ⟨i,hiT,hg⟩
    have hg' := all _ (hT.translate g) (by rw [Set.ncard_smul_set];exact hbt) hj' hj
    exact (hT.smul_eq_of_nonempty ⟨a,hg',hat⟩) ▸ hj'
  rw [htall,Set.ncard_univ] at hcard
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ];exact hcard.le)
end SunSimple
namespace SunSimple
open SunPartitions SunNewton Finset SunFamilies
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise

set_option maxHeartbeats 1500000 in
theorem primitive {n p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : ¬p ∣ m)
    (hN : n+1 = p*m ∨ n+2 = p*m) (hlt : p-2 < n)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : Primitive n := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  change Irreducible f at hi
  by_contra h
  let G := (toPermHom f.Gal A).range
  have ht : IsPretransitive G A := SunBlocks.gal_transitive f hi
  have hn : ∃ B : Set A, IsBlock G B ∧ ¬ IsTrivialBlock B := by
    by_contra! he
    exact h { toIsPretransitive := ht, isTrivialBlock_of_isBlock := fun {B} => he B }
  obtain ⟨B,hB,hnt⟩ := hn
  let L := f.SplittingField
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hi.separable
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  have hnat : Nat.card A = n := Nat.card_eq_fintype_card.trans hc
  have hfull : IsPretransitive Gal(L/ℚ) A := by
    constructor
    intro a b
    obtain ⟨g,hg⟩ := ht.exists_smul_eq a b
    obtain ⟨σ,hσ⟩ := g.prop
    exact ⟨σ,show (toPermHom f.Gal A σ) a = b by rw [hσ]; exact hg⟩
  have hblock : IsBlock Gal(L/ℚ) B := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    intro σ
    exact hB.smul_eq_or_disjoint ⟨_,σ,rfl⟩
  have hb : 1 < B.ncard := by
    by_contra! h'
    exact hnt (Or.inl (Set.ncard_le_one_iff_subsingleton.mp h'))
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,hz,ho⟩ := SunBlocks.reciprocal_data n
  let I := Q.inertia Gal(L/ℚ)
  have hp2 : 2 < p := by omega
  obtain ⟨a,ha,_,hor⟩ := SunResidue.clusters hp2 Q hm hN hc x hx he hr ho
  have hd : ¬p ∣ n := by
    intro hd
    rcases hN with h|h
    · exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp (h ▸ dvd_mul_right p m))
    · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp2
        ((Nat.dvd_add_right hd).mp (h ▸ dvd_mul_right p m))
  have hzero (i : A) (hi : (orbit I i).ncard = 1) : x i ∈ Q := by
    have hne : i ∉ orbit I a := by
      intro h'
      rw [orbit_eq_iff.mpr h',ha] at hi
      omega
    exact ((hor i hne).resolve_right (fun h' => hp.ne_one (h'.symm.trans hi))).1
  have huniq (i j : A) (hi : (orbit I i).ncard = 1) (hj : (orbit I j).ncard = 1) : i = j := by
    have hi' := hzero i hi
    have hn' : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
      have h1 := Ideal.pow_mem_of_mem Q hi' (n+2) (by omega)
      rw [hr] at h1
      have h2 := Q.sub_mem (Ideal.mul_mem_left Q (((n+1 : ℕ) : 𝓞 L)+1) hi') h1
      rwa [sub_sub_cancel] at h2
    exact hx (SunBlocks.unique_zero Q (Nat.succ_pos n) hn' _ _ hi' (hzero j hj) (hr i) (hr j))
  have hf := peripheral hp2 Q hm hN hc x hx he hr ho
  refine hnt (Or.inr (force I hp hp3 ha (by rwa [hnat]) (by rwa [hnat])
    (fun i hi => (hor i hi).imp_left And.right) huniq ?_ hblock hb))
  intro i j hi hj ht
  obtain ⟨hi0,hi1,hi2⟩ := hf i hi
  obtain ⟨hj0,hj1,_⟩ := hf j hj
  exact hi2 j (twins hm hN x (fun σ k => he σ.val k) hr i j hi0 hi1 hj0 hj1 hi ht)
end SunSimple
open SunResultantProof
namespace SunTrace
open Polynomial
variable {K : Type*} [Field K]

private theorem coeff_one_prod (s : Multiset K) (hn : ∀ z ∈ s, z ≠ 0) :
    ((s.map fun z => X-C z).prod : K[X]).coeff 1 =
      ((s.map fun z => X-C z).prod : K[X]).coeff 0 *
        (s.map fun z => -z⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons z s ih =>
    have hz := hn z (Multiset.mem_cons_self _ _)
    have hs := ih (fun x hx => hn x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [mul_coeff_one, mul_coeff_zero]
    simp only [coeff_sub, coeff_X_one, coeff_C, one_ne_zero, ↓reduceIte, sub_zero,
      coeff_X_zero, zero_sub]
    rw [hs]
    have hh : -z * -z⁻¹ = 1 := by rw [neg_mul_neg, mul_inv_cancel₀ hz]
    linear_combination -(((s.map fun z => X-C z).prod : K[X]).coeff 0) * hh

theorem coeff_one_trace {f : K[X]} (hf : f.Splits) (hn : ∀ z ∈ f.roots, z ≠ 0) :
    f.coeff 1 = f.coeff 0 * (f.roots.map fun z => -z⁻¹).sum := by
  conv_lhs => rw [hf.eq_prod_roots]
  conv_rhs => lhs; rw [hf.eq_prod_roots]
  rw [coeff_C_mul, coeff_C_mul, coeff_one_prod _ hn, mul_assoc]
end SunTrace
namespace SunTrace
open Polynomial OeisA217785

private theorem root_bound (n : ℕ) (z : ℂ) (hz : aeval z (polyS n) = 0) :
    1 < ‖z‖^(n+1) * (2*(n:ℝ)+3) := by
  have heval : ((polyS n).map (Int.castRingHom ℂ)).eval z = 0 := by
    simpa [aeval_def, eval_map] using hz
  have hs := congrArg (eval z) (series_sparse ℂ n)
  simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X, eval_C, heval, mul_zero] at hs
  have he : (1:ℂ) = ((n:ℂ)+2)*z^(n+1) - ((n:ℂ)+1)*z^(n+2) := by linear_combination -hs
  have hc (k : ℕ) : ‖((n:ℂ)+k)‖ = (n:ℝ)+k := by
    rw [← Nat.cast_add, Complex.norm_natCast, Nat.cast_add]
  have hle := norm_sub_le (((n:ℂ)+2)*z^(n+1)) (((n:ℂ)+1)*z^(n+2))
  rw [← he, norm_one, norm_mul, norm_mul, norm_pow, norm_pow,
    show ‖(n:ℂ)+2‖ = (n:ℝ)+2 by simpa using hc 2,
    show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by simpa using hc 1, pow_succ ‖z‖ (n+1)] at hle
  have hu := SunResultantProof.root_norm_lt_one n z hz
  have hpos : 0 < ‖z‖^(n+1) := by
    by_contra! h
    have h0 := le_antisymm h (by positivity)
    norm_num [h0] at hle
  have ht := mul_lt_mul_of_pos_left hu
    (mul_pos (show (0:ℝ) < n+1 by positivity) hpos)
  nlinarith

def T (a : ℤ[X]) : ℤ :=
  a.coeff 0 * a.nextCoeff - a.leadingCoeff * a.coeff 1

private theorem trace_sums {K : Type} [Field K] (s : Multiset K) :
    s.sum + (s.map fun z => -z⁻¹).sum = - (s.map fun z => z⁻¹-z).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    linear_combination ih

theorem complex_trace_eq {K : Type} [Field K] {f : K[X]} (hf : f.Splits) (hn : ∀ z ∈ f.roots, z ≠ 0) :
    f.coeff 0 * f.nextCoeff - f.leadingCoeff * f.coeff 1 =
      (f.coeff 0 * f.leadingCoeff) * (f.roots.map fun z => z⁻¹-z).sum := by
  rw [hf.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff, coeff_one_trace hf hn]
  have h := trace_sums f.roots
  linear_combination -f.coeff 0 * f.leadingCoeff * h

theorem real_trace_term_le {z : ℂ} (hz : z ≠ 0) (hr : ‖z‖ ≤ 1) :
    |(z⁻¹-z).re| ≤ ‖z‖⁻¹-‖z‖ := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : 0 < ‖z‖^2 := by positivity
  rw [Complex.sub_re, Complex.inv_re, Complex.normSq_eq_norm_sq]
  have he : z.re / ‖z‖^2 - z.re = z.re * ((1-‖z‖^2)/‖z‖^2) := by
    field_simp
  have hn : 0 ≤ (1-‖z‖^2)/‖z‖^2 := by
    apply div_nonneg _ hsq.le
    nlinarith [sq_nonneg (1-‖z‖), mul_nonneg hp.le (sub_nonneg.mpr hr)]
  rw [he, abs_mul, abs_of_nonneg hn]
  calc
    _ ≤ ‖z‖ * ((1-‖z‖^2)/‖z‖^2) := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) hn
    _ = _ := by field_simp

private theorem real_sum (s : Multiset ℂ) (f : ℂ → ℂ) :
    ((s.map f).sum).re = (s.map (fun z => (f z).re)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp [ih]

private theorem abs_real_sum_le (s : Multiset ℂ) (f b : ℂ → ℝ)
    (h : ∀ z ∈ s, |f z| ≤ b z) : |(s.map f).sum| ≤ (s.map b).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h z (Multiset.mem_cons_self _ _))
      (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))))

private theorem norm_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp [ih]

theorem trace_setup {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n) :
    ∃ s : Multiset ℂ,
      (∀ z ∈ s, 0 < ‖z‖ ∧ ‖z‖ < 1 ∧ 1 < ‖z‖^(n+1)*(2*(n:ℝ)+3)) ∧
      (a.leadingCoeff.natAbs : ℝ) * (s.map norm).prod = 1 ∧
      ((T a).natAbs : ℝ) ≤ (a.leadingCoeff.natAbs : ℝ) *
        (s.map fun z => ‖z‖⁻¹-‖z‖).sum := by
  obtain ⟨b,hb⟩ := ha
  let j := Int.castRingHom ℂ
  let f := a.map j
  have hs : f.Splits := IsAlgClosed.splits _
  have hc : (polyS n).coeff 0 = 1 := by simpa using series_coeff ℤ n 0
  have hunit : IsUnit (a.coeff 0) := isUnit_of_dvd_one
    ⟨b.coeff 0, by simpa [hb, coeff_mul] using hc.symm⟩
  have hu : |(a.coeff 0 : ℝ)| = 1 := by
    rcases Int.isUnit_iff.mp hunit with h|h <;> simp [h]
  have hzero : ∀ z ∈ f.roots, aeval z (polyS n) = 0 := by
    intro z hz
    have he := (mem_roots'.mp hz).2
    have hav : aeval z a = 0 := by simpa [f,j,IsRoot.def,eval_map,aeval_def] using he
    simp [hb,hav]
  have hroot z (hz : z ∈ f.roots) : 1 < ‖z‖^(n+1)*(2*(n:ℝ)+3) :=
    root_bound n z (hzero z hz)
  have hnonzero z (hz : z ∈ f.roots) : z ≠ 0 := by
    intro h
    have hh := hroot z hz
    norm_num [h, pow_succ] at hh
  have hless z (hz : z ∈ f.roots) : ‖z‖ < 1 :=
    SunResultantProof.root_norm_lt_one n z (hzero z hz)
  have hm i : f.coeff i = (a.coeff i : ℂ) := by exact coeff_map ..
  have hl : f.leadingCoeff = (a.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective Int.cast_injective a
  have ht : f.nextCoeff = (a.nextCoeff : ℂ) := by
    unfold nextCoeff
    rw [natDegree_map_eq_of_injective Int.cast_injective]
    split <;> simp [hm]
  have habs (x : ℤ) : |(x : ℝ)| = (x.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  refine ⟨f.roots, fun z hz => ⟨norm_pos_iff.mpr (hnonzero z hz),hless z hz,hroot z hz⟩, ?_, ?_⟩
  · have he := congrArg norm hs.coeff_zero_eq_leadingCoeff_mul_prod_roots
    have h0 : ‖(a.coeff 0 : ℂ)‖ = 1 := by
      rcases Int.isUnit_iff.mp hunit with h|h <;> simp [h]
    rw [hm, h0, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hl,
      Complex.norm_intCast, habs, norm_prod] at he
    exact he.symm
  · have he := congrArg Complex.re (complex_trace_eq hs hnonzero)
    rw [ht, hl, hm, hm] at he
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, mul_zero, zero_mul, sub_zero, zero_add] at he
    rw [real_sum] at he
    have he' : (T a : ℝ) = ((a.coeff 0 : ℝ)*a.leadingCoeff) *
        (f.roots.map fun z => (z⁻¹-z).re).sum := by
      rw [← he, T, Int.cast_sub, Int.cast_mul, Int.cast_mul]
    rw [← habs, he', abs_mul, abs_mul, hu, one_mul, habs]
    exact mul_le_mul_of_nonneg_left
      (abs_real_sum_le _ _ _ (fun z hz => real_trace_term_le (hnonzero z hz) (hless z hz).le))
      (by positivity)

private theorem norm_prod_bounds (s : Multiset ℂ)
    (h : ∀ z ∈ s, 0 < ‖z‖ ∧ ‖z‖ ≤ 1) :
    0 < (s.map norm).prod ∧ (s.map norm).prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    obtain ⟨h1,h2⟩ := h z (Multiset.mem_cons_self _ _)
    obtain ⟨h3,h4⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    exact ⟨mul_pos h1 h3, mul_le_one₀ h2 h3.le h4⟩

private theorem radial_add {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hr1 : r ≤ 1) (ht1 : t ≤ 1) :
    (r⁻¹-r)+(t⁻¹-t) ≤ (r*t)⁻¹-r*t := by
  have hir : 1 ≤ r⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hr).2 (by simpa using hr1)
  have hit : 1 ≤ t⁻¹ := by rw [← one_div]; exact (le_div_iff₀ ht).2 (by simpa using ht1)
  have hh : (1-r)*(1-t) ≤ (r⁻¹-1)*(t⁻¹-1) := by
    by_cases! hr0 : r⁻¹-1 < 1-r
    · have hr2 : r⁻¹ + r < 2 := by linarith
      have h := mul_lt_mul_of_pos_right hr2 hr
      rw [add_mul, inv_mul_cancel₀ hr.ne'] at h
      nlinarith [sq_nonneg (r-1)]
    · by_cases! ht0 : t⁻¹-1 < 1-t
      · have ht2 : t⁻¹ + t < 2 := by linarith
        have h := mul_lt_mul_of_pos_right ht2 ht
        rw [add_mul, inv_mul_cancel₀ ht.ne'] at h
        nlinarith [sq_nonneg (t-1)]
      · exact mul_le_mul hr0 ht0 (by linarith) (by linarith)
  rw [mul_inv_rev, mul_comm t⁻¹ r⁻¹]
  nlinarith only [hh]

private theorem radial_sum_le_product (s : Multiset ℂ)
    (h : ∀ z ∈ s, 0 < ‖z‖ ∧ ‖z‖ ≤ 1) :
    (s.map fun z => ‖z‖⁻¹-‖z‖).sum ≤ (s.map norm).prod⁻¹-(s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    have hz := h z (Multiset.mem_cons_self _ _)
    have hs x (hx : x ∈ s) := h x (Multiset.mem_cons_of_mem hx)
    have hp := norm_prod_bounds s hs
    exact (add_le_add_right (ih hs) _).trans (radial_add hz.1 hp.1 hz.2 hp.2)

theorem trace_natAbs_le {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n) :
    (T a).natAbs ≤ a.leadingCoeff.natAbs^2-1 := by
  obtain ⟨s, hs, hprod, hbound⟩ := trace_setup ha
  let A := (a.leadingCoeff.natAbs : ℝ)
  let P := (s.map norm).prod
  have hr := radial_sum_le_product s (fun z hz => ⟨(hs z hz).1, (hs z hz).2.1.le⟩)
  have hpp : 0 < P := (norm_prod_bounds s (fun z hz => ⟨(hs z hz).1, (hs z hz).2.1.le⟩)).1
  have hAp : P⁻¹ = A := by
    apply (mul_eq_one_iff_inv_eq₀ hpp.ne').1
    rw [mul_comm]
    exact hprod
  have h := hbound.trans (mul_le_mul_of_nonneg_left hr (show 0 ≤ A by positivity))
  change ((T a).natAbs : ℝ) ≤ A*(P⁻¹-P) at h
  rw [hAp, mul_sub, hprod, ← sq] at h
  have hh : ((T a).natAbs : ℝ)+1 ≤ A^2 := by linarith
  have hnat : (T a).natAbs+1 ≤ a.leadingCoeff.natAbs^2 := by dsimp [A] at hh; exact_mod_cast hh
  omega

private theorem radial_log {r C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hc : r⁻¹ ≤ C) :
    r⁻¹-r ≤ (1+C)*(-Real.log r) := by
  have hl := Real.log_le_sub_one_of_pos hr
  have hn : 0 ≤ 1 + r⁻¹ := by positivity
  calc
    r⁻¹-r = (1+r⁻¹)*(1-r) := by field_simp; ring
    _ ≤ (1+C)*(-Real.log r) := by
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith [inv_pos.mpr hr])

private theorem radial_sum_le_log (s : Multiset ℂ) (C : ℝ)
    (h : ∀ z ∈ s, 0 < ‖z‖ ∧ ‖z‖ ≤ 1 ∧ ‖z‖⁻¹ ≤ C) :
    (s.map fun z => ‖z‖⁻¹-‖z‖).sum ≤ (1+C)*(-Real.log (s.map norm).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    have hz := h z (Multiset.mem_cons_self _ _)
    have hs x (hx : x ∈ s) := h x (Multiset.mem_cons_of_mem hx)
    have ht := (norm_prod_bounds s (fun z hz => ⟨(hs z hz).1,(hs z hz).2.1⟩)).1
    rw [Real.log_mul hz.1.ne' ht.ne']
    have hh := add_le_add (radial_log hz.1 hz.2.1 hz.2.2) (ih hs)
    linarith only [hh]

theorem trace_natAbs_le_log {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n)
    (C : ℝ) (hC : 0 < C) (hsize : (C⁻¹)^(n+1)*(2*(n:ℝ)+3) ≤ 1) :
    ((T a).natAbs : ℝ) ≤ (1+C)*(a.leadingCoeff.natAbs : ℝ)*Real.log a.leadingCoeff.natAbs := by
  obtain ⟨s, hs, hprod, hbound⟩ := trace_setup ha
  let A := (a.leadingCoeff.natAbs : ℝ)
  let P := (s.map norm).prod
  have hrad z (hz : z ∈ s) : ‖z‖⁻¹ ≤ C := by
    have hh := hs z hz
    have hl : C⁻¹ ≤ ‖z‖ := by
      by_contra! h
      have h' := pow_le_pow_left₀ (norm_nonneg z) h.le (n+1)
      have h'' := mul_le_mul_of_nonneg_right h' (show 0 ≤ 2*(n:ℝ)+3 by positivity)
      exact (not_le_of_gt hh.2.2) (h''.trans hsize)
    simpa using inv_anti₀ (inv_pos.mpr hC) hl
  have hr := radial_sum_le_log s C (fun z hz => ⟨(hs z hz).1, (hs z hz).2.1.le, hrad z hz⟩)
  have hpp : 0 < P := (norm_prod_bounds s (fun z hz => ⟨(hs z hz).1, (hs z hz).2.1.le⟩)).1
  have hAp : P⁻¹ = A := by
    apply (mul_eq_one_iff_inv_eq₀ hpp.ne').1
    rw [mul_comm]
    exact hprod
  have hl : -Real.log P = Real.log A := by rw [← hAp, Real.log_inv]
  have h := hbound.trans (mul_le_mul_of_nonneg_left hr (show 0 ≤ A by positivity))
  change ((T a).natAbs : ℝ) ≤ A*((1+C)*(-Real.log P)) at h
  rw [hl, mul_left_comm, ← mul_assoc] at h
  exact h

private theorem nextCoeff_mul_int (a b : ℤ[X]) :
    (a*b).nextCoeff = a.nextCoeff*b.leadingCoeff + a.leadingCoeff*b.nextCoeff := by
  rw [← coeff_one_reverse, reverse_mul_of_domain, mul_coeff_one,
    coeff_one_reverse, coeff_one_reverse, coeff_zero_reverse, coeff_zero_reverse, add_comm]

theorem trace_mul (a b : ℤ[X]) :
    SunTrace.T (a*b) =
      (b.coeff 0*b.leadingCoeff)*SunTrace.T a +
      (a.coeff 0*a.leadingCoeff)*SunTrace.T b := by
  simp only [SunTrace.T, mul_coeff_zero, nextCoeff_mul_int, leadingCoeff_mul, mul_coeff_one]
  ring

private theorem nextCoeff_sun {n : ℕ} (hn : 0 < n) : (polyS n).nextCoeff = n := by
  unfold nextCoeff
  rw [SunResultantProof.sunDegree, if_neg (by omega : n ≠ 0)]
  have hh := series_coeff ℤ n (n-1)
  rw [show Int.castRingHom ℤ = RingHom.id ℤ by ext i; simp, map_id,
    if_pos (by omega : n-1≤n)] at hh
  have he : ((n-1 : ℕ) : ℤ)+1=n := by omega
  rwa [he] at hh

theorem trace_sun {n : ℕ} (hn : 0 < n) : SunTrace.T (polyS n) = -((n:ℤ)+2) := by
  have hc (k : ℕ) (hk : k ≤ n) : (polyS n).coeff k = (k:ℤ)+1 := by
    have h := series_coeff ℤ n k
    rw [show Int.castRingHom ℤ = RingHom.id ℤ by ext i; simp, map_id, if_pos hk] at h
    exact h
  rw [SunTrace.T, hc 0 (Nat.zero_le _), hc 1 hn, nextCoeff_sun hn, leadingCoeff,
    SunResultantProof.sunDegree, hc n le_rfl]
  push_cast
  ring
end SunTrace
namespace SunTrace
open Polynomial NumberField
open scoped Classical
variable {A L : Type} [Field L] [NumberField L]

set_option maxHeartbeats 900000 in
lemma data (a : ℤ[X]) (ha : a ≠ 0) (s : Finset A) (hc : s.card = a.natDegree)
    (z : A → L) (hz : Function.Injective z) (hz' : ∀ i : A, z i ≠ 0)
    (h : ∀ i ∈ s, aeval (z i) (a.map (Int.castRingHom ℚ)) = 0)
    (x : A → 𝓞 L) (hxi : ∀ i, (x i : L) = (z i)⁻¹) :
    ∃ y : A → 𝓞 L, (∀ i ∈ s, x i*y i = a.leadingCoeff) ∧
      (T a : 𝓞 L) = (a.coeff 0 : 𝓞 L)*∑ i ∈ s, ((a.leadingCoeff : 𝓞 L)*x i-y i) := by
  have he (i : A) (hi : i ∈ s) : aeval (z i) a = 0 := by
    have hh := h i hi
    rwa [aeval_def,eval₂_map,show (algebraMap ℚ L).comp (Int.castRingHom ℚ) =
      Int.castRingHom L by ext;simp] at hh
  let f := a.map (Int.castRingHom L)
  have hf : f ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr ha
  have hd : f.natDegree = a.natDegree := natDegree_map_eq_of_injective Int.cast_injective a
  have hh : s.val.map z = f.roots := by
    apply Multiset.eq_of_le_of_card_le
    · apply (Multiset.le_iff_subset (Multiset.Nodup.map hz s.nodup)).mpr
      intro u hu
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hu
      apply (mem_roots hf).mpr
      simpa [IsRoot.def,f,eval_map,aeval_def] using he i hi
    · rw [Multiset.card_map,← Finset.card_def,hc,← hd]
      exact card_roots' _
  have hsp : f.Splits := splits_iff_card_roots.mpr (by
    rw [← hh,Multiset.card_map,← Finset.card_def,hc,hd])
  have hn : ∀ r ∈ f.roots, r ≠ 0 := by
    rw [← hh]
    intro r hr
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hr
    exact hz' i
  have hval : ∀ i : A, ∃ y : 𝓞 L, (y : L) = if i ∈ s then a.leadingCoeff * z i else 0 := by
    intro i
    by_cases hi : i ∈ s
    · exact ⟨⟨_,isIntegral_leadingCoeff_smul a (z i) (he i hi)⟩,by simp [hi,Algebra.smul_def]⟩
    exact ⟨0,by simp [hi]⟩
  choose y hy0 using hval
  have hy (i : A) (hi : i ∈ s) := (hy0 i).trans (if_pos hi)
  refine ⟨y,fun i hi => ?_,?_⟩
  · apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_mul,map_intCast]
    change (x i : L)*(y i : L) = _
    rw [hxi,hy i hi,mul_left_comm,inv_mul_cancel₀ (hz' i),mul_one]
  have hnext : f.nextCoeff = (a.nextCoeff : L) := by
    unfold nextCoeff
    rw [hd]
    split <;> simp [f,coeff_map]
  have ht := complex_trace_eq hsp hn
  have hlead : f.leadingCoeff = (a.leadingCoeff : L) :=
    leadingCoeff_map_of_injective Int.cast_injective a
  have hcoeff (k) : f.coeff k = (a.coeff k : L) := coeff_map ..
  rw [hcoeff,hnext,hlead,hcoeff,← hh,Multiset.map_map] at ht
  apply FaithfulSMul.algebraMap_injective (𝓞 L) L
  rw [map_intCast,map_mul,map_intCast,map_sum,T,Int.cast_sub,Int.cast_mul,Int.cast_mul,ht,mul_assoc]
  congr 1
  change (a.leadingCoeff : L) * (∑ i ∈ s, ((z i)⁻¹-z i)) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sub,map_mul,map_intCast]
  change _ = (a.leadingCoeff : L)*(x i : L)-(y i : L)
  rw [hxi,hy i hi,mul_sub]
end SunTrace
namespace SunTrace
open MulAction Finset
open scoped Classical
variable {G A K : Type} [Group G] [Fintype A] [MulAction G A] [Field K]
  {p : ℕ} [CharP K p]

lemma orbit_sum (s : Set A) (u : A → K)
    (hinv : ∀ (σ : G) (i : A), σ • i ∈ s ↔ i ∈ s)
    (hu : ∀ (σ : G) (i : A), u (σ • i) = u i)
    (hc : ∀ i ∈ s, u i ≠ 0 → p ∣ (orbit G i).ncard) :
    ∑ i ∈ s.toFinset, u i = 0 := by
  induction s using WellFounded.induction (measure (fun t : Set A => t.ncard)).wf with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    have hsub : orbit G a ⊆ s := by
      rintro _ ⟨σ,rfl⟩
      exact (hinv σ a).mpr ha
    have hlt : s \ orbit G a ⊂ s :=
      ⟨Set.sdiff_subset,fun h => (h ha).2 (mem_orbit_self _)⟩
    have h0 : ∑ i ∈ (orbit G a).toFinset, u i = 0 := by
      rw [sum_congr rfl (g := fun _ => u a) (by
        intro i hi
        obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hi
        exact hu σ a),sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card']
      by_cases hh : u a = 0
      · rw [hh,mul_zero]
      rw [(CharP.cast_eq_zero_iff K p _).mpr (hc a ha hh),zero_mul]
    have hs : (orbit G a).toFinset ⊆ s.toFinset := by simpa using hsub
    rw [← sum_sdiff hs,h0,add_zero]
    refine Eq.trans (sum_congr ?_ (fun i _ => rfl)) (ih _ (Set.ncard_lt_ncard hlt) ?_ (fun i hi => hc i hi.1))
    · ext;simp
    intro σ i
    have h : σ • i ∈ orbit G a ↔ i ∈ orbit G a := by
      rw [← orbit_eq_iff,orbit_smul,orbit_eq_iff]
    simp only [Set.mem_sdiff,hinv,h]
end SunTrace
namespace SunTrace
open SunNewton SunWindow Polynomial OeisA217785 SunResultantProof MulAction NumberField
open scoped Classical
open SunBasic

set_option maxHeartbeats 1400000 in
theorem local_dvd {n p : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n)
    (hp : p.Prime) (hN : p ∣ n+1 ∨ p ∣ n+2) (hl : ¬ p ∣ a.leadingCoeff.natAbs) :
    p ∣ (T a).natAbs := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let L := f.SplittingField
  let A := f.rootSet L
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,_,hxi,he,hr,_⟩ := reciprocal_identified n
  obtain ⟨S,hcard,hroot,hstab⟩ := divisor_set hs (Polynomial.map_dvd _ ha)
  rw [natDegree_map_eq_of_injective Int.cast_injective] at hcard
  have hn (i : A) : i.val ≠ 0 := by
    intro h
    have ht := (mem_rootSet.mp i.prop).2
    rw [h,SunTame.series_values n |>.1] at ht
    exact one_ne_zero ht
  have hz (i : A) (hi : i ∈ S) : x i ∉ Q :=
    misses a hl i.val (hn i) (hroot i hi) (x i) (hxi i)
  have ha0 : a ≠ 0 := by intro h;apply hl; simp [h]
  obtain ⟨y,hy,ht⟩ := data a ha0 S hcard (fun i : A => i.val) Subtype.val_injective hn hroot x hxi
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let q := Ideal.Quotient.mk Q
  have hpf : (p : K) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hpf
  let I := Q.inertia Gal(L/ℚ)
  let r (i : A) := q (x i)
  let u (i : A) := r i-(r i)⁻¹
  have hi (σ : I) (i : A) : r (σ • i) = r i := by
    unfold r
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact Ideal.Quotient.eq.mpr (σ.prop _)
  have hu (i : A) (his : i ∈ S) (hh : u i ≠ 0) : p ∣ (orbit I i).ncard := by
    apply away hN x he hr i (hz i his)
    intro hm
    have hr1 : r i = 1 := by
      have hx' := Ideal.Quotient.eq_zero_iff_mem.mpr hm
      rw [map_sub,map_one] at hx'
      exact (sub_eq_zero.mp hx').symm
    exact hh (by simp [u,hr1])
  have hsum : ∑ i ∈ S, u i = 0 := by
    have hs := orbit_sum (G := I) (p := p) (S : Set A) u (fun σ i => hstab σ.val i)
      (fun σ i => by simp only [u,hi]) hu
    simpa using hs
  have hq : (T a : K) = 0 := by
    have h := congrArg q ht
    rw [map_intCast,map_mul,map_sum] at h
    rw [h]
    suffices ∑ i ∈ S, q ((a.leadingCoeff : 𝓞 L)*x i-y i) = (a.leadingCoeff : K) * ∑ i ∈ S, u i by
      rw [this,hsum,mul_zero,mul_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi' => ?_
    have hy' := congrArg q (hy i hi')
    rw [map_mul,map_intCast] at hy'
    have hne : q (x i) ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp (hz i hi')
    unfold u r
    rw [map_sub,map_mul,map_intCast,mul_sub,← hy',mul_right_comm (q (x i)) (q (y i)) (q (x i))⁻¹,
      mul_inv_cancel₀ hne,one_mul]
  simpa using Int.natAbs_dvd_natAbs.mpr ((CharP.intCast_eq_zero_iff K p _).mp hq)
end SunTrace
namespace SunTrace
open Polynomial OeisA217785 SunResultantProof SunWindow
variable {n A B : ℕ}

lemma product_dvd {m t : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ t) :
    (∏ p ∈ m.primeFactors, p) ∣ t := by
  apply Finset.prod_primes_dvd
  · exact fun p hp => (Nat.prime_of_mem_primeFactors hp).prime
  exact fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

lemma trace_ne_zero {a b : ℤ[X]} (hn : 1 ≤ n) (hab : polyS n = a*b)
    (ha : 3 ≤ a.leadingCoeff.natAbs) (hAB : a.leadingCoeff.natAbs*b.leadingCoeff.natAbs = n+1) :
    (T a).natAbs ≠ 0 := by
  intro ht
  have ht0 := Int.natAbs_eq_zero.mp ht
  have he := trace_sun hn
  rw [hab,trace_mul,ht0,mul_zero,zero_add] at he
  have h : a.leadingCoeff ∣ -((n:ℤ)+2) := by
    rw [← he,mul_assoc]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hd := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_neg,show (n:ℤ)+2 = ((n+2:ℕ):ℤ) by push_cast;rfl,Int.natAbs_natCast] at hd
  have h1 : a.leadingCoeff.natAbs ∣ n+1 := ⟨_,hAB.symm⟩
  have h2 := Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h1).mp hd)
  omega

lemma two_bound (hn : 3 ≤ n) : (2:ℝ)⁻¹^(n+1)*(2*(n:ℝ)+3) ≤ 1 := by
  rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    linarith

lemma necessary {a b : ℤ[X]} (hn : 1 ≤ n) (hab : polyS n = a*b)
    (ha : 3 ≤ a.leadingCoeff.natAbs) (hb : 3 ≤ b.leadingCoeff.natAbs)
    (hAB : a.leadingCoeff.natAbs*b.leadingCoeff.natAbs = n+1)
    (hc : a.leadingCoeff.natAbs.Coprime b.leadingCoeff.natAbs) :
    let A := a.leadingCoeff.natAbs
    let B := b.leadingCoeff.natAbs
    let R := (∏ p ∈ B.primeFactors, p) * ∏ p ∈ (n+2).primeFactors, p
    R ∣ (T a).natAbs ∧ 0 < (T a).natAbs ∧ (T a).natAbs < A^2 ∧
      ((T a).natAbs : ℝ) ≤ 3 * A * Real.log A := by
  intro A B R
  have had : a ∣ polyS n := ⟨b,hab⟩
  have hco : (n+1).Coprime (n+2) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hB : B ∣ n+1 := ⟨_,hAB.symm.trans (mul_comm ..)⟩
  have hA : A ∣ n+1 := ⟨_,hAB.symm⟩
  have hbm := hco.coprime_dvd_left hB
  have ham := hco.coprime_dvd_left hA
  have hr : R ∣ (T a).natAbs := by
    apply ((hbm.coprime_dvd_left (Nat.prod_primeFactors_dvd _)).coprime_dvd_right
      (Nat.prod_primeFactors_dvd _)).mul_dvd_of_dvd_of_dvd
    · apply product_dvd
      intro p hp hd
      exact local_dvd had hp (Or.inl (hd.trans hB)) (hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_right hd).symm)
    · apply product_dvd
      intro p hp hd
      exact local_dvd had hp (Or.inr hd) (hp.coprime_iff_not_dvd.mp (ham.coprime_dvd_right hd).symm)
  have ht := Nat.pos_of_ne_zero (trace_ne_zero hn hab ha hAB)
  refine ⟨hr,ht,?_,?_⟩
  · have := trace_natAbs_le had
    unfold A
    omega
  have h3 : 3 ≤ n := by have := Nat.mul_le_mul ha hb;omega
  simpa only [show (1:ℝ)+2 = 3 by norm_num] using trace_natAbs_le_log had 2 (by norm_num) (two_bound h3)
end SunTrace
namespace SunTrace
open Polynomial OeisA217785 SunResultantProof
variable {n A B R : ℕ}
end SunTrace
namespace SunFrob
open Equiv Equiv.Perm Finset Polynomial OeisA217785 MulAction
open scoped Classical

lemma four_root {K : Type} [Field K] [CharP K 7] (x : K)
    (hx : x ≠ 1) (he : x^6 = ((6 : ℕ) : K)*x - ((5 : ℕ) : K)) : x^49 ≠ x := by
  intro h
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h7 : (7:K) = 0 := by simpa using CharP.cast_eq_zero K 7
  have hf : x^6 + x - 2 = 0 := by
    norm_num at he
    linear_combination he + (x-1)*h7
  have h₁ : x^7 = 2*x-x^2 := by linear_combination x*hf
  have ht : 2*(2*x-x^2)-(2*x-x^2)^2 = x := by
    rw [show 49=7*7 by decide,pow_mul,h₁,sub_pow_char,mul_pow,show (x^2)^7 = (x^7)^2 from
      by rw [← pow_mul,← pow_mul,mul_comm],h₁] at h
    linear_combination h - 18*(2*x-x^2)*h7
  apply hx
  linear_combination (x^2+4*x+4)*hf + (x^4+x^3+2*x^2+5*x+4)*ht -
    (x^7+x^4-x^3-x^2+x-1)*h7

lemma four_perm {A : Type} [Fintype A] (hc : Fintype.card A = 4) (σ : Perm A)
    (h : ∀ i, (σ^2) i ≠ i) :
    σ.IsCycleOn (univ : Finset A) := by
  have hf (i : A) : σ i ≠ i := fun e => (h i) (pow_apply_eq_self_of_apply_eq_self e 2)
  have hmem (i : A) : i ∈ (σ.cycleOf i).support :=
    (mem_support_cycleOf_iff' (hf i)).mpr (SameCycle.refl _ _)
  have hl (i : A) : 3 ≤ (σ.cycleOf i).support.card := by
    have hv := (σ.isCycleOn_support_cycleOf i).pow_card_apply (hmem i)
    have hh := card_pos.mpr (show (σ.cycleOf i).support.Nonempty from ⟨_,hmem i⟩)
    by_contra! ht
    interval_cases hn : (σ.cycleOf i).support.card
    · exact hf i (by simpa [hn] using hv)
    · exact (h i) (by simpa [hn] using hv)
  refine ⟨by simp,fun i _ j _ => ?_⟩
  have ha := card_union_add_card_inter (σ.cycleOf i).support (σ.cycleOf j).support
  have hb := card_le_univ ((σ.cycleOf i).support ∪ (σ.cycleOf j).support)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((σ.cycleOf i).support ∩ (σ.cycleOf j).support).card
    by have := hl i;have := hl j;omega)
  exact ((mem_support_cycleOf_iff' (hf i)).mp (mem_inter.mp hk).1).trans
    ((mem_support_cycleOf_iff' (hf j)).mp (mem_inter.mp hk).2).symm

theorem four :
    let f := (polyS 4).map (Int.castRingHom ℚ)
    ∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y := by
  obtain ⟨hc,σ,hσ,K,hK,hpK,x,_,hu,hx,hf⟩ := lift (n := 4) (p := 7) (by decide) (by decide) (by decide)
  apply SunCycles.lift_cycle hσ
  apply four_perm hc
  intro i h
  exact four_root (x i) (hu i) (hx i) ((hf 2 i).symm.trans (congrArg x h))
end SunFrob
namespace SunTrace
open Polynomial OeisA217785 SunFamilies SunPower
variable {n : ℕ}
end SunTrace
namespace SunDensity
open Polynomial OeisA217785 SunFamilies SunTrace
variable {n t u : ℕ}

def Good (n : ℕ) : Prop :=
  Irreducible ((polyS n).map (Int.castRingHom ℚ)) ∧ {p | Witness n p}.Infinite
end SunDensity
namespace SunDensity
open Polynomial OeisA217785 SunFamilies SunTrace
variable {n t u X : ℕ}
end SunDensity
namespace SunDensity
open Finset
open scoped Classical
variable {X K : ℕ}
end SunDensity
namespace SunDensity
open Finset
variable {X K : ℕ}
end SunDensity
namespace SunDensity
open Filter Topology Finset
open scoped Classical
end SunDensity
namespace SunLayer
open SunSimple SunNewton Finset
variable {R : Type} [CommRing R] {Q : Ideal R} {p e s w : ℕ} {x y : R}

lemma shift (hp : p.Prime) (a b : R) :
    ∃ c : R, a^p-b^p = (a-b)^p + p*(a-b)*(b^(p-1)+(a-b)*c) := by
  let z := a-b
  let f (k : ℕ) := z^k*b^(p-k)*(p.choose k : R)
  have h := taylor b z hp.two_le
  rw [show b+z=a by unfold z;ring] at h
  have hi : Icc 2 p = insert p (Ico 2 p) := by
    ext k
    simp only [mem_Icc,mem_insert,mem_Ico]
    have := hp.two_le
    omega
  have hd : (p:R)*z^2 ∣ ∑ k ∈ Ico 2 p, f k := by
    apply Finset.dvd_sum
    intro k hk
    obtain ⟨hk,hk'⟩ := mem_Ico.mp hk
    have hc : (p:R) ∣ (p.choose k:R) := by
      obtain ⟨t,ht⟩ := hp.dvd_choose_self (by omega) hk'
      exact ⟨t,by rw [ht,Nat.cast_mul]⟩
    unfold f
    rw [mul_comm _ (p.choose k : R)]
    exact mul_dvd_mul hc (dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _)
  obtain ⟨c,hc⟩ := hd
  refine ⟨c,?_⟩
  change ∑ k ∈ Icc 2 p, f k = _ at h
  rw [hi,sum_insert (by simp),hc,show f p = z^p by simp [f]] at h
  change _ = z^p + p*z*(b^(p-1)+z*c)
  linear_combination -h

lemma near_pow (hp : p.Prime) (he : (p:R) ∈ Q^e) (h : x-y ∈ Q^s) :
    x^p-y^p-(x-y)^p ∈ Q^(e+s) := by
  obtain ⟨c,hc⟩ := shift hp x y
  rw [hc,add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (mem_mul he h)

lemma pow_error (hp : p.Prime) (he : (p:R) ∈ Q^e) (h : x-y ∈ Q^s)
    (h1 : w ≤ p*s) (h2 : w ≤ e+s) : x^p-y^p ∈ Q^w := by
  have hh := Ideal.pow_le_pow_right h2 (near_pow hp he h)
  simpa using (Q^w).add_mem hh (Ideal.pow_le_pow_right h1 (mem_pow h p))

lemma pow_close (h : x-y ∈ Q^s) (m : ℕ) : x^m-y^m ∈ Q^s :=
  Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow x y m) h

lemma unit_diff (hx : x-1 ∈ Q^s) (m : ℕ) : x^m-1 ∈ Q^s := by
  simpa using pow_close hx m
end SunLayer
namespace SunLayer
open SunSimple SunNewton Finset
variable {R : Type} [CommRing R] {Q : Ideal R} {p e s w : ℕ} {x y : R}

lemma pow_improve (hx : x ∈ Q^w) (hy : y ∈ Q^w) (h : x-y ∈ Q^s) {m : ℕ}
    (hm : 2 ≤ m) : x^m-y^m ∈ Q^(s+w) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h1 := mem_mul (pow_close h l) hx
  have h2 := mem_mul h (Ideal.pow_mem_of_mem _ hy l (by omega))
  convert (Q^(s+w)).add_mem h1 h2 using 1
  rw [pow_succ,pow_succ]
  ring
variable [IsDedekindDomain R] [hQ : Q.IsMaximal]
end SunLayer
namespace SunLayer
open SunSimple SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p e w : ℕ} {x y : R}
end SunLayer
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s w k m : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y : 𝓞 L}

include p in
lemma rounded_point (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 0 < s)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (hx : x ∈ Q^(k*w+1)) : x ∈ Q^((k+1)*w) := by
  by_cases h0 : x = 0
  · simp [h0]
  have hv := exact_ord Q h0
  obtain ⟨d,hd⟩ := sub_order (p := p) hs hidx hs0 h hv
  have hlt : k*w < ord Q x :=
    lt_of_not_ge (fun hn => hv.2 (Ideal.pow_le_pow_right (Nat.succ_le_succ hn) hx))
  have hk : k < d := by
    by_contra! h'
    exact hlt.not_ge (by rw [hd,mul_comm];exact Nat.mul_le_mul_right _ h')
  apply hv.lower
  rw [hd,mul_comm w]
  exact Nat.mul_le_mul_right _ hk

include p in
lemma approx (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 0 < s)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (h' : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • y = y)
    (hx : Exact Q x (k*w)) (hy : y ∈ Q^(k*w)) :
    ∃ c : 𝓞 L, (∀ σ : Q.inertia Gal(L/ℚ), σ.val • c = c) ∧ y-c*x ∈ Q^((k+1)*w) := by
  obtain ⟨b,hb⟩ := expand hx hy (over_ne p Q)
  obtain ⟨c,hc,hbc⟩ := lift_residue Q b
  refine ⟨c,hc,rounded_point (p := p) hs hidx hs0 (fun σ hσ => ?_) ?_⟩
  · rw [smul_sub,smul_mul',h σ hσ,h' σ hσ,hc σ]
  have hm := Ideal.mul_mem_mul hx.1 hbc
  rw [← pow_succ] at hm
  convert (Q^(k*w+1)).add_mem hb hm using 1
  ring

include p in
lemma anchor (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 2 ≤ s)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (hy : x^m-1 ∈ Q) :
    ∃ a : 𝓞 L, (∀ σ : Q.inertia Gal(L/ℚ), σ.val • a = a) ∧ x-a ∈ Q^w ∧
      a^m-1 ∈ Q^(2*w) := by
  obtain ⟨a,ha,hxa⟩ := lift_residue Q x
  refine ⟨a,ha,?_,?_⟩
  · simpa using rounded_point (p := p) (k := 0) hs hidx (by omega)
      (x := x-a) (fun σ hσ => by rw [smul_sub,h σ hσ,ha σ]) (by simpa)
  have hm : a^m-1 ∈ Q := by
    have h1 := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow x a m) hxa
    simpa using Q.sub_mem hy h1
  apply Ideal.pow_le_pow_right (show 2*w ≤ Q.ramificationIdx ℤ from
    hidx ▸ Nat.mul_le_mul_right w hs0)
  exact fixed_high (p := p) (by intro σ;rw [smul_sub,smul_pow',smul_one,ha σ]) hm
end SunLayer
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] {P : Ideal R} {a b : R} {w k p : ℕ}

lemma pow_scale (ha : a ∈ P^w) (hb : b ∈ P^w) (hd : a-b ∈ P^(w+1)) (k : ℕ) :
    a^k-b^k ∈ P^(k*w+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mem_mul ih ha
    have h2 := mem_mul (mem_pow hb k) hd
    rw [show k*w+1+w = (k+1)*w+1 by ring] at h1
    rw [show k*w+(w+1) = (k+1)*w+1 by ring] at h2
    convert (P^((k+1)*w+1)).add_mem h1 h2 using 1
    rw [pow_succ,pow_succ]
    ring

lemma prime_field {F : Type} [Field F] [hp : Fact p.Prime] [CharP F p]
    (z : F) (hz : z^(p*(p-1)) = 1) : ∃ c : ℕ, (c:F) = z ∧ (c:F) ≠ 0 := by
  have h : z^(p-1) = 1 := by
    have h' : (z^(p-1)-1)^p = 0 := by
      rw [sub_pow_char,one_pow,← pow_mul,mul_comm (p-1),hz,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h')
  have h1 : z^p = z := by
    calc
      _ = z^(p-1+1) := by rw [Nat.sub_add_cancel hp.out.pos]
      _ = _ := by rw [pow_succ,h,one_mul]
  obtain ⟨i,hi⟩ := (mem_bot_iff_intCast p F).mp ((Subfield.mem_bot_iff_pow_eq_self F p).mpr h1)
  obtain ⟨c,hc⟩ := ZMod.natCast_zmod_surjective (i : ZMod p)
  have hc' := congrArg (ZMod.castHom (m := p) dvd_rfl F) hc
  rw [map_natCast,map_intCast,hi] at hc'
  refine ⟨c,hc',?_⟩
  rw [hc']
  intro h0
  have := hp.out.two_le
  rw [h0,zero_pow (by omega : p-1 ≠ 0)] at h
  exact zero_ne_one h
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y : 𝓞 L}
end SunLayer
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y : 𝓞 L}
end SunLayer
namespace SunLayer
open SunSimple SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p m e w : ℕ} {x y a b c d u v u' v' Y Z : R}
end SunLayer
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y : 𝓞 L}

omit [IsGalois ℚ L] [Q.IsMaximal] in
lemma invariant_nat (m : ℕ) (σ : Q.inertia Gal(L/ℚ)) : σ.val • (m:𝓞 L) = (m:𝓞 L) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ,smul_add,smul_one,ih]
end SunLayer
namespace SunLayer
open SunSimple SunTower SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p m e w : ℕ} {x y a u : R}
end SunLayer
namespace SunLayer
open SunSimple
open SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p n m : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]
end SunLayer
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}
end SunLayer
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}
open Polynomial Finset SunResidue
end SunLayer
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}
open Finset

omit [IsGalois ℚ L] [NumberField L] hp in
lemma slope (hm : ¬ p ∣ m) (hx : x ∉ Q) (hy : x-y ∈ Q) :
    (∑ k ∈ range m, x^k * y^(m-1-k)) ∉ Q := by
  let f := Ideal.Quotient.mk Q
  have hx' : f x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hx
  have hm' : f m ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp (mt (under_nat (p := p) Q).mp hm)
  intro h
  have h' : f (∑ k ∈ range m, x^k * y^(m-1-k)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  have he : f x = f y := Ideal.Quotient.eq.mpr hy
  simp only [map_sum,map_mul,map_pow,← he,geom_sum₂_self,← map_natCast f] at h'
  exact mul_ne_zero hm' (pow_ne_zero _ hx') h'

omit [IsGalois ℚ L] [Q.IsMaximal] [NumberField L] [Fintype A] in
lemma prod_lower (s : Finset A) (v : A → 𝓞 L) (h : ∀ j ∈ s, v j ∈ Q^w) :
    (∏ j ∈ s, v j) ∈ Q^(s.card*w) := by
  have ht := Ideal.prod_mem_prod (I := fun _ => Q^w) (x := v) h
  rwa [prod_const,← pow_mul,mul_comm w] at ht
end SunLayer
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}
section
variable {G B : Type} [Group G] [Finite B] [MulAction G B] {T : Set B} {a b : B} {D : ℕ}
end
end SunLayer
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

lemma arithmetic (hm : ¬p ∣ m) (hN : n+1 = p^2*m ∨ n+2 = p^2*m) :
    (p ∣ n+1 ∨ p ∣ n+2) ∧ ((n+2)*(n+1)).factorization p = 2 := by
  have hd : p ∣ p^2*m := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  have hf : (p^2*m).factorization p = 2 := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero)
      (by rintro rfl;simp at hm),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hm,
      add_zero,hp.out.factorization_pow,Finsupp.single_eq_same]
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
  rcases hN with h|h
  · have hd' : p ∣ n+1 := h ▸ hd
    have hnd : ¬p ∣ n+2 := fun ha => hp.out.not_dvd_one ((Nat.dvd_add_right hd').mp ha)
    exact ⟨Or.inl hd',by rw [Nat.factorization_eq_zero_of_not_dvd hnd,zero_add,h,hf]⟩
  have hd' : p ∣ n+2 := h ▸ hd
  have hnd : ¬p ∣ n+1 := fun ha => hp.out.not_dvd_one ((Nat.dvd_add_right ha).mp hd')
  exact ⟨Or.inr hd',by rw [Nat.factorization_eq_zero_of_not_dvd hnd,add_zero,h,hf]⟩

omit [IsGalois ℚ L] [Q.IsMaximal] [Fintype A] in
lemma orbit_close (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    {j : A} (hj : j ∈ orbit (Q.inertia Gal(L/ℚ)) i) : x j-x i ∈ Q := by
  obtain ⟨σ,rfl⟩ := hj
  rw [show x (σ • i) = σ.val • x i from he _ _]
  exact σ.prop _

include p in
lemma orbit_width {D : ℕ} (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hw : 0 < w) (hx : Exact Q (x i^m-1) w) (hi : D*w = Q.ramificationIdx ℤ) :
    D ∣ (orbit (Q.inertia Gal(L/ℚ)) i).ncard := by
  have hh := orbit_order p Q (fun j => x j^m - 1) (by
    intro σ j;rw [he,smul_sub,smul_pow',smul_one]) i hx
  rw [← hi] at hh
  exact Nat.dvd_of_mul_dvd_mul_right hw hh
end SunLayer
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}
end SunLayer
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}
end SunLayer
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}
open Finset

omit [IsGalois ℚ L] in
include p in
lemma first_order (hx : Exact Q x w) (hy : y ∈ Q^w)
    (σ : Q.inertia Gal(L/ℚ)) (hσ : σ.val • x = x) :
    y-σ.val • y ∈ Q^(w+1) := by
  obtain ⟨b,hb⟩ := expand hx hy (over_ne p Q)
  have ht := SunLift.preserves σ _ hb
  rw [smul_sub,smul_mul',hσ] at ht
  have hh := Ideal.mul_mem_mul hx.1 (σ.prop b)
  rw [← pow_succ] at hh
  convert (Q^(w+1)).sub_mem ((Q^(w+1)).sub_mem hb ht) hh using 1
  ring

omit [IsGalois ℚ L] [NumberField L] [Q.IsMaximal] [MulAction Gal(L/ℚ) A] [Fintype A] in
lemma tight (S : Finset A) (v : A → 𝓞 L)
    (hv : ∀ i ∈ S, v i ∈ Q^w) (ht : Exact Q (∏ i ∈ S, v i) (S.card*w))
    (i : A) (hi : i ∈ S) : v i ∉ Q^(w+1) := by
  intro h
  have hh := mem_mul h (prod_lower (S.erase i) v (fun j hj => hv j (mem_erase.mp hj).2))
  rw [mul_prod_erase _ _ hi,show w+1+(S.erase i).card*w = S.card*w+1 by
    conv_rhs => rw [← card_erase_add_one hi]
    ring] at hh
  exact ht.2 hh

set_option maxHeartbeats 700000 in
include p in
lemma action {s t : ℕ} {S : Set A} {j : A}
    (ht : S.ncard = t) (htp : ¬ p ∣ t) (ht0 : 0 < t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ k ∈ S, Exact Q (y k) w) (hj : j ∈ S)
    (hi : Exact Q (y i) w) (σ : Q.inertia Gal(L/ℚ)) (hσ : σ • i = i)
    (hσ' : σ • j ∈ S) : σ • j = j := by
  have hd := inner (p := p) ht htp ht0 hsize hidx hs hw y he hy hj
  let T := S.toFinset.erase j
  have ht' : T.card = t-1 := by
    rw [card_erase_of_mem (Set.mem_toFinset.mpr hj),← ht,Set.ncard_eq_toFinset_card']
  rw [← ht'] at hd
  have hl (k : A) (hk : k ∈ T) : y j-y k ∈ Q^w :=
    (Q^w).sub_mem (hy j hj).1 (hy k (Set.mem_toFinset.mp (mem_erase.mp hk).2)).1
  by_contra hn
  apply tight T (fun k => y j-y k) hl hd (σ • j) (mem_erase.mpr ⟨hn,Set.mem_toFinset.mpr hσ'⟩)
  rw [he]
  exact first_order (p := p) hi (hy j hj).1 σ (by rw [← he,hσ])
end SunLayer
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}
section
variable {G B : Type} [Group G] [Fintype B] [MulAction G B] {C : Set B} {a : B}

lemma mass (hC : IsBlock G C) (ha : a ∈ C) :
    (orbit G a).ncard = (orbit G C).ncard * (C ∩ orbit G a).ncard := by
  obtain ⟨hb,he⟩ := cut hC ha
  have ha' : a ∈ C ∩ orbit G a := ⟨ha,mem_orbit_self _⟩
  rw [← he]
  exact orbit_sizes ha' Set.inter_subset_right hb

lemma small_cut {r : ℕ} (hC : IsBlock G C) (ha : a ∈ C)
    (hs : p ∣ (orbit G C).ncard) (ho : (orbit G a).ncard = p*r) :
    (C ∩ orbit G a).ncard ∣ r := by
  apply Nat.dvd_of_mul_dvd_mul_left hp.out.pos
  rw [← ho,mass hC ha]
  exact Nat.mul_dvd_mul_right hs _
end
end SunLayer
namespace SunLayer
open SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {p n a j w : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

set_option maxHeartbeats 900000 in
lemma center_cut (hp : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : 0 < j) (hj' : j < a)
    (i : A) (ho : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^j*(p-1))
    (hf : ∀ k, k ∈ orbit (Q.inertia Gal(L/ℚ)) i ↔ p^j*(p-1)*ord Q (1-x k) = Q.ramificationIdx ℤ)
    {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C) (hi : i ∈ C)
    (hs : p^j ∣ (orbit (Q.inertia Gal(L/ℚ)) C).ncard) :
    (C ∩ orbit (Q.inertia Gal(L/ℚ)) i).ncard ≤ 1 := by
  by_contra! hlt
  let I := Q.inertia Gal(L/ℚ)
  let S := C ∩ orbit I i
  have hS : i ∈ S := ⟨hi,mem_orbit_self _⟩
  have hsub : S ⊆ orbit I i := Set.inter_subset_right
  obtain ⟨hb,hs'⟩ := cut hC hi
  have ht : S.ncard ∣ p-1 := by
    apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < p^j)
    rw [← ho,mass hC hi]
    exact Nat.mul_dvd_mul_right hs _
  have ht' := Nat.le_of_dvd (by omega : 0 < p-1) ht
  have ht0 : 1 < S.ncard := hlt
  have hs0 : 0 < (orbit I C).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit_self _⟩
  let w := ord Q (1-x i)
  have hw' : p^j*(p-1)*w = Q.ramificationIdx ℤ := (hf i).mp (mem_orbit_self _)
  have hw : 0 < w := by
    have he' := (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
    rw [← hw'] at he'
    exact Nat.pos_of_mul_pos_left he'
  have hiff (k : A) : k ∈ orbit I i ↔ ord Q (1-x k) = w := by
    rw [hf,← hw',mul_right_inj' (by exact mul_ne_zero (pow_ne_zero _ (by omega)) (by omega) : p^j*(p-1) ≠ 0)]
  have hex (k : A) : Exact Q (1-x k) (ord Q (1-x k)) := exact_ord Q (sub_ne_zero.mpr (hu k).symm)
  obtain ⟨d,hd,hdiv⟩ := layer_order hp ha hc x hx hu he hr hj hj' hw hw' i (hex i) ho hiff
  refine tame_obstruction (p := p) (Q := Q) (S := S) rfl (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    ht0 hs' (by rw [← mul_assoc,← mass hC hi,ho];exact hw') hs0 hw (fun k => x k-1)
    (fun _ _ h => hx (sub_left_inj.mp h)) ?_ ?_ hS hsub hb ?_ ((Nat.mul_dvd_mul_right ht w).trans hdiv)
  · intro σ k
    rw [smul_sub,smul_one,show x (σ • k) = σ.val • x k from he _ _]
  · intro k hk
    rw [← (hiff k).mp (hsub hk)]
    exact flip (hex k)
  · simpa only [sub_sub_sub_cancel_right] using hd
end SunLayer
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

omit [IsGalois ℚ L] [NumberField L] [MulAction Gal(L/ℚ) A] [Fintype A] in
lemma zero_unique (x : A → 𝓞 L) (hx : Function.Injective x)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i j : A) (hi : x i ∈ Q) (hj : x j ∈ Q) : i = j := by
  have h1 := Ideal.pow_mem_of_mem Q hi (n+2) (by omega)
  rw [hr] at h1
  have h2 := Q.sub_mem (Ideal.mul_mem_left Q (((n+1 : ℕ) : 𝓞 L)+1) hi) h1
  rw [sub_sub_cancel] at h2
  exact hx (SunBlocks.unique_zero Q (Nat.succ_pos n) h2 _ _ hi hj (hr i) (hr j))

omit [IsGalois ℚ L] [Fintype A] in
lemma zero_size (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hi : x i ∈ Q) : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = 1 := by
  have hu (j : A) (hj : j ∈ orbit (Q.inertia Gal(L/ℚ)) i) : i = j :=
    zero_unique x hx hr i j hi (by simpa using Q.add_mem (orbit_close x he hj) hi)
  apply Set.ncard_eq_one.mpr
  refine ⟨i,Set.ext fun j => ⟨fun h => (hu j h).symm,fun h => ?_⟩⟩
  rw [Set.mem_singleton_iff.mp h]
  exact mem_orbit_self _
end SunLayer
namespace SunLayer
open SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p : ℕ} {a b i j : A} {C : Set A}

omit [Fintype A] in
lemma preserves_set {σ : G} (h : σ • C = C) (k : A) : σ • k ∈ C ↔ k ∈ C := by
  have he : σ • k ∈ σ • C ↔ k ∈ C := Set.smul_mem_smul_set_iff
  rwa [h] at he

omit [Fintype A] in
lemma cap (hC : IsBlock G C) (hi : i ∈ C) :
    orbit (stabilizer G C) i = C ∩ orbit G i := by
  ext j
  constructor
  · rintro ⟨σ,rfl⟩
    have h : σ.val • C = C := σ.prop
    exact ⟨(preserves_set h i).mpr hi,σ.val,rfl⟩
  · rintro ⟨hj,σ,rfl⟩
    exact ⟨⟨σ,hC.smul_eq_of_mem hi hj⟩,rfl⟩
end SunLayer
namespace SunLayer
open SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p : ℕ} {a b i j : A} {C : Set A}
end SunLayer
namespace SunLayer
open SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] [ht : IsPretransitive G A]
    {p : ℕ} {a b : A}
end SunLayer
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}
end SunLayer
namespace SunLayer
open SunPartitions SunNewton Finset SunFamilies
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise
end SunLayer
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] [Q.IsMaximal] in
lemma residue (hy : y-1 ∈ Q^s) (h : x-y ∈ Q^s) (p : ℕ) (c : R) :
    y^(p-1)+(x-y)*c-1 ∈ Q^s := by
  convert (Q^s).add_mem (unit_diff hy (p-1)) (Ideal.mul_mem_right c _ h) using 1
  ring

lemma slow (hp : p.Prime) (he : Exact Q (p:R) e) (h0 : Q ≠ ⊥)
    (hy : y-1 ∈ Q) (hd : Exact Q (x-y) d) (hl : d+e < p*d) (a : ℕ) :
    Exact Q (x^(p^a)-y^(p^a)) (d+a*e) := by
  induction a generalizing x y d with
  | zero => simpa using hd
  | succ a ih =>
    have hpos : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hl)
    obtain ⟨c,hc⟩ := SunLayer.shift hp x y
    have hh : y^(p-1)+(x-y)*c-1 ∈ Q := by
      simpa using residue (s := 1) (by simpa using hy) (by simpa using hd.pos.mp hpos) p c
    have hu : y^(p-1)+(x-y)*c ∉ Q := by
      intro h
      have h1 := Q.sub_mem h hh
      rw [sub_sub_cancel] at h1
      exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have ht := ((he.mul hd h0).mul (unit hu) h0)
    rw [add_zero,add_comm e] at ht
    have ht' : Exact Q (x^p-y^p) (d+e) := by
      rw [hc,add_comm]
      exact ht.add_hi ((hd.pow h0 p).lower hl)
    have hh' : d+e+e < p*(d+e) := by
      have := Nat.le_mul_of_pos_left e hp.pos
      rw [mul_add]
      omega
    rw [pow_succ' p,pow_mul x,pow_mul y,Nat.succ_mul,show d+(a*e+e)=d+e+a*e by omega]
    exact ih (by simpa using unit_diff (s := 1) (by simpa using hy : y-1 ∈ Q^1) p) ht' hh'

lemma descend_slow (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hy : y-1 ∈ Q) (hd : x-y ∈ Q^e)
    (ha : x^(p^a)-y^(p^a) ∈ Q^((a+2)*e)) : x-y ∈ Q^(2*e) := by
  by_cases hz : x-y = 0
  · simp [hz]
  have hx := exact_ord Q hz
  have hl : e ≤ ord Q (x-y) := le_of_not_gt fun h => hx.2 (Ideal.pow_le_pow_right h hd)
  by_contra hn
  have ht : ord Q (x-y) < 2*e := lt_of_not_ge (fun h => hn (hx.lower h))
  have hδ : ord Q (x-y)+e < p*ord Q (x-y) := by
    have := Nat.mul_le_mul_right (ord Q (x-y)) (show 3 ≤ p by omega)
    omega
  apply (slow hp he h0 hy hx hδ a).2
  rw [add_mul] at ha
  exact Ideal.pow_le_pow_right (by omega) ha
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

lemma threshold (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hs : 0 < s) (hs' : s ≤ d)
    (hy : y-1 ∈ Q^s) (hd : Exact Q (x-y) d) (hl : (p-1)*d = e)
    (ha : x^(p^(a+1))-y^(p^(a+1)) ∈ Q^((a+2)*e)) :
    (x-y)^(p-1)+(p:R) ∈ Q^(e+s) := by
  have h2 : d+s ≤ e := by
    have := Nat.mul_le_mul_right d (show 2 ≤ p-1 by omega)
    omega
  have hpd : p*d = e+d := by rw [← hl,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hp.pos]
  have ht := pow_error hp he.1 hd.1 (by omega : e ≤ p*d) (by omega)
  rw [pow_succ' p,pow_mul x,pow_mul y] at ha
  have hy' : y^p-1 ∈ Q := by
    simpa using Ideal.pow_le_pow_right (show 1 ≤ s from hs) (unit_diff hy p)
  have h1 := descend_slow hp hp3 he h0 hy' ht ha
  apply cancel h0 hd
  obtain ⟨c,hc⟩ := SunLayer.shift hp x y
  have hh := mem_mul (mem_mul he.1 hd.1) (residue hy (hd.lower hs') p c)
  rw [show e+d+s = d+(e+s) by omega] at hh
  rw [hc] at h1
  convert (Q^(d+(e+s))).sub_mem (Ideal.pow_le_pow_right
    (by omega : d+(e+s) ≤ 2*e) h1) hh using 1
  rw [mul_add (x-y),← pow_succ',Nat.sub_add_cancel hp.pos]
  ring

lemma fast (hp : p.Prime) (he : Exact Q (p:R) e) (h0 : Q ≠ ⊥)
    (hd : Exact Q (x-y) d) (hl : (p-1)*d < e) : Exact Q (x^p-y^p) (p*d) := by
  rw [Nat.sub_mul,one_mul] at hl
  have ht := near_pow hp he.1 hd.1
  simpa using (hd.pow h0 p).add_hi (Ideal.pow_le_pow_right (by omega : p*d+1 ≤ e+d) ht)

lemma early {r : ℕ} (hp : p.Prime) (he : Exact Q (p:R) e) (h0 : Q ≠ ⊥)
    (hy : y-1 ∈ Q) (hd : Exact Q (x-y) d) (hl : d < r*e)
    (ha : x^(p^a)-y^(p^a) ∈ Q^((a+r)*e)) : (p-1)*d ≤ e := by
  by_contra! h
  rw [Nat.sub_mul,one_mul] at h
  apply (slow hp he h0 hy hd (by omega) a).2
  rw [add_mul] at ha
  exact Ideal.pow_le_pow_right (by omega) ha
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

lemma large_index (hp : 3 < p) (j : ℕ) : 2 ≤ p^j*(p-1) :=
  le_trans (by omega : 2 ≤ p-1) (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))

omit [IsDedekindDomain R] hQ in
lemma rewind (hp : p.Prime) (hp3 : 3 < p) (he : (p:R) ∈ Q^e)
    (hs : s ≤ 2*d) (hd : x-y ∈ Q^d) (hd' : x^p-y^p ∈ Q^(p*d))
    (hr : (x^p-y^p)^(p^j*(p-1))+(p:R) ∈ Q^(e+s)) :
    (x-y)^(p^(j+1)*(p-1))+(p:R) ∈ Q^(e+s) := by
  have hv := pow_improve hd' (mem_pow hd p) (near_pow hp he hd) (large_index hp3 j)
  have := Nat.le_mul_of_pos_left d hp.pos
  have hh := Ideal.pow_le_pow_right (by omega : e+s ≤ e+d+p*d) hv
  rw [← pow_mul,← mul_assoc,← pow_succ' p j] at hh
  convert (Q^(e+s)).sub_mem hr hh using 1
  ring

set_option maxHeartbeats 700000 in
lemma path {r : ℕ} (hr : 1 ≤ r) (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hs : 0 < s) (hs' : s ≤ d)
    (hy : y-1 ∈ Q^s) (hd : Exact Q (x-y) d) (hl : d < r*e)
    (ha : x^(p^a)-y^(p^a) ∈ Q^((a+r)*e)) :
    ∃ j < a, p^j*(p-1)*d = e ∧ (x-y)^(p^j*(p-1))+(p:R) ∈ Q^(e+s) := by
  induction a generalizing x y d r with
  | zero =>
    simp only [pow_zero,pow_one,zero_add] at ha
    exact (hd.2 (Ideal.pow_le_pow_right hl ha)).elim
  | succ a ih =>
    have hy' : y-1 ∈ Q := by
      simpa using Ideal.pow_le_pow_right (show 1 ≤ s from hs) hy
    rcases (early hp he h0 hy' hd hl ha).eq_or_lt with hh|hh
    · refine ⟨0,by omega,?_,?_⟩
      · simpa using hh
      · simpa using threshold (a := a) hp hp3 he h0 hs hs' hy hd hh
          (Ideal.pow_le_pow_right (Nat.mul_le_mul_right _ (by omega)) ha)
    have hd' := fast hp he h0 hd hh
    have h2 : 2*d ≤ (p-1)*d := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.sub_mul,one_mul] at hh h2
    rw [pow_succ' p a,pow_mul x,pow_mul y] at ha
    obtain ⟨j,hj,hj',hj''⟩ := ih (r := r+1) (by omega) (by omega) (unit_diff hy p) hd'
      (by have := Nat.mul_le_mul_right e (show 2 ≤ r+1 by omega);omega)
      (by rwa [show a+(r+1)=a+1+r by omega])
    exact ⟨j+1,by omega,by rw [pow_succ'];convert hj' using 1;ring,
      rewind hp hp3 he.1 (by omega) hd.1 hd'.1 hj''⟩

lemma near_path (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hs : 0 < s) (hs' : s ≤ 2*d) (ha0 : 0 < a)
    (hy : y-1 ∈ Q^s) (hd : Exact Q (x-y) d) (hl : p*d < e)
    (ha : x^(p^a)-y^(p^a) ∈ Q^(a*e)) :
    ∃ j < a, 0 < j ∧ p^j*(p-1)*d = e ∧ (x-y)^(p^j*(p-1))+(p:R) ∈ Q^(e+s) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0.ne'
  have hd' := fast hp he h0 hd (by rw [Nat.sub_mul,one_mul];omega)
  rw [pow_succ' p a,pow_mul x,pow_mul y] at ha
  have hsd : s ≤ p*d := hs'.trans (Nat.mul_le_mul_right d hp.two_le)
  obtain ⟨j,hj,hj',hj''⟩ := path (r := 1) le_rfl hp hp3 he h0 hs hsd
    (unit_diff hy p) hd' (by simpa using hl) ha
  exact ⟨j+1,by omega,by omega,by rw [pow_succ'];convert hj' using 1;ring,
    rewind hp hp3 he.1 hs' hd.1 hd'.1 hj''⟩
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {p w : ℕ}
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y : 𝓞 L}

omit [IsGalois ℚ L] in
lemma digit {j : ℕ}
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (hx : Exact Q x w) (hy : Exact Q y w)
    (hl : x^(p^j*(p-1))+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+1))
    (hl' : y^(p^j*(p-1))+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+1)) :
    ∃ c : ℕ, (c : 𝓞 L) ∉ Q ∧ y-(c:𝓞 L)*x ∈ Q^(w+1) := by
  let e := Q.ramificationIdx ℤ
  let D := p^j*(p-1)
  have h0 := over_ne p Q
  obtain ⟨u,hu⟩ := expand hx hy.1 h0
  have hxu : u*x ∈ Q^w := Ideal.mul_mem_left _ _ hx.1
  have hpow := pow_scale hy.1 hxu hu D
  rw [mul_pow,show D*w=e from hidx] at hpow
  have ht : x^D*(u^D-1) ∈ Q^(e+1) := by
    have hm := (Q^(e+1)).sub_mem ((Q^(e+1)).sub_mem hl' hl) hpow
    convert hm using 1
    unfold D
    ring
  have hxe := hx.pow h0 D
  rw [show D*w=e from hidx] at hxe
  have hz : u^D-1 ∈ Q := by simpa using cancel (w := 1) h0 hxe ht
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let q := Ideal.Quotient.mk Q
  have hpf : (p : K) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpf
  have hqu : (q u)^D = 1 := by
    rw [← map_pow,← map_one q,Ideal.Quotient.eq]
    exact hz
  have hlow : (q u)^(p-1) = 1 := by
    have h : ((q u)^(p-1)-1)^(p^j) = 0 := by
      rw [sub_pow_char_pow,one_pow,← pow_mul,mul_comm (p-1),hqu,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
  obtain ⟨c,hc,hc'⟩ := prime_field (p := p) (q u) (by rw [mul_comm,pow_mul,hlow,one_pow])
  rw [← map_natCast q] at hc hc'
  refine ⟨c,mt Ideal.Quotient.eq_zero_iff_mem.mpr hc',?_⟩
  have hm := Ideal.mul_mem_mul hx.1 (Ideal.Quotient.eq.mp hc)
  rw [← pow_succ] at hm
  convert (Q^(w+1)).sub_mem hu hm using 1
  ring
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

lemma travel (hp : p.Prime) (he : Exact Q (p:R) e) (h0 : Q ≠ ⊥)
    (hx : Exact Q (x-1) w) (hl : p^k*w < e) :
    Exact Q (x^(p^k)-1) (p^k*w) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ'] at hl ⊢
    have hh : p^k*w < e := lt_of_le_of_lt
      (by rw [mul_assoc];exact Nat.le_mul_of_pos_left _ hp.pos) hl
    have hd := fast hp he h0 (ih hh) (by rw [Nat.sub_mul,one_mul];rw [mul_assoc] at hl;omega)
    rw [mul_comm p (p^k),pow_mul x,mul_comm (p^k) p,mul_assoc]
    simpa using hd

lemma reconstruct (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (ha : 0 < a) (hd : 0 < d) (hx : Exact Q (x-1) d)
    (hl : p*d < e) (hidx : p^j*(p-1)*d=e) (hh : x^(p^a)-1 ∈ Q^(a*e)) :
    (x-1)^(p^j*(p-1))+(p:R) ∈ Q^(e+2*d) := by
  obtain ⟨k,_,_,hk,hk'⟩ := near_path hp hp3 he h0 (by omega : 0 < 2*d) le_rfl ha
    (by simp : (1:R)-1 ∈ Q^(2*d)) hx hl (by simpa)
  rw [Nat.eq_of_mul_eq_mul_right hd (hidx.trans hk.symm)]
  exact hk'

omit [IsDedekindDomain R] hQ in
lemma lift_digit (hy : y-1 ∈ Q) (hu : 0 < d)
    (hx : Exact Q (x-1) d) (c : ℕ) :
    y*(x^c-1)-(c:R)*(x-1) ∈ Q^(d+1) := by
  have ht := linear 1 hx.1 c
  rw [add_sub_cancel,one_pow,one_pow,mul_one] at ht
  have hh := Ideal.mul_mem_mul (unit_diff hx.1 c) hy
  rw [← pow_succ] at hh
  convert (Q^(d+1)).add_mem hh (Ideal.pow_le_pow_right (by omega : d+1 ≤ 2*d) ht) using 1
  ring
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 950000 in
omit [IsGalois ℚ L] in
lemma improve (hp3 : 3 < p) (ha : 0 < a) (hw : 0 < w) (hwd : w ≤ d)
    (hx : Exact Q (x-1) w) (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (hx' : x^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ))
    (hy' : y^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ))
    (hl : p*d < Q.ramificationIdx ℤ) (c : ℕ) (hc : Exact Q (y-x^c) d) :
    ∃ b : ℕ, y-x^b ∈ Q^(d+1) := by
  let e := Q.ramificationIdx ℤ
  have h0 := over_ne p Q
  have he := ram_exact (p := p) Q
  have hxc : x^c-1 ∈ Q^1 := unit_diff (hx.lower hw) c
  have ht : y^(p^a)-(x^c)^(p^a) ∈ Q^(a*e) := by
    rw [← pow_mul,mul_comm c,pow_mul x]
    simpa using (Q^(a*e)).sub_mem hy' (unit_diff hx' c)
  obtain ⟨k,_,_,hk,hk'⟩ := near_path hp.out hp3 he h0 (by decide : 0 < 1) (by omega) ha hxc hc hl ht
  have hk1 : p^k*(p-1) ≤ p^j*(p-1) := by
    apply le_of_mul_le_mul_right _ hw
    rw [hidx,← hk]
    exact Nat.mul_le_mul_left _ hwd
  have hkj : k ≤ j := by
    have h1 := le_of_mul_le_mul_right hk1 (by omega : 0 < p-1)
    exact (pow_le_pow_iff_right₀ hp.out.one_lt).mp h1
  have hd : p^(j-k)*w = d := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hp.out.pos k) (by omega : 0 < p-1))
    rw [hk,← hidx,← mul_assoc,mul_right_comm (p^k) (p-1),← pow_add,Nat.add_sub_of_le hkj]
  have hd0 : 0 < d := by omega
  have hv := travel hp.out he h0 hx (k := j-k) (by rw [hd];exact lt_of_le_of_lt (Nat.le_mul_of_pos_left d hp.out.pos) hl)
  rw [hd] at hv
  have hv' : (x^(p^(j-k)))^(p^a)-1 ∈ Q^(a*e) := by
    rw [← pow_mul,mul_comm (p^(j-k)),pow_mul x]
    exact unit_diff hx' _
  have hr := reconstruct hp.out hp3 he h0 ha hd0 hv hl hk hv'
  obtain ⟨u,_,hu⟩ := digit hk hv hc (Ideal.pow_le_pow_right (by omega :
    Q.ramificationIdx ℤ+1 ≤ Q.ramificationIdx ℤ+2*d) hr) hk'
  refine ⟨c+p^(j-k)*u,?_⟩
  rw [pow_add x,pow_mul x]
  have h1 := lift_digit (by simpa using hxc : x^c-1 ∈ Q) hd0 hv u
  convert (Q^(d+1)).sub_mem hu h1 using 1
  ring

omit [IsGalois ℚ L] in
lemma exponent (hp3 : 3 < p) (ha : 0 < a) (hw : 0 < w)
    (hx : Exact Q (x-1) w) (hy : Exact Q (y-1) w)
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (hx' : x^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ))
    (hy' : y^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ))
    (hwd : w ≤ d) (hl : p*d ≤ Q.ramificationIdx ℤ) :
    ∃ c : ℕ, y-x^c ∈ Q^d := by
  induction d,hwd using Nat.le_induction with
  | base => exact ⟨0,by simpa using hy.1⟩
  | succ d hd ih =>
    have hlt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self d) hp.out.pos) hl
    obtain ⟨c,hc⟩ := ih hlt.le
    by_cases h : y-x^c ∈ Q^(d+1)
    · exact ⟨c,h⟩
    exact improve hp3 ha hw hd hx hidx hx' hy' hlt c ⟨hc,h⟩
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] hQ in
lemma amplify (hp : p.Prime) (hp3 : 3 < p) (he : (p:R) ∈ Q^e)
    (hs : s ≤ e) (hy : y-1 ∈ Q^s) (hk : e ≤ k) (hd : x-y ∈ Q^k) (a : ℕ) :
    x^(p^a)-y^(p^a)-(p:R)^a*(x-y) ∈ Q^(a*e+k+s) := by
  induction a generalizing x y k with
  | zero => simp
  | succ a ih =>
    have hpe : e+k+s ≤ p*k := by
      have := Nat.mul_le_mul_right k (show 3 ≤ p by omega)
      omega
    obtain ⟨c,hc⟩ := SunLayer.shift hp x y
    have h1 := mem_mul (mem_mul he hd) (residue hy (Ideal.pow_le_pow_right (hs.trans hk) hd) p c)
    have h2 : x^p-y^p-(p:R)*(x-y) ∈ Q^(e+k+s) := by
      rw [hc]
      convert (Q^(e+k+s)).add_mem (Ideal.pow_le_pow_right hpe (mem_pow hd p)) h1 using 1
      ring
    have hv := pow_error hp he hd (by omega : e+k ≤ p*k) le_rfl
    have hi := ih (unit_diff hy p) (by omega : e ≤ e+k) hv
    have hh := mem_mul (mem_pow he a) h2
    rw [show a*e+(e+k+s)=(a+1)*e+k+s by ring] at hh
    rw [pow_succ' p,pow_mul x,pow_mul y,pow_succ (p:R)]
    rw [show a*e+(e+k)+s=(a+1)*e+k+s by ring] at hi
    convert (Q^((a+1)*e+k+s)).add_mem hi hh using 1
    ring

omit [IsDedekindDomain R] hQ in
lemma propagate (hp : p.Prime) (hp3 : 3 < p) (he : (p:R) ∈ Q^e)
    (ha : 0 < a) (hs : s ≤ d) (hidx : p*d = e) (hy : y-1 ∈ Q^w) (hw : s ≤ p*w)
    (hd : x-y ∈ Q^d) {u : R} (hδ : (x-y)^p-(p:R)*u ∈ Q^(e+s)) :
    x^(p^a)-y^(p^a)-(p:R)^a*u ∈ Q^(a*e+s) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have ht := Ideal.pow_le_pow_right (Nat.add_le_add_left hs e) (near_pow hp he hd)
  have hh : x^p-y^p-(p:R)*u ∈ Q^(e+s) := by simpa using (Q^(e+s)).add_mem ht hδ
  have hd' := pow_error hp he hd hidx.ge (by omega)
  have hs' : s ≤ e := hs.trans ((Nat.le_mul_of_pos_left d hp.pos).trans_eq hidx)
  have hy' : y^p-1 ∈ Q^s := by simpa using pow_error hp he hy hw (by omega)
  have hi := amplify hp hp3 he hs' hy' le_rfl hd' a
  rw [← Nat.succ_mul] at hi
  have h1 := mem_mul (mem_pow he a) hh
  rw [show a*e+(e+s)=(a+1)*e+s by ring] at h1
  rw [pow_succ' p,pow_mul x,pow_mul y,pow_succ (p:R)]
  convert (Q^((a+1)*e+s)).add_mem hi h1 using 1
  ring
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1600000 in
theorem pair (hp3 : 3 < p) (ha : 0 < a) (hw : 0 < w) (hj : 0 < j)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^j*(p-1))
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (h' : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • y = y)
    (hx : Exact Q (x-1) w) (hy : Exact Q (y-1) w)
    (hx2 : x^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ))
    (hy2 : y^(p^a)-1 ∈ Q^(a*Q.ramificationIdx ℤ)) :
    ∃ (c d : 𝓞 L), c ∉ Q ∧ (∀ σ : Q.inertia Gal(L/ℚ), σ.val • c = c ∧ σ.val • d = d) ∧
      (y-1)-c*(x-1) ∈ Q^(2*w) ∧
      (y^(p^a)-1)-c*(x^(p^a)-1)-(p:𝓞 L)^a*d ∈ Q^(a*Q.ramificationIdx ℤ+2*w) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let e := Q.ramificationIdx ℤ
  let k := p^j*(p-1)
  have hk : 2 ≤ k := large_index hp3 j
  have hkw : 2*w ≤ k*w := Nat.mul_le_mul_right w hk
  have heq : p*(k*w) = e := by unfold k e;rw [← hidx,pow_succ'];ring
  have hew : k*w ≤ e := (Nat.le_mul_of_pos_left _ hp.out.pos).trans_eq heq
  have hl : p*w < e := by rw [← heq];exact Nat.mul_lt_mul_of_pos_left (by omega) hp.out.pos
  have hw' : 2*w ≤ p*w := Nat.mul_le_mul_right _ hp.out.two_le
  have h0 := over_ne p Q
  have he := ram_exact (p := p) Q
  obtain ⟨c,hc⟩ := exponent hp3 ha hw hx hy hidx hx2 hy2 (by omega : w ≤ k*w) heq.le
  have hxy : (y-1)-(c:𝓞 L)*(x-1) ∈ Q^(2*w) := by
    have ht := linear 1 hx.1 c
    rw [add_sub_cancel,one_pow,one_pow,mul_one] at ht
    convert (Q^(2*w)).add_mem (Ideal.pow_le_pow_right hkw hc) ht using 1
    ring
  have hcu : (c:𝓞 L) ∉ Q := by
    intro hq
    have hm := Ideal.mul_mem_mul hx.1 hq
    rw [← pow_succ,mul_comm (x-1)] at hm
    exact hy.2 (by simpa using (Q^(w+1)).add_mem (Ideal.pow_le_pow_right (by omega : w+1 ≤ 2*w) hxy) hm)
  obtain ⟨u,hu,hu'⟩ := approx (p := p) hs hidx (lt_of_lt_of_le (by decide : 0 < 2) (large_index hp3 _))
    (fun σ hσ => by rw [smul_pow',smul_sub,h σ hσ,smul_one])
    (fun σ hσ => by rw [smul_sub,h' σ hσ,smul_pow',h σ hσ]) (hx.pow h0 k) hc
  have hδ : (y-x^c)^p-(p:𝓞 L)*(-(u^p)) ∈ Q^(e+2*w) := by
    have h1 : e+2*w ≤ p*((k+1)*w) := by rw [Nat.succ_mul k,mul_add,heq]; omega
    have hh := pow_error hp.out he.1 hu' h1 (by unfold e at *;rw [Nat.succ_mul k];omega)
    have ht : (x-1)^(p^(j+1)*(p-1))+(p:𝓞 L) ∈ Q^(e+2*w) := reconstruct hp.out hp3 he h0 ha hw hx hl hidx (by simpa using hx2)
    rw [mul_pow,← pow_mul,show k*p=p^(j+1)*(p-1) by unfold k;ring] at hh
    convert (Q^(e+2*w)).add_mem hh (Ideal.mul_mem_left _ (u^p) ht) using 1
    ring
  have hv := propagate hp.out hp3 he.1 ha hkw heq (unit_diff hx.1 c) hw' hc hδ
  have hlast := linear 1 hx2 c
  rw [add_sub_cancel,one_pow,one_pow,mul_one,← pow_mul,mul_comm (p^a),pow_mul x] at hlast
  have he' := Nat.le_mul_of_pos_left e ha
  have hlast' := Ideal.pow_le_pow_right
    (by unfold e at *;omega : a*e+2*w ≤ 2*(a*Q.ramificationIdx ℤ)) hlast
  refine ⟨c,-(u^p),hcu,fun σ => ⟨invariant_nat c σ,by rw [smul_neg,smul_pow',hu]⟩,hxy,?_⟩
  convert (Q^(a*e+2*w)).add_mem hv hlast' using 1
  ring
end SunFull
namespace SunFull
open SunSimple SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p k m e w : ℕ} {x y a b c d u v u' v' Y Z : R}

lemma determinant (h0 : Q ≠ ⊥) (he : Exact Q (p:R) e) (hw : 0 < w)
    (hx : Exact Q x w) (hc : c ∉ Q)
    (ha : u*Y-(p:R)^k*(m*(a-1)+v*x) ∈ Q^(k*e+2*w))
    (hb : u'*Z-(p:R)^k*(m*(b-1)+v'*y) ∈ Q^(k*e+2*w))
    (h1 : y-c*x ∈ Q^(2*w))
    (h2 : Z-c*Y-(p:R)^k*d ∈ Q^(k*e+2*w))
    (hf : u*(m*(b-1))-c*u'*(m*(a-1))-u*u'*d ∈ Q →
      u*(m*(b-1))-c*u'*(m*(a-1))-u*u'*d ∈ Q^(2*w)) :
    u*v'-u'*v ∈ Q := by
  let J := Q^(k*e+2*w)
  let K := Q^(2*w)
  let t := u*(m*(b-1))-c*u'*(m*(a-1))-u*u'*d
  have h3 : t + (u*v'-u'*v)*c*x ∈ K := by
    apply cancel h0 (he.pow h0 k)
    have hh := J.sub_mem (J.add_mem (Ideal.mul_mem_left J (u*u') h2)
      (Ideal.mul_mem_left J (c*u') ha)) (Ideal.mul_mem_left J u hb)
    have hh' := Ideal.mul_mem_left J (u*v') (mem_mul (he.pow h0 k).1 h1)
    convert J.sub_mem hh hh' using 1
    unfold t
    ring
  have ht : t ∈ K := by
    apply hf
    have h' := Ideal.pow_le_pow_right (by omega : 1 ≤ 2*w) h3
    rw [pow_one] at h'
    exact (Q.add_mem_iff_left (Ideal.mul_mem_left Q _ (hx.pos.mp hw))).mp h'
  have h4 := (K.add_mem_iff_right ht).mp h3
  have h5 : (u*v'-u'*v)*c ∈ Q^w := by
    apply cancel h0 hx
    rw [mul_comm x,← two_mul]
    exact h4
  have h6 : (u*v'-u'*v)*c ∈ Q := by
    simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) h5
  exact (Ideal.IsPrime.mem_or_mem inferInstance h6).resolve_right hc

lemma left (h0 : Q ≠ ⊥) (he : Exact Q (p:R) e) (hm : 0 < m) (hx : x ∉ Q)
    (hw : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w)) (hy : x^m-1 ∈ Q^w)
    (h : x*Y = (p:R)^k*m*(x-1)) :
    a*Y-(p:R)^k*(m*(a-1)+1*(x^m-1)) ∈ Q^(k*e+2*w) := by
  apply cancel h0 (unit hx)
  rw [zero_add]
  have ht := linear_x hm hw ha (rfl : x^m-1 = x^m-1)
  have hh := mem_mul hw hy
  rw [← two_mul] at hh
  rw [mul_sub,← mul_assoc x,mul_comm x a,mul_assoc a,h]
  convert mem_mul (he.pow h0 k).1 ((Q^(2*w)).sub_mem ht hh) using 1
  ring

lemma right (h0 : Q ≠ ⊥) (he : Exact Q (p:R) e) (hm : 0 < m)
    (hw : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (h : Y = (p:R)^k*m*(x-1)) :
    1*Y-(p:R)^k*(m*(a-1)+a*(x^m-1)) ∈ Q^(k*e+2*w) := by
  rw [h]
  convert mem_mul (he.pow h0 k).1 (linear_x hm hw ha (rfl : x^m-1 = x^m-1)) using 1
  ring
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w k j : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y : 𝓞 L}

omit [IsGalois ℚ L] [NumberField L] hp in
lemma equations (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L)) :
    (n+1 = p^k*m → x*((x^m)^(p^k)-1) = (p:𝓞 L)^k*m*(x-1)) ∧
    (n+2 = p^k*m → (x^m)^(p^k)-1 = (p:𝓞 L)^k*m*(x-1)) := by
  constructor <;> intro h <;> rw [← pow_mul,mul_comm m,← h,← Nat.cast_pow,← Nat.cast_mul,← h]
  · rw [mul_sub,← pow_succ',hr];ring
  · rw [hr];push_cast;ring

omit [IsGalois ℚ L] in
lemma high_value (hN : n+1 = p^k*m ∨ n+2 = p^k*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∉ Q) : (x^m)^(p^k)-1 ∈ Q^(k*Q.ramificationIdx ℤ) := by
  have h0 := over_ne p Q
  have hh := ((ram_exact (p := p) Q).pow h0 k).1
  have ht := Ideal.mul_mem_right (x-1) _ (Ideal.mul_mem_right (m:𝓞 L) _ hh)
  rcases hN with h|h
  · rw [← (SunFull.equations hr).1 h] at ht
    apply cancel h0 (unit hx)
    rw [zero_add]
    exact ht
  rw [(SunFull.equations hr).2 h]
  exact ht

set_option maxHeartbeats 1400000 in
theorem high_twin (hk : 0 < k) (hj : 0 < j) (hp3 : 3 < p) (hm : 0 < m) (hN : n+1 = p^k*m ∨ n+2 = p^k*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hr' : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hx0 : x ∉ Q) (hy0 : y ∉ Q) (hw : 0 < w)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^j*(p-1))
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (h' : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • y = y)
    (hx : Exact Q (x^m-1) w) (hy : Exact Q (y^m-1) w) : x-y ∈ Q := by
  have h0 := over_ne p Q
  have he := ram_exact (p := p) Q
  obtain ⟨c,d,hc,hfix,h1,h2⟩ := SunFull.pair hp3 hk hw hj hs hidx
    (fun σ hσ => by rw [smul_pow',h σ hσ]) (fun σ hσ => by rw [smul_pow',h' σ hσ]) hx hy
    (SunFull.high_value hN hr hx0) (SunFull.high_value hN hr' hy0)
  have hs0 : 2 ≤ p^j*(p-1) := large_index hp3 j
  obtain ⟨a,ha,hxa,ha'⟩ := anchor (p := p) hs hidx hs0 h (hx.pos.mp hw)
  obtain ⟨b,hb,hyb,hb'⟩ := anchor (p := p) hs hidx hs0 h' (hy.pos.mp hw)
  have hh (z : 𝓞 L) (hz : ∀ σ : Q.inertia Gal(L/ℚ), σ.val • z = z) (hm : z ∈ Q) :
      z ∈ Q^(2*w) :=
    Ideal.pow_le_pow_right (hidx ▸ Nat.mul_le_mul_right w hs0) (fixed_high (p := p) hz hm)
  have hab : a-b ∈ Q := by
    rcases hN with hn|hn
    · have hl := SunFull.left (k := k) h0 he hm hx0 hxa ha' hx.1 ((SunFull.equations hr).1 hn)
      have hl' := SunFull.left (k := k) h0 he hm hy0 hyb hb' hy.1 ((SunFull.equations hr').1 hn)
      have hd := SunFull.determinant h0 he hw hx hc hl hl' h1 h2 (hh _ (by
        intro σ
        simp only [smul_sub,smul_mul',smul_one,ha σ,hb σ,(hfix σ).1,(hfix σ).2,invariant_nat]))
      simpa using hd
    · have hl := SunFull.right (k := k) h0 he hm hxa ha' ((SunFull.equations hr).2 hn)
      have hl' := SunFull.right (k := k) h0 he hm hyb hb' ((SunFull.equations hr').2 hn)
      have hd := SunFull.determinant h0 he hw hx hc hl hl' h1 h2 (hh _ (by
        intro σ
        simp only [smul_sub,smul_mul',smul_one,ha σ,hb σ,(hfix σ).1,(hfix σ).2,invariant_nat]))
      simpa using Q.neg_mem hd
  have hxa' : x-a ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hxa
  have hyb' : y-b ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hyb
  convert Q.sub_mem (Q.add_mem hxa' hab) hyb' using 1
  ring
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p m e w k : ℕ} {x y a u : R}

lemma peel (hk : 0 < k) (h0 : Q ≠ ⊥) (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (hw : p*w = e) (hy : y ∈ Q^w)
    (h : u*((y+1)^(p^k)-1) = (p:R)^k*m*(x-1)) :
    u*((y+1)^p-1)-p*m*(x-1) ∈ Q^(e+2*w) := by
  have h2 : 2*w ≤ e := hw ▸ Nat.mul_le_mul_right w hp.two_le
  let v := (y+1)^p-1
  have hv : v ∈ Q^e := by
    simpa using pow_error hp he.1 (x := y+1) (y := 1) (s := w) (by simpa) hw.ge (by omega : e ≤ e+w)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hh := amplify hp hp3 he.1 h2 (by simp : (1:R)-1 ∈ Q^(2*w)) le_rfl
    (by exact hv : (y+1)^p-1 ∈ Q^e) k
  rw [one_pow,← pow_mul,← pow_succ' p] at hh
  have hh' := Ideal.mul_mem_left _ u hh
  apply cancel h0 (he.pow h0 k)
  rw [← add_assoc]
  rw [pow_succ (p:R),pow_succ' p] at h
  rw [pow_succ' p] at hh'
  convert (Q^(k*e+e+2*w)).neg_mem hh' using 1
  linear_combination h

lemma low_left (hk : 0 < k) (h0 : Q ≠ ⊥) (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e) (hw : p*w = e)
    (hm : 0 < m) (hm' : (m:R) ∉ Q) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) (hy' : y ∈ Q^w)
    (hx : x*((y+1)^(p^k)-1) = (p:R)^k*m*(x-1)) :
    a*y^p - (p:R)*(a-1)*(m-y) ∈ Q^(e+2*w) := by
  let J := Q^(e+2*w)
  have ht := linear_x hm hu ha hy
  have ht' : (m:R)*(x-a)-x*y ∈ Q^(2*w) := by
    have h := mem_mul hu hy'
    rw [← two_mul] at h
    convert (Q^(2*w)).sub_mem ht h using 1
    ring
  have hr := Ideal.mul_mem_left _ x (raise hp he.1 hy')
  rw [mul_sub] at hr
  have hr := J.sub_mem hr (SunFull.peel hk h0 hp hp3 he hw hy' hx)
  have h1 : x*y^p-(p:R)*m*(a-1) ∈ J := by
    convert J.sub_mem (mem_mul he.1 ht') hr using 1
    ring
  have hpow := mem_pow hy' p
  rw [hw] at hpow
  apply cancel (w := e+2*w) h0 (unit hm')
  rw [zero_add]
  convert J.sub_mem (Ideal.mul_mem_left _ ((m:R)-y) h1) (mem_mul hpow ht') using 1
  ring

lemma low_right (hk : 0 < k) (h0 : Q ≠ ⊥) (hp : p.Prime) (hp3 : 3 < p) (hw : p*w = e) (he : Exact Q (p:R) e)
    (hm : 0 < m) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) (hy' : y ∈ Q^w)
    (hx : (y+1)^(p^k)-1 = (p:R)^k*m*(x-1)) :
    y^p - (p:R)*(a-1)*(m+y) ∈ Q^(e+2*w) := by
  have ht := linear_x hm hu ha hy
  have hr := raise hp he.1 hy'
  have hpeel := SunFull.peel (x := x) (m := m) (u := 1) hk h0 hp hp3 he hw hy' (by rw [one_mul];exact hx)
  rw [one_mul] at hpeel
  have hr := (Q^(e+2*w)).sub_mem hr hpeel
  convert (Q^(e+2*w)).sub_mem (mem_mul he.1 ht) hr using 1
  ring
end SunFull
namespace SunFull
open SunLayer SunSimple
open SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p n m k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

set_option maxHeartbeats 1000000 in
lemma low_twin (hk : 0 < k) (hp3 : 3 < p) (hm : ¬ p ∣ m) (hN : n+1 = p^k*m ∨ n+2 = p^k*m)
    (x : A → 𝓞 L) (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), x (σ • i) = σ.val • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i j : A) (hi : x i ∉ Q) (hj' : 1-x j ∉ Q)
    {w : ℕ} (hw : 0<w) (hidx : p*w = Q.ramificationIdx ℤ)
    (hx : Exact Q (x i^m-1) w) (hy : Exact Q (x j^m-1) w)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hfix : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ • j = j) :
    x i-x j ∈ Q := by
  let I := Q.inertia Gal(L/ℚ)
  have hmQ : (m:𝓞 L) ∉ Q := mt (under_nat (p := p) Q).mp hm
  have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hxi (σ : I) (h : σ • i = i) : σ.val • x i = x i := by rw [← he,h]
  have hxj (σ : I) (h : σ • i = i) : σ.val • x j = x j := by rw [← he,hfix σ h]
  obtain ⟨a,ha,hia,ha'⟩ := constant hs hidx hxi (hx.pos.mp hw)
  obtain ⟨b,hb,hjb,hb'⟩ := constant hs hidx hxj (hy.pos.mp hw)
  obtain ⟨c,hc,hc'⟩ := ratio hs hidx (fun σ h => by rw [smul_sub,smul_pow',hxi σ h,smul_one])
    (fun σ h => by rw [smul_sub,smul_pow',hxj σ h,smul_one]) hx hy
  have hia' : x i-a ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hia
  have hjb' : x j-b ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hjb
  have hau : a ∉ Q := fun h => hi (by simpa using Q.add_mem hia' h)
  have hbu : b-1 ∉ Q := fun h => hj' (by simpa using Q.neg_mem (Q.add_mem hjb' h))
  have h1 : (1:𝓞 L) ∉ Q := fun h => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have h0 := over_ne p Q
  have hp' := ram_exact (p := p) Q
  have hab : a-b ∈ Q := by
    rcases hN with hn|hn
    · have h2 := SunFull.low_left hk h0 hp.out hp3 hp' hidx hm' hmQ hia ha' rfl hx.1 (by rw [sub_add_cancel]; exact (SunFull.equations (hr i)).1 hn)
      have h3 := SunFull.low_left hk h0 hp.out hp3 hp' hidx hm' hmQ hjb hb' rfl hy.1 (by rw [sub_add_cancel]; exact (SunFull.equations (hr j)).1 hn)
      have h4 := SunSimple.compare (ε := -1) (v := b) (b := a-1) h0 hp.out hp' hidx hmQ (by simpa using h1) hau
        hbu hx hw (by simpa [sub_eq_add_neg] using h2) (by simpa [sub_eq_add_neg] using h3)
        hc' (fixed_high (p := p) (fun σ => by
          simp only [smul_sub,smul_mul',smul_pow',smul_one,ha σ,hb σ,hc σ]))
      convert h4 using 1
      ring
    · have h2 := SunFull.low_right hk h0 hp.out hp3 hidx hp' hm' hia ha' rfl hx.1 (by rw [sub_add_cancel]; exact (SunFull.equations (hr i)).2 hn)
      have h3 := SunFull.low_right hk h0 hp.out hp3 hidx hp' hm' hjb hb' rfl hy.1 (by rw [sub_add_cancel]; exact (SunFull.equations (hr j)).2 hn)
      have h4 := SunSimple.compare (ε := 1) (v := 1) (b := a-1) h0 hp.out hp' hidx hmQ h1 h1
        hbu hx hw (by simpa using h2) (by simpa using h3) hc'
        (fixed_high (p := p) (fun σ => by simp only [smul_sub,smul_mul',smul_pow',smul_one,ha σ,hb σ,hc σ]))
      simpa using h4
  convert Q.sub_mem (Q.add_mem hia' hab) hjb' using 1
  ring
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}
open Finset

def size (p i : ℕ) := if i = 0 then p else p^i*(p-1)

lemma size_ge (hp : 3 < p) (i : ℕ) : p ≤ size p i := by
  unfold size
  split
  · exact le_rfl
  · exact (Nat.le_self_pow (by assumption) p).trans (Nat.le_mul_of_pos_right _ (by omega))

lemma size_strict (hp : 3 < p) : StrictMono (size p) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero =>
    simpa [size] using Nat.mul_lt_mul_of_pos_left (by omega : 1 < p-1) (by omega : 0 < p)
  | succ n =>
    simp only [size,Nat.succ_ne_zero,if_false]
    exact Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by omega : 1 < p)
      (Nat.lt_succ_self _)) (by omega)

lemma pos_first (hp : 3 < p) (r : ℕ → ℕ)
    (hs : (∑ i ∈ range a, size p i*r i) = p^a) : 0 < r 0 := by
  by_contra! h
  have hd : p-1 ∣ p^a := by
    rw [← hs]
    apply dvd_sum
    intro i _
    by_cases hi : i = 0
    · simp [hi,Nat.eq_zero_of_le_zero h]
    · simp only [size,if_neg hi]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hcp : Nat.Coprime (p-1) p := by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p)]
    simp [Nat.Coprime]
  have := Nat.eq_one_of_dvd_coprimes (hcp.pow_right a) (dvd_refl _) hd
  omega

lemma merge_first (hp : 3 < p) {u v b : ℕ} (hu : 0 < u) (he : u+(p-1)*v=p*b) :
    b+1 ≤ u+v ∧ (b+1 = u+v → u = 1 ∧ v = 1) := by
  have hp' : 0 < p := by omega
  have hh : 0 < b := Nat.pos_of_mul_pos_left (show 0 < p*b by omega)
  constructor
  · suffices p*b < p*(u+v) from lt_of_mul_lt_mul_left this (by omega)
    rw [mul_add,← he,Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left v hp'
    have := Nat.mul_le_mul_right u (show 2 ≤ p by omega)
    omega
  intro h
  have hev : (p-1)*u+v = p := by
    have hh := congrArg (p * ·) h
    rw [mul_add,mul_add,← he,mul_one,Nat.sub_mul,one_mul] at hh
    rw [Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left v hp'
    have := Nat.le_mul_of_pos_left u hp'
    omega
  have hl := Nat.mul_le_mul_left (p-1) (show 1 ≤ u from hu)
  have ht : u = 1 := by
    by_contra h'
    have := Nat.mul_le_mul_left (p-1) (show 2 ≤ u by omega)
    omega
  rw [ht,mul_one] at hev
  omega
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}
open Finset

set_option maxHeartbeats 800000 in
lemma digits (hp : 3 < p) (ha : 0 < a) (r : ℕ → ℕ)
    (hs : (∑ i ∈ range a, size p i*r i) = p^a)
    (hr : ∑ i ∈ range a, r i ≤ a) :
    (∑ i ∈ range a, r i) = a ∧ ∀ i < a, r i = 1 := by
  have hp' : 0 < p := by omega
  induction a,ha using Nat.le_induction generalizing r with
  | base =>
    have := pos_first hp r hs
    simp at hr
    simp [show r 0 = 1 by omega]
  | succ a ha ih =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    have h0 := pos_first hp r hs
    let T := ∑ i ∈ range l, size p (i+1)*r (i+1+1)
    have hh : T+((p-1)*r 1+r 0) = p^(l+1) := by
      apply Nat.eq_of_mul_eq_mul_left hp'
      conv_rhs => rw [← pow_succ',← hs,sum_range_succ',sum_range_succ']
      rw [mul_add,mul_add p,← add_assoc]
      have ht : p*T = ∑ i ∈ range l, size p (i+1+1)*r (i+1+1) := by
        unfold T
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        simp only [size,Nat.succ_ne_zero,if_false,pow_succ]
        ring
      rw [ht,show size p 0 = p by simp [size],show size p (0+1)=p*(p-1) by simp [size]]
      ring
    have ht : p ∣ T := by
      apply dvd_sum
      intro i _
      simp only [size,Nat.succ_ne_zero,if_false]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
    have hd : p ∣ (p-1)*r 1+r 0 := (Nat.dvd_add_right ht).mp
      (by rw [hh]; exact dvd_pow_self _ (by omega))
    obtain ⟨b,hb⟩ := hd
    obtain ⟨hle,he⟩ := merge_first hp h0 ((add_comm ..).trans hb)
    let t : ℕ → ℕ := fun i => if i = 0 then b else r (i+1)
    have hst : (∑ i ∈ range (l+1), size p i*t i) = p^(l+1) := by
      rw [sum_range_succ',← hh,hb]
      simp [T,t,size]
    have ht' : (∑ i ∈ range l.succ, t i) = (∑ i ∈ range l, r (i+1+1))+b := by
      rw [sum_range_succ']
      simp [t]
    rw [sum_range_succ',sum_range_succ'] at hr ⊢
    simp only [zero_add] at hr ⊢
    obtain ⟨hc,hv⟩ := ih t hst (by rw [ht']; omega)
    rw [ht'] at hc
    obtain ⟨hu,hv'⟩ := he (by omega)
    refine ⟨by omega,fun i hi => ?_⟩
    match i with
    | 0 => exact hu
    | 1 => exact hv'
    | i+2 => simpa [t] using hv (i+1) (by omega)
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}
open Finset
variable {G A : Type} [Group G] [Fintype A] [MulAction G A]

set_option maxHeartbeats 950000 in
lemma distribution (hp : 3 < p) (ha : 0 < a) (he : 0 < e)
    (T : Set A) (hc : T.ncard = p^a) (v : A → ℕ)
    (hval : ∀ i ∈ T, ∃ j < a, size p j*v i = e)
    (hinv : ∀ (σ : G) i, σ • i ∈ T ↔ i ∈ T)
    (hv : ∀ (σ : G) i, v (σ • i) = v i)
    (hdvd : ∀ i ∈ T, ∀ j, size p j*v i = e → size p j ∣ (orbit G i).ncard)
    (hs : ∑ i ∈ T.toFinset, v i < (a+1)*e) :
    ∀ j < a, {i ∈ T | size p j*v i = e}.ncard = size p j := by
  choose! f hf hval' using hval
  let S (j : ℕ) := {i ∈ T | size p j*v i = e}
  have hdiv (j : ℕ) : size p j ∣ (S j).ncard := by
    apply SunDeep.count (G := G)
    · intro σ i
      simp only [S,Set.mem_ofPred_eq,hinv,hv]
    exact fun i hi => hdvd i hi.1 j hi.2
  choose r hr using hdiv
  have hsum (g : A → ℕ) : (∑ j ∈ range a, ∑ i ∈ (S j).toFinset, g i) =
      ∑ i ∈ T.toFinset, g i := by
    have hmap (i : A) (hi : i ∈ T.toFinset) : f i ∈ range a :=
      mem_range.mpr (hf i (Set.mem_toFinset.mp hi))
    rw [← Finset.sum_fiberwise_of_maps_to hmap g]
    refine sum_congr rfl fun j _ => ?_
    have heq : (S j).toFinset = T.toFinset.filter (fun i => f i = j) := by
      ext i
      simp only [S,Set.mem_toFinset,Set.mem_ofPred_eq,mem_filter,and_congr_right_iff]
      intro hi
      have hi' := hval' i hi
      have hpv : 0 < v i := Nat.pos_of_mul_pos_left (hi'.symm ▸ he)
      exact ⟨fun h => (size_strict hp).injective
        (Nat.eq_of_mul_eq_mul_right hpv (hi'.trans h.symm)),fun h => h ▸ hi'⟩
    rw [heq]
  have hr' : (∑ j ∈ range a, size p j*r j) = p^a := by
    have hh := hsum (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one,← Set.ncard_eq_toFinset_card',hr,hc] at hh
    exact hh
  have ht (j : ℕ) : ∑ i ∈ (S j).toFinset, v i = r j*e := by
    apply Nat.eq_of_mul_eq_mul_left ((by omega : 0 < p).trans_le (size_ge hp j))
    rw [mul_sum,← mul_assoc,← hr,Set.ncard_eq_toFinset_card',← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun i hi => ?_
    exact (show i ∈ S j from Set.mem_toFinset.mp hi).2
  rw [← hsum] at hs
  simp_rw [ht] at hs
  rw [← sum_mul] at hs
  have hr'' := (digits hp ha r hr' (Nat.le_of_lt_succ (lt_of_mul_lt_mul_right hs he.le))).2
  intro j hj
  change (S j).ncard = _
  rw [hr,hr'' j hj,mul_one]
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w a : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}
open Polynomial Finset SunResidue

set_option maxHeartbeats 800000 in
omit [IsGalois ℚ L] [NumberField L] [MulAction Gal(L/ℚ) A] in
lemma counts (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hi : x i ∉ Q) :
    {j | x i-x j ∈ Q}.ncard = if 1-x i ∈ Q then p^a-2 else p^a := by
  let F := 𝓞 L ⧸ Q
  let : Field F := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let r (j : A) := f (x j)
  have hpf : (p : F) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl p))
  have hmf : (m : F) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp (mt (under_nat (p := p) Q).mp hm)
  let : CharP F p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpf
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [pow_succ' p,mul_assoc] at hN
  obtain ⟨d,hd⟩ := mod_factor f hpf hN hc x hx hu hr
  have hp2 : 2 < p^(a+1) := by have := Nat.le_self_pow (by omega : a+1 ≠ 0) p;omega
  have hd' : (∏ j, (X - C (r j))) * (X - 1)^2 = X^d * ((X : F[X])^m - 1)^(p^(a+1)) := by
    rw [pow_succ p a,pow_mul ((X : F[X])^m - 1),sub_pow_char_pow ((X : F[X])^m) 1,one_pow,← pow_mul,mul_comm m]
    exact hd
  have hv : eval (r i) (∏ j, (X - C (r j))) = 0 := by
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  have hi0 : r i ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hi
  have ht := congrArg (eval (r i)) hd'
  rw [eval_mul,hv,zero_mul,eval_mul,eval_pow,eval_X,eval_pow,eval_sub,
    eval_pow,eval_X,eval_one] at ht
  have hr' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero _ hi0)))
  have hcard := cluster_card hp2 hmf r hd' (r i) hi0 hr'
  have h1 : 1-x i ∈ Q ↔ r i = 1 := by rw [← Ideal.Quotient.eq, map_one]; exact eq_comm
  have hs : {j | x i-x j ∈ Q} = ↑(univ.filter fun j => r j = r i) := by
    ext j
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,mem_filter,mem_univ,true_and,← Ideal.Quotient.eq]
    exact eq_comm
  rw [hs,Set.ncard_coe_finset,hcard]
  simp only [h1]

lemma arithmetic (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m) :
    (p ∣ n+1 ∨ p ∣ n+2) ∧ ((n+2)*(n+1)).factorization p = a := by
  have hd : p ∣ p^a*m := dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have hf : (p^a*m).factorization p = a := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero)
      (by rintro rfl;simp at hm),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hm,
      add_zero,hp.out.factorization_pow,Finsupp.single_eq_same]
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
  rcases hN with h|h
  · have hd' : p ∣ n+1 := h ▸ hd
    have hnd : ¬p ∣ n+2 := fun ha => hp.out.not_dvd_one ((Nat.dvd_add_right hd').mp ha)
    exact ⟨Or.inl hd',by rw [Nat.factorization_eq_zero_of_not_dvd hnd,zero_add,h,hf]⟩
  have hd' : p ∣ n+2 := h ▸ hd
  have hnd : ¬p ∣ n+1 := fun ha => hp.out.not_dvd_one ((Nat.dvd_add_right ha).mp hd')
  exact ⟨Or.inr hd',by rw [Nat.factorization_eq_zero_of_not_dvd hnd,add_zero,h,hf]⟩
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] hQ in
lemma bump (hp : p.Prime) (he : (p:R) ∈ Q^e)
    (h : x-1 ∈ Q^(e+1)) (a : ℕ) : x^(p^a)-1 ∈ Q^((a+1)*e+1) := by
  induction a with
  | zero => simpa
  | succ a ih =>
    have h2 := Nat.mul_le_mul_right ((a+1)*e+1) hp.two_le
    have h3 := Nat.le_mul_of_pos_left e (by omega : 0 < a+1)
    have hl : (a+1+1)*e+1 ≤ p*((a+1)*e+1) := by
      rw [Nat.succ_mul (a+1)]
      omega
    rw [pow_succ p,pow_mul x]
    simpa using pow_error hp he ih hl (by rw [Nat.succ_mul (a+1)];omega)

omit [IsDedekindDomain R] hQ in
lemma valid (hp : p.Prime) (ha : 0 < a) (he : (p:R) ∈ Q^e)
    (hd : x-1 ∈ Q^d) (hd' : 0 < d) (hh : Exact Q (x^(p^a)-1) (a*e)) : p*d ≤ e := by
  by_contra! hn
  have hv : x^p-1 ∈ Q^(e+1) := by simpa using pow_error hp he hd hn (by omega)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  apply hh.2
  rw [pow_succ' p,pow_mul x]
  exact bump hp he hv a
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w a : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}
open Polynomial Finset SunResidue

set_option maxHeartbeats 800000 in
omit [IsGalois ℚ L] in
lemma orders (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∉ Q) (hx' : 1-x ∉ Q) :
    Exact Q (x^m-1) (ord Q (x^m-1)) ∧
      ∃ j < a, size p j * ord Q (x^m-1) = Q.ramificationIdx ℤ := by
  let e := Q.ramificationIdx ℤ
  have h0 := over_ne p Q
  have hxi : x-1 ∉ Q := fun h => hx' (by simpa using Q.neg_mem h)
  have ht := (((ram_exact (p := p) Q).pow h0 a).mul
    (unit (show (m:𝓞 L) ∉ Q from mt (under_nat (p := p) Q).mp hm)) h0).mul (unit hxi) h0
  rw [add_zero,add_zero] at ht
  have hv : Exact Q ((x^m)^(p^a)-1) (a*e) := by
    rcases hN with h|h
    · rw [← (SunFull.equations hr).1 h] at ht
      exact (ht.div (unit hx) h0).2
    rw [← (SunFull.equations hr).2 h] at ht
    exact ht
  have he := ram_exact (p := p) Q
  have he' := he.pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hz : x^m-1 ≠ 0 := fun h => hv.nz (by rw [sub_eq_zero.mp h,one_pow,sub_self])
  have ht := exact_ord Q hz
  have hd : 0 < ord Q (x^m-1) := by
    apply ht.pos.mpr
    let : Fact p.Prime := hp
    let r := Ideal.Quotient.mk Q
    let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
    have hpf : (p : 𝓞 L ⧸ Q) = 0 := by
      rw [← map_natCast r]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl p))
    let : CharP (𝓞 L ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpf
    apply hQ.isPrime.mem_of_pow_mem (p^a)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow,map_sub,map_one,sub_pow_char_pow,one_pow,← map_pow,← map_one r,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hv.pos.mp (Nat.mul_pos ha he'))
  refine ⟨ht,?_⟩
  rcases (valid hp.out ha he.1 ht.1 hd hv).eq_or_lt with hl|hl
  · exact ⟨0,ha,hl⟩
  obtain ⟨j,hj,hj',hh,_⟩ := near_path hp.out hp3 he h0 (by decide : 0 < 1)
    (by omega) ha (by simp : (1:𝓞 L)-1 ∈ Q^1) ht hl (by simpa using hv.1)
  exact ⟨j,hj,by simpa [size,hj'.ne'] using hh⟩
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}
open Finset

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] in
lemma bound (hp3 : 3 < p) (hm : ¬p ∣ m) (ha : ((n+2)*(n+1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (T : Set A) (hT : T.Nonempty) (v : A → ℕ)
    (hunit : ∀ i ∈ T, x i ∉ Q)
    (hclose : ∀ i ∈ T, ∀ j ∈ T, x i-x j ∈ Q)
    (hval : ∀ i ∈ T, Exact Q (x i^m-1) (v i) ∧
      ∃ j < a, size p j * v i = Q.ramificationIdx ℤ) :
    ∑ j ∈ T.toFinset, v j < (a+1)*Q.ramificationIdx ℤ := by
  obtain ⟨i,hi,hi'⟩ := exists_max_image T.toFinset v (by simpa using hT)
  have hiT := T.mem_toFinset.mp hi
  obtain ⟨hti,k,_,hk⟩ := hval i hiT
  have hd (j : A) (hj : j ∈ T.toFinset.erase i) : x i-x j ∈ Q^(v j) := by
    have hj' := (mem_erase.mp hj).2
    have hjT := T.mem_toFinset.mp hj'
    apply cancel (w := v j) (over_ne p Q) (unit (slope hm (hunit i hiT) (hclose i hiT j hjT)))
    rw [zero_add,geom_sum₂_mul]
    simpa using (Q^(v j)).sub_mem (hti.lower (hi' j hj')) (hval j hjT).1.1
  have ht := Ideal.prod_mem_prod (I := fun j => Q^(v j)) (x := fun j => x i-x j) hd
  rw [prod_pow_eq_pow_sum] at ht
  have hv := Ideal.mem_of_dvd _ (prod_dvd_prod_of_subset _ (univ.erase i) (fun j => x i-x j)
    (erase_subset_erase _ (subset_univ T.toFinset))) ht
  have hh := Ideal.mul_mem_left _ (x i*(x i-1)) hv
  rw [SunTower.identity hc x hx hu hr i] at hh
  have he := nat_exact (p := p) Q (by positivity : (n+2)*(n+1) ≠ 0)
  rw [ha] at he
  have hl : ∑ j ∈ T.toFinset.erase i, v j ≤ a*Q.ramificationIdx ℤ := by
    by_contra! h
    exact he.2 (Ideal.pow_le_pow_right h hh)
  have hep := (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hle := Nat.mul_le_mul_right (v i) (show 2 ≤ size p k from (by omega : 2 ≤ p).trans (size_ge hp3 k))
  rw [← add_sum_erase _ _ hi,Nat.succ_mul]
  omega
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1400000 in
lemma peripheral (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hi : x i ∉ Q) (hi' : 1-x i ∉ Q) :
    let I := Q.inertia Gal(L/ℚ)
    (∃ j < a, (orbit I i).ncard = size p j) ∧
    (∃ w, 0 < w ∧ Exact Q (x i^m-1) w ∧ (orbit I i).ncard*w = Q.ramificationIdx ℤ) ∧
    ∀ j, x i-x j ∈ Q → (orbit I j).ncard = (orbit I i).ncard → j ∈ orbit I i := by
  intro I
  let T := {j | x i-x j ∈ Q}
  let v (j : A) := ord Q (x j^m-1)
  let e := Q.ramificationIdx ℤ
  have hep : 0 < e := (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hiT : i ∈ T := by simp [T]
  have hc' : T.ncard = p^a := (counts hp3 ha hm hN hc x hx hu hr i hi).trans (if_neg hi')
  have hs (j : A) (hj : j ∈ T) : orbit I j ⊆ T := by
    intro k hk
    change x i-x j ∈ Q at hj
    change x i-x k ∈ Q
    simpa using Q.sub_mem hj (orbit_close x he hk)
  have hinv (σ : I) (j : A) : σ • j ∈ T ↔ j ∈ T := by
    refine ⟨fun h => ?_,fun h => hs j h ⟨_,rfl⟩⟩
    exact hs _ h ⟨σ⁻¹,inv_smul_smul _ _⟩
  have hv (σ : I) (j : A) : v (σ • j) = v j := by
    unfold v
    rw [show x (σ • j) = σ.val • x j from he _ _,← smul_pow',← smul_one σ.val,← smul_sub,smul_one]
    by_cases hh : x j^m-1 = 0
    · rw [hh,smul_zero]
    exact (exact_smul σ (exact_ord Q hh)).eq
  have hunit (j : A) (hj : j ∈ T) : x j ∉ Q := by
    change x i-x j ∈ Q at hj
    exact fun h' => hi (by simpa using Q.add_mem hj h')
  have hval (j : A) (hj : j ∈ T) : Exact Q (x j^m-1) (v j) ∧
      ∃ k < a, size p k * v j = e := by
    change x i-x j ∈ Q at hj
    exact orders hp3 ha hm hN (hr j) (hunit j hj) (fun h' => hi' (by simpa using Q.sub_mem h' hj))
  have hdvd (j : A) (hj : j ∈ T) (k : ℕ) (hk : size p k * v j = e) :
      size p k ∣ (orbit I j).ncard :=
    orbit_width (p := p) x he (Nat.pos_of_mul_pos_left (hk.symm ▸ hep)) (hval j hj).1 hk
  have hclose (j : A) (hj : j ∈ T) (k : A) (hk : k ∈ T) : x j-x k ∈ Q := by
    change x i-x j ∈ Q at hj
    change x i-x k ∈ Q at hk
    simpa using Q.sub_mem hk hj
  have hsum := bound hp3 hm (arithmetic ha hm hN).2 hc x hx hu hr T ⟨i,hiT⟩ v hunit hclose hval
  have hdist := distribution (G := I) hp3 ha hep T hc' v (fun j hj => (hval j hj).2) hinv hv hdvd hsum
  have hor (j : A) (hj : j ∈ T) : (orbit I j).ncard*v j = e ∧
      ∃ k < a, (orbit I j).ncard = size p k ∧ orbit I j = {u ∈ T | size p k*v u = e} := by
    obtain ⟨k,hk,hk'⟩ := (hval j hj).2
    have hsub : orbit I j ⊆ {u ∈ T | size p k*v u = e} := by
      rintro u hu
      refine ⟨hs _ hj hu,?_⟩
      obtain ⟨σ,rfl⟩ := hu
      rwa [hv]
    have heq := Set.eq_of_subset_of_ncard_le hsub ((hdist k hk).le.trans
      (Nat.le_of_dvd ((Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit_self _⟩) (hdvd j hj k hk')))
    have hw := (congrArg Set.ncard heq).trans (hdist k hk)
    exact ⟨by rw [hw,hk'],k,hk,hw,heq⟩
  obtain ⟨hvi,k,hk,hk',heq⟩ := hor i hiT
  refine ⟨⟨k,hk,hk'⟩,⟨v i,Nat.pos_of_mul_pos_left (hvi.symm ▸ hep),(hval i hiT).1,hvi⟩,?_⟩
  intro j hj hj'
  rw [heq]
  exact ⟨hj,by rw [← hk',← hj']; exact (hor j hj).1⟩
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1000000 in
lemma profile (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hi : x i ∉ Q) (hsize : (orbit (Q.inertia Gal(L/ℚ)) i).ncard ≠ p-2) :
    let I := Q.inertia Gal(L/ℚ)
    ((orbit I i).ncard = p → 1-x i ∉ Q) ∧
    (∃ j < a, (orbit I i).ncard = size p j) ∧
    (∃ w, 0 < w ∧ Exact Q (x i^m-1) w ∧ (orbit I i).ncard*w = Q.ramificationIdx ℤ) ∧
    ∀ j, x i-x j ∈ Q → (orbit I j).ncard = (orbit I i).ncard → j ∈ orbit I i := by
  intro I
  by_cases h : 1-x i ∈ Q
  case neg => exact ⟨fun _ => h, SunFull.peripheral hp3 ha hm hN hc x hx hu he hr i hi h⟩
  have haf : ((n+2)*(n+2-1)).factorization p = a := by
    rw [show n+2-1=n+1 by omega]
    exact (arithmetic ha hm hN).2
  have h2 : 2 < p := by omega
  have central (k : A) (hk : 1-x k ∈ Q) :
      ∃ r < a, (orbit I k).ncard = width p r ∧ width p r * ord Q (1-x k) = Q.ramificationIdx ℤ := by
    have hw := exact_ord Q (sub_ne_zero.mpr (hu k).symm)
    obtain ⟨r,hr',hv⟩ := SunNewton.root_order h2 haf rfl (hr k) hw (hw.pos.mpr hk)
    obtain ⟨b,hb,hb'⟩ := SunNewton.level_orbit h2 haf hc x hx hu he hr hr' Q
    exact ⟨r,hr',(congrArg Set.ncard (orbit_eq_iff.mpr ((hb' k).mpr hv))).trans hb,hv⟩
  obtain ⟨r,hr',hsize',hv⟩ := central i h
  have hr0 : r ≠ 0 := by rintro rfl;exact hsize hsize'
  have hs : (orbit I i).ncard = size p r := by simpa [size,width,hr0] using hsize'
  have hlt : p < size p r := size_strict hp3 (Nat.pos_of_ne_zero hr0)
  refine ⟨fun h' => (by omega : False).elim,⟨r,hr',hs⟩,?_,?_⟩
  · have ht := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
    refine ⟨_,ht.pos.mpr h,?_,by rw [hsize'];exact hv⟩
    have hh := (unit (slope hm hi (by simpa using Q.neg_mem h : x i-1 ∈ Q))).mul (flip ht) (over_ne p Q)
    rwa [geom_sum₂_mul,one_pow,zero_add] at hh
  intro j hj hj'
  obtain ⟨s,_,hs',hv'⟩ := central j (by simpa using Q.add_mem h hj)
  obtain ⟨b,_,hb'⟩ := SunNewton.level_orbit h2 haf hc x hx hu he hr hr' Q
  rw [orbit_eq_iff.mpr ((hb' i).mpr hv)]
  apply (hb' j).mpr
  rwa [← hsize',← hj',hs']
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w a : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

set_option maxHeartbeats 800000 in
lemma same {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C)
    {j : A} (hi : i ∈ C) (hj : j ∈ C)
    (htp : ¬p ∣ (C ∩ orbit (Q.inertia Gal(L/ℚ)) j).ncard)
    (hidx : (orbit (Q.inertia Gal(L/ℚ)) j).ncard*w = Q.ramificationIdx ℤ) (hw : 0 < w)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hxi : Exact Q (x i^m-1) w) (hxj : Exact Q (x j^m-1) w)
    (σ : Q.inertia Gal(L/ℚ)) (hσ : σ • i = i) : σ • j = j := by
  let I := Q.inertia Gal(L/ℚ)
  let S := C ∩ orbit I j
  have hj' : j ∈ S := ⟨hj,mem_orbit_self _⟩
  have ht0 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,hj'⟩
  have hs0 : 0 < (orbit I C).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit_self _⟩
  have he' (σ : I) (k : A) : x (σ • k)^m-1 = σ.val • (x k^m-1) := by
    rw [smul_sub,smul_pow',smul_one,show x (σ • k) = σ.val • x k from he _ _]
  rw [mass hC hj,mul_assoc] at hidx
  refine action (p := p) (S := S) rfl htp ht0 (cut hC hj).2 hidx
    hs0 hw (fun k => x k^m-1) he' ?_ hj' hxi σ hσ ?_
  · rintro k ⟨_,τ,rfl⟩
    rw [he']
    exact exact_smul τ hxj
  · have hfix := hC.smul_eq_of_mem hi (by rw [hσ];exact hi)
    exact ⟨hfix ▸ (show σ • j ∈ σ • C from Set.smul_mem_smul_set hj),mem_orbit j σ⟩

set_option maxHeartbeats 1100000 in
lemma twins (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C)
    (hs : p ∣ (orbit (Q.inertia Gal(L/ℚ)) C).ncard)
    {j : A} (hi : i ∈ C) (hj : j ∈ C)
    (htp : ¬p ∣ (C ∩ orbit (Q.inertia Gal(L/ℚ)) j).ncard)
    (ho : (orbit (Q.inertia Gal(L/ℚ)) j).ncard = (orbit (Q.inertia Gal(L/ℚ)) i).ncard) :
    j ∈ orbit (Q.inertia Gal(L/ℚ)) i := by
  let I := Q.inertia Gal(L/ℚ)
  have hd (k : A) (hk : k ∈ C) : p ∣ (orbit I k).ncard :=
    hs.trans (SunPartitions.orbit_dvd hC hk)
  have hz (k : A) (hk : k ∈ C) : x k ∉ Q := fun h =>
    hp.out.not_dvd_one (by have := hd k hk; rwa [zero_size x hx he hr k h] at this)
  have h2 (k : A) (hk : k ∈ C) : (orbit I k).ncard ≠ p-2 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-2) (by omega : p-2 < p) (h ▸ hd k hk)
  obtain ⟨_,_,⟨w,hw,hxi,hidx⟩,hfin⟩ := profile hp3 ha hm hN hc x hx hu he hr i (hz i hi) (h2 i hi)
  obtain ⟨hj',hj'',⟨v,_,hxj,hidx'⟩,_⟩ := profile hp3 ha hm hN hc x hx hu he hr j (hz j hj) (h2 j hj)
  have hh : w = v := Nat.eq_of_mul_eq_mul_left ((Set.ncard_pos (Set.toFinite _)).mpr
    ⟨_,mem_orbit_self _⟩) (hidx.trans (by rw [← ho]; exact hidx'.symm))
  subst v
  have hfix := same hC hi hj htp hidx' hw x he hxi hxj
  apply hfin j _ ho
  obtain ⟨r,_,h⟩ := hj''
  rw [h] at hidx'
  by_cases hn : r ≠ 0
  · simp only [size,hn,if_false] at h hidx'
    exact SunFull.high_twin ha (Nat.pos_of_ne_zero hn) hp3 (Nat.pos_of_ne_zero (by rintro rfl; simp at hm))
      hN (hr i) (hr j) (hz i hi) (hz j hj) hw (ho.symm.trans h) hidx'
      (fun σ hσ => by rw [← he,show σ.val • i = i from hσ])
      (fun σ hσ => by rw [← he,show σ.val • j = j from hfix σ hσ]) hxi hxj
  simp only [not_not.mp hn,size,if_true] at h hidx'
  exact SunFull.low_twin ha hp3 hm hN x (fun σ k => he σ.val k) hr i j (hz i hi) (hj' h)
    hw hidx' hxi hxj (ho.symm.trans h) hfix
end SunFull
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p a l t j k : ℕ} {b i : A} {C : Set A}

lemma prime_size (hp : p.Prime) (hp3 : 3 < p) (j : ℕ) :
    p ∣ size p j ∧ (size p j).Coprime (p-2) := by
  have h₁ : p.Coprime (p-2) := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have h₂ : (p-1).Coprime (p-2) := by
    rw [show p-1 = p-2+1 by omega]
    simp [Nat.Coprime]
  unfold size
  split
  · exact ⟨dvd_refl _,h₁⟩
  exact ⟨dvd_mul_of_dvd_left (dvd_pow_self _ (by assumption)) _,(h₁.pow_left _).mul_left h₂⟩

lemma moving (hp : p.Prime) (hp3 : 3 < p) (ha : (orbit G b).ncard = p-2)
    (hor : ∀ i ∉ orbit G b, (orbit G i).ncard = 1 ∨ ∃ j, (orbit G i).ncard = size p j)
    (hC : IsBlock G C) (hc : ¬ p ∣ C.ncard) (hi : i ∈ C) (hi' : i ∉ orbit G b)
    (hm : (orbit G C).ncard ≠ 1) : p ∣ (orbit G C).ncard := by
  have hD := orbit_dvd hC hi
  obtain ⟨j,hj⟩ := (hor i hi').resolve_left (fun h => hm (Nat.eq_one_of_dvd_one (h ▸ hD)))
  rw [hj] at hD
  by_contra hn
  apply hc
  apply SunDeep.count (G := stabilizer G C)
  · intro σ k
    exact preserves_set (show σ.val • C = C from σ.prop) k
  intro k hk
  have hd := orbit_dvd hC hk
  have hne : k ∉ orbit G b := by
    intro h
    rw [orbit_eq_iff.mpr h,ha] at hd
    exact hm (Nat.eq_one_of_dvd_coprimes (prime_size hp hp3 j).2 hD hd)
  obtain ⟨r,hr⟩ := (hor k hne).resolve_left (fun h => hm (Nat.eq_one_of_dvd_one (h ▸ hd)))
  have hdiv : p ∣ (orbit G k).ncard := hr ▸ (prime_size hp hp3 r).1
  rw [mass hC hk] at hdiv
  rw [cap hC hk]
  exact (hp.dvd_mul.mp hdiv).resolve_left hn

lemma high (hp : p.Prime) (hp3 : 3 < p) (ht : ¬p ∣ t) (he : l*t = p^j*(p-1)) :
    l.factorization p = j ∧ t ∣ p-1 := by
  have h0 : 0 < l*t := by rw [he]; exact Nat.mul_pos (pow_pos hp.pos _) (by omega)
  have hpr : ¬p ∣ p-1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  constructor
  · have hf := congrArg (fun x : ℕ => x.factorization p) he
    simp only [Nat.factorization_mul (Nat.pos_of_mul_pos_right h0).ne'
      (Nat.pos_of_mul_pos_left h0).ne',Nat.factorization_mul (pow_ne_zero j hp.ne_zero)
      (by omega : p-1 ≠ 0),Finsupp.add_apply,hp.factorization_pow,Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd ht,Nat.factorization_eq_zero_of_not_dvd hpr,add_zero] at hf
    exact hf
  apply ((hp.coprime_iff_not_dvd.mpr ht).symm.pow_right j).dvd_of_dvd_mul_left
  rw [← he];exact dvd_mul_left _ _
end SunFull
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p a l t j k : ℕ} {b i : A} {C : Set A}

def good (p : ℕ) (G : Type) [Group G] [MulAction G A] (C : Set A) : Set A :=
  {i ∈ C | ¬p ∣ (C ∩ orbit G i).ncard}

lemma rest (hC : IsBlock G C) : p ∣ (C \ good p G C).ncard := by
  apply SunDeep.count (G := stabilizer G C)
  · intro σ k
    have he := preserves_set (show σ.val • C = C from σ.prop) k
    have ho : orbit G (σ.val • k) = orbit G k := orbit_eq_iff.mpr (mem_orbit k σ.val)
    change σ.val • k ∈ C \ good p G C ↔ _
    simp only [Set.mem_sdiff,good,Set.mem_ofPred_eq,ho,he]
  intro i hi
  rw [cap hC hi.1]
  exact not_not.mp fun h => hi.2 ⟨hi.1,h⟩

set_option maxHeartbeats 850000 in
lemma good_size (hp : p.Prime) (hp3 : 3 < p)
    (hC : IsBlock G C) (hs : p ∣ (orbit G C).ncard)
    (ho : ∀ i ∈ C, ∃ j, (orbit G i).ncard = size p j)
    (htwin : ∀ i ∈ C, ∀ j ∈ C, ¬p ∣ (C ∩ orbit G j).ncard →
      (orbit G j).ncard = (orbit G i).ncard → j ∈ orbit G i) :
    (good p G C).ncard = 0 ∨ (good p G C).ncard ∣ p-1 ∨ (good p G C).ncard = p := by
  let l := (orbit G C).ncard
  let D := good p G C
  let U := {i ∈ D | (orbit G i).ncard = p}
  let V := {i ∈ D | (orbit G i).ncard ≠ p}
  have he : D.ncard = U.ncard + V.ncard := by
    have hh : D = U ∪ V := by ext i; simp only [U,V,Set.mem_union,Set.mem_ofPred_eq]; tauto
    rw [hh,Set.ncard_union_eq (Set.disjoint_left.mpr (fun _ hu hv => hv.2 hu.2))]
  have hU : U.ncard = 0 ∨ U.ncard = 1 ∧ l = p := by
    rcases U.eq_empty_or_nonempty with h|⟨i,hi,hio⟩
    · simp [h]
    have heq : U = C ∩ orbit G i := by
      ext j
      refine ⟨fun h => ⟨h.1.1,htwin _ hi.1 _ h.1.1 h.1.2 (h.2.trans hio.symm)⟩,?_⟩
      rintro ⟨hj,hj'⟩
      exact ⟨⟨hj,by rw [orbit_eq_iff.mpr hj'];exact hi.2⟩,by rw [orbit_eq_iff.mpr hj'];exact hio⟩
    have h₁ := mass hC hi.1
    have hl : l = p := Nat.dvd_antisymm (hio ▸ orbit_dvd hC hi.1) hs
    right
    refine ⟨?_,hl⟩
    rw [heq]
    change _ = l*_ at h₁
    rw [hl,hio] at h₁
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_one];exact h₁.symm)
  have hV : V.ncard = 0 ∨ V.ncard ∣ p-1 ∧ l*V.ncard = p^(l.factorization p)*(p-1) := by
    have hhigh (i : A) (hi : i ∈ V) :
        (orbit G i).ncard = p^(l.factorization p)*(p-1) ∧ (C ∩ orbit G i).ncard ∣ p-1 := by
      obtain ⟨j,hj⟩ := ho i hi.1.1
      have hj' : j ≠ 0 := by rintro rfl;exact hi.2 hj
      simp only [size,if_neg hj'] at hj
      have hmass : l*(C ∩ orbit G i).ncard = p^j*(p-1) := (mass hC hi.1.1).symm.trans hj
      obtain ⟨he',hd⟩ := high hp hp3 hi.1.2 hmass
      exact ⟨by rw [he',hj],hd⟩
    rcases V.eq_empty_or_nonempty with h|⟨i,hi⟩
    · simp [h]
    have heq : V = C ∩ orbit G i := by
      ext j
      refine ⟨fun h => ⟨h.1.1,htwin _ hi.1.1 _ h.1.1 h.1.2
        ((hhigh j h).1.trans (hhigh i hi).1.symm)⟩,?_⟩
      rintro ⟨hj,hj'⟩
      exact ⟨⟨hj,by rw [orbit_eq_iff.mpr hj'];exact hi.1.2⟩,by rw [orbit_eq_iff.mpr hj'];exact hi.2⟩
    right
    rw [heq]
    exact ⟨(hhigh i hi).2,(mass hC hi.1.1).symm.trans (hhigh i hi).1⟩
  change D.ncard = 0 ∨ D.ncard ∣ p-1 ∨ D.ncard = p
  rw [he]
  rcases hU with hu|⟨hu,hl⟩
  · rw [hu,zero_add]
    exact hV.imp_right (fun h => Or.inl h.1)
  rcases hV with hv|⟨_,hv⟩
  · rw [hu,hv,add_zero];exact Or.inr (Or.inl (one_dvd _))
  rw [hl,hp.factorization_self,pow_one] at hv
  have := Nat.eq_of_mul_eq_mul_left hp.pos hv
  omega
end SunFull
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p a l t j k : ℕ} {b i : A} {C : Set A}

lemma possible (hp : p.Prime) (hp3 : 3 < p)
    (hC : IsBlock G C) (hs : p ∣ (orbit G C).ncard)
    (ho : ∀ i ∈ C, ∃ j, (orbit G i).ncard = size p j)
    (htwin : ∀ i ∈ C, ∀ j ∈ C, ¬p ∣ (C ∩ orbit G j).ncard →
      (orbit G j).ncard = (orbit G i).ncard → j ∈ orbit G i) (hc : ¬p ∣ C.ncard) :
    C.ncard % p ∣ p-1 := by
  have hd := rest (p := p) hC
  have he := Set.ncard_sdiff_add_ncard_of_subset (show good p G C ⊆ C from fun _ h => h.1)
  have hh : C.ncard % p = (good p G C).ncard % p := by
    rw [← he,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
  have hn : ¬p ∣ (good p G C).ncard := fun h => hc (he ▸ dvd_add hd h)
  rcases good_size hp hp3 hC hs ho htwin with h|h|h
  · exact (hn (h ▸ dvd_zero p)).elim
  · have hl := Nat.le_of_dvd (by omega : 0 < p-1) h
    rwa [hh,Nat.mod_eq_of_lt (by omega : (good p G C).ncard < p)]
  exact (hn (dvd_of_eq h.symm)).elim

lemma impossible (hp3 : 3 < p) (ht : 1 < t)
    (h : t ∣ p-2 ∨ p ∣ t+2) (hmod : t % p ∣ p-1) : False := by
  have hcp : (p-1).Coprime (p-2) := by
    rw [show p-1 = p-2+1 by omega]
    simp [Nat.Coprime]
  rcases h with h|h
  · have hl := Nat.le_of_dvd (by omega : 0 < p-2) h
    rw [Nat.mod_eq_of_lt (by omega)] at hmod
    have := Nat.eq_one_of_dvd_coprimes hcp hmod h
    omega
  have he : t % p = p-2 := by
    have heq : t = (t+2-p)+(p-2) := by have := Nat.le_of_dvd (by omega : 0 < t+2) h; omega
    conv_lhs => rw [heq,Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_sub h (dvd_refl _)),zero_add,Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : p-2 < p)]
  rw [he] at hmod
  have := Nat.eq_one_of_dvd_coprimes hcp hmod (dvd_refl _)
  omega
end SunFull
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] [ht : IsPretransitive G A]
    {p : ℕ} {a : A}

set_option maxHeartbeats 1200000 in
lemma force (I : Subgroup G) (hp : p.Prime) (hp3 : 3 < p)
    (ha : (orbit I a).ncard = p-2) (hc : p-2 < Nat.card A) (hn : ¬p ∣ Nat.card A)
    (hor : ∀ i ∉ orbit I a, ∃ j, (orbit I i).ncard = size p j)
    (hmix : ∀ C : Set A, IsBlock I C → a ∈ C → ¬ C ⊆ orbit I a → (orbit I C).ncard = 1)
    (htwin : ∀ C : Set A, IsBlock I C → p ∣ (orbit I C).ncard → ∀ i ∈ C, ∀ j ∈ C,
      ¬p ∣ (C ∩ orbit I j).ncard → (orbit I j).ncard = (orbit I i).ncard → j ∈ orbit I i)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) : B = Set.univ := by
  have hmain (j : A) (hj : j ∉ orbit I a) : p ∣ (orbit I j).ncard := by
    obtain ⟨r,hr⟩ := hor j hj
    rw [hr]
    exact (prime_size hp hp3 r).1
  have hdiv (T : Set A) (hT : IsBlock G T) (i : A) (hi : i ∈ T) : ¬p ∣ T.ncard :=
    fun h => hn (h.trans (hT.ncard_dvd_card ⟨i,hi⟩))
  have hfixed {T : Set A} (hT : IsBlock G T) (hb' : 1 < T.ncard) {i : A}
      (hi : i ∈ T) (hi' : i ∉ orbit I a) : (orbit I T).ncard = 1 := by
    by_contra h
    have hnd := hdiv T hT i hi
    have hs := SunFull.moving hp hp3 ha (fun j hj => Or.inr (hor j hj)) hT.subgroup hnd hi hi' h
    have ho (j : A) (hj : j ∈ T) : ∃ r, (orbit I j).ncard = size p r := by
      apply hor
      intro he
      have hd := hs.trans (orbit_dvd hT.subgroup hj)
      rw [orbit_eq_iff.mpr he,ha] at hd
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
    exact impossible hp3 hb' (SunDeep.no_simple I hp (by omega) ha hmain hmix hT hb')
      (possible hp hp3 hT.subgroup hs ho (htwin T hT.subgroup hs) hnd)
  have all (T : Set A) (hT : IsBlock G T) (hb' : 1 < T.ncard) {i : A}
      (hi : i ∈ T) (hi' : i ∉ orbit I a) : a ∈ T := by
    have hst := hfixed hT hb' hi hi'
    by_contra hnT
    have hdis (j : A) (hj : j ∈ T) : j ∉ orbit I a := by
      rintro ⟨σ,rfl⟩
      exact hnT ((stable hst σ _).mp hj)
    exact hdiv T hT i hi (SunDeep.count T (stable hst) (fun j hj => hmain j (hdis j hj)))
  have hx : ∃ i, i ∉ orbit I a := by
    by_contra! h
    rw [Set.eq_univ_of_forall h,Set.ncard_univ] at ha
    omega
  obtain ⟨i,hi⟩ := hx
  obtain ⟨T,hT,hiT,hcard⟩ := translate_to hB hb i
  have hbt : 1 < T.ncard := by omega
  have hst := hfixed hT hbt hiT hi
  have hat := all T hT hbt hiT hi
  have htall : T = Set.univ := by
    apply Set.eq_univ_of_forall
    intro j
    by_cases hj : j ∈ orbit I a
    · obtain ⟨σ,rfl⟩ := hj
      exact (stable hst σ a).mpr hat
    obtain ⟨g,hg⟩ := ht.exists_smul_eq i j
    have hj' : j ∈ g • T := ⟨i,hiT,hg⟩
    have hg' := all _ (hT.translate g) (by rw [Set.ncard_smul_set];exact hbt) hj' hj
    exact (hT.smul_eq_of_nonempty ⟨a,hg',hat⟩) ▸ hj'
  rw [htall,Set.ncard_univ] at hcard
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ];exact hcard.le)
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1200000 in
lemma blocks [IsPretransitive Gal(L/ℚ) A] (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m)
    (hN : n+2 = p^a*m) (hlt : p < n+2)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {B : Set A} (hB : IsBlock Gal(L/ℚ) B) (ht : 1 < B.ncard) : B = Set.univ := by
  let I := Q.inertia Gal(L/ℚ)
  have hd : p ∣ n+2 := by rw [hN];exact dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have hn : ¬ p ∣ Nat.card A := by
    rw [Nat.card_eq_fintype_card,hc]
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
      ((Nat.dvd_add_right h).mp hd)
  have hz (i : A) : x i ∉ Q := by
    intro hi
    have h1 := Ideal.pow_mem_of_mem Q hi (n+2) (by omega)
    rw [hr] at h1
    have h2 := Q.sub_mem (Ideal.mul_mem_left Q (((n+1 : ℕ) : 𝓞 L)+1) hi) h1
    rw [sub_sub_cancel] at h2
    exact hp.out.not_dvd_one ((Nat.dvd_add_right ((under_nat (p := p) Q).mp h2)).mp hd)
  obtain ⟨b,hb,_,hdiv,hmix⟩ := inertia_structure hp.out hp3 (Or.inr hd) Q hc x hx hu he hr
  refine SunFull.force I hp.out hp3 hb (by rw [Nat.card_eq_fintype_card,hc];omega) hn ?_ hmix ?_ hB ht
  · intro i hi
    have hne : (orbit I i).ncard ≠ p-2 := fun h =>
      Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-2) (by omega : p-2 < p) (h ▸ hdiv i hi (hz i))
    obtain ⟨j,_,hj⟩ := (profile hp3 ha hm (Or.inr hN) hc x hx hu he hr i (hz i) hne).2.1
    exact ⟨j,hj⟩
  intro C hC hs i hi j hj
  exact SunFull.twins hp3 ha hm (Or.inr hN) hc x hx hu he hr hC hs hi hj
end SunFull
namespace SunFull
open SunPartitions SunNewton Finset SunFamilies
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise

set_option maxHeartbeats 1500000 in
theorem primitive {n p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hdv : p ∣ n+2) (hlt : p < n+2)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : Primitive n := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  change Irreducible f at hi
  by_contra h
  let G := (toPermHom f.Gal A).range
  have ht : IsPretransitive G A := SunBlocks.gal_transitive f hi
  have hn : ∃ B : Set A, IsBlock G B ∧ ¬ IsTrivialBlock B := by
    by_contra! he
    exact h { toIsPretransitive := ht, isTrivialBlock_of_isBlock := fun {B} => he B }
  obtain ⟨B,hB,hnt⟩ := hn
  let L := f.SplittingField
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hi.separable
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  have hfull : IsPretransitive Gal(L/ℚ) A := by
    constructor
    intro a b
    obtain ⟨g,hg⟩ := ht.exists_smul_eq a b
    obtain ⟨σ,hσ⟩ := g.prop
    exact ⟨σ,show (toPermHom f.Gal A σ) a = b by rw [hσ]; exact hg⟩
  have hblock : IsBlock Gal(L/ℚ) B := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    intro σ
    exact hB.smul_eq_or_disjoint ⟨_,σ,rfl⟩
  have hb : 1 < B.ncard := by
    by_contra! h'
    exact hnt (Or.inl (Set.ncard_le_one_iff_subsingleton.mp h'))
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have hn0 : n+2 ≠ 0 := by omega
  have ha : 0 < (n+2).factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hdv
  let m := (n+2) / p^((n+2).factorization p)
  have hm : ¬p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hN : n+2 = p^((n+2).factorization p)*m := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  exact hnt (Or.inr (blocks hp3 ha hm hN hlt hc x hx hu he hr Q hblock hb))

theorem conditional {n p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hd : p ∣ n+2)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) (hx : Nonexceptional n) :
    {q | Witness n q}.Infinite := by
  have hle := Nat.le_of_dvd (by omega : 0 < n+2) hd
  have hn : 1 ≤ n := by omega
  by_cases hM : (n+2).Prime
  · exact many hn (SunLift.prime_shift_cycle hn hM)
  have hl : 2*p ≤ n+2 := by
    obtain ⟨m,he⟩ := hd
    have hm : 2 ≤ m := by
      by_contra! h
      interval_cases m <;> simp_all
    simpa [he,mul_comm] using Nat.mul_le_mul_right p hm
  apply many hn
  apply SunEarlier.finish hn hx hi (primitive hp hp3 hd (by omega) hi)
  intro _
  obtain ⟨g,hg,hcy,hs⟩ := SunNewton.neighbor_cycle hp hp3 (Or.inr hd)
  refine ⟨g,hg,hcy,Or.inr ?_⟩
  rw [hs]
  omega
end SunFull
namespace SunFull
open scoped Classical
open Polynomial OeisA217785 MulAction
variable {n p : ℕ}

lemma nonprime_left (hn : 4 ≤ n) (ho : Odd n) : ¬ (n+1).Prime := by
  obtain ⟨a,ha⟩ := ho
  intro h
  have h2 : 2 ∣ n+1 := by omega
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp h2
  omega

lemma found (hn : 4 ≤ n) (ho : Odd n) (hc : ¬n.Prime) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ (p ∣ n+1 ∨ p ∣ n+2) := by
  by_contra! h
  have h3 : ¬3 ∣ n+1 ∨ ¬3 ∣ n+2 := by omega
  have h2 : ¬2 ∣ n+2 := by obtain ⟨a,ha⟩ := ho;omega
  have ht : 3 ∣ n+2 := by
    have hp := Nat.minFac_prime (show n+2 ≠ 1 by omega)
    have hd := Nat.minFac_dvd (n+2)
    have hl := hp.two_le
    have hh : (n+2).minFac ≤ 3 := by
      by_contra! h'
      exact (h _ hp h').2 hd
    have he : (n+2).minFac = 3 := by
      by_contra h'
      rw [show (n+2).minFac = 2 by omega] at hd
      contradiction
    rwa [he] at hd
  let a := (n+1).primeFactorsList.length
  have he : n+1 = 2^a := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hp hd
    have := hp.two_le
    have hl : q ≤ 3 := by by_contra! h'; exact (h q hp h').1 hd
    have hh : q ≠ 3 := by rintro rfl; omega
    omega
  have ha : 1 < a := by
    by_contra! h'
    interval_cases a <;> norm_num at he <;> omega
  have hne : a ≠ 3 := by
    intro hh
    rw [hh] at he
    apply hc
    rw [show n = 7 by omega]
    decide
  obtain ⟨q,hp,hq,hd⟩ := SunIndex.two_neighbor ha hne
  rw [← he] at hd
  exact (h q hp hq).2 hd

lemma cofactor (hp : p.Prime) (hn : 4 ≤ n) (ho : Odd n) (hm : ¬(n+2).Prime)
    {m : ℕ} (he : n+1 = p*m ∨ n+2 = p*m) : 2 ≤ m := by
  by_contra! h
  interval_cases m
  · simp at he
  simp only [mul_one] at he
  rcases he with h|h
  · exact nonprime_left hn ho (h.symm ▸ hp)
  exact hm (h.symm ▸ hp)

lemma primitive_cycle (hn : 4 ≤ n) (ho : Odd n) (hc : ¬ n.Prime) (hm : ¬ (n+2).Prime) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Irreducible f → IsPreprimitive (toPermHom f.Gal A).range A →
    ∃ σ : f.Gal, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  intro f A hi hpr
  obtain ⟨q,hp,hq,hd⟩ := found hn ho hc
  obtain ⟨g,hg,hcy,hs⟩ := SunNewton.neighbor_cycle hp hq hd
  have hl : 2*q ≤ n+2 := by
    rcases hd with ⟨m,h⟩|⟨m,h⟩
    · have := Nat.mul_le_mul_left q (cofactor hp hn ho hm (Or.inl h))
      omega
    · have := Nat.mul_le_mul_left q (cofactor hp hn ho hm (Or.inr h))
      omega
  have hcard : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans
      ((natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n))
  have hnat : Nat.card A = n := Nat.card_eq_fintype_card.trans hcard
  have ha := SunShort.half hpr hg hcy (by rw [hs,hnat];omega)
  obtain ⟨τ,ht,htc⟩ := SunCycles.full_cycle ha (by omega)
    (fun he => by obtain ⟨a,ha⟩ := he; obtain ⟨b,hb⟩ := ho;omega)
  exact SunCycles.lift_cycle ht htc
open SunFamilies

lemma odd_primitive (ho : Odd n) (hm : ¬(n+2).Prime)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : Primitive n := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ n+2
  · obtain ⟨p,hp,h3,hd⟩ := h
    have hl := Nat.le_of_dvd (by omega : 0 < n+2) hd
    exact primitive hp h3 hd (lt_of_le_of_ne hl (fun he => hm (he ▸ hp))) hi
  push Not at h
  obtain ⟨a,ha⟩ := ho
  let e := (n+2).primeFactorsList.length
  have he : n+2 = 3^e := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hq hd
    have := hq.two_le
    have hl : q ≤ 3 := by by_contra! h'; exact h q hq h' hd
    have h2 : q ≠ 2 := by rintro rfl; omega
    omega
  have he' : 1 < e := by
    by_contra! hl
    interval_cases e
    · simp at he
    rw [pow_one] at he
    exact hm (he.symm ▸ Nat.prime_three)
  exact SunShift.shift_primitive Nat.prime_three (by decide) he' he hi

theorem odd_cycle (ho : Odd n)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : Cycle n := by
  have hn : 1 ≤ n := by obtain ⟨a,ha⟩ := ho; omega
  by_cases hm : (n+2).Prime
  · exact SunLift.prime_shift_cycle hn hm
  by_cases hc : n.Prime
  · exact prime_degree hc hi
  have hn' : 4 ≤ n := by
    by_contra! h
    interval_cases n <;> norm_num at *
  exact primitive_cycle hn' ho hc hm hi (odd_primitive ho hm hi)

theorem odd_many (ho : Odd n)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : {q | Witness n q}.Infinite :=
  many (by obtain ⟨a,ha⟩ := ho;omega) (odd_cycle ho hi)
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] hQ in
lemma fresh (hp : p.Prime) (he : (p:R) ∈ Q^e) (j : ℕ) :
    x^(p^j)-y^(p^j)-(x-y)^(p^j) ∈ Q^e := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ p j,pow_mul x,pow_mul y,pow_mul (x-y)]
    have hh := near_pow hp he (by simp : x^(p^j)-y^(p^j) ∈ Q^0)
    simpa using (Q^e).add_mem hh (pow_close ih p)

lemma uniform (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hj : 0 < j) (hj' : j < a) (hw : 0 < w)
    (hx : Exact Q (x-1) w) (hidx : p^j*(p-1)*w = e)
    (hh : x^(p^a)-1 ∈ Q^(a*e)) :
    (x-1)^(p^j*(p-1))+(p:R) ∈ Q^(e+p^j*w) := by
  let D := p^j*w
  have hD : 0 < D := Nat.mul_pos (pow_pos hp.pos _) hw
  have hD' : (p-1)*D = e := by unfold D;rw [← mul_assoc,mul_comm (p-1),hidx]
  have hle : D < e := by have := Nat.mul_le_mul_right D (by omega : 2 ≤ p-1);omega
  have ht := travel hp he h0 hx (k := j) hle
  have hl : x^(p^j)-1-(x-1)^(p^j) ∈ Q^e := by simpa using fresh (x := x) (y := 1) hp he.1 j
  have hm := pow_improve ht.1 (mem_pow hx.1 (p^j)) hl (by omega : 2 ≤ p-1)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hj'
  have ha : (x^(p^j))^(p^(b+1))-1^(p^(b+1)) ∈ Q^((b+2)*e) := by
    rw [one_pow,← pow_mul,← pow_add,show j+(b+1)=a by omega]
    exact Ideal.pow_le_pow_right (Nat.mul_le_mul_right _ (by omega)) hh
  have hth := threshold hp hp3 he h0 hD le_rfl (by simp : (1:R)-1 ∈ Q^D) ht hD' ha
  rw [← pow_mul] at hm
  convert (Q^(e+D)).sub_mem hth hm using 1
  ring
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

lemma scale {D : ℕ} (hp : p.Prime) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) (hD : (p-1)*D=e) (ht : d < e+D)
    (h : Exact Q (x^(p^j)-y^(p^j)) d) : ∃ t, Exact Q (x-y) t ∧ p^j*t = d := by
  induction j generalizing x y d with
  | zero => exact ⟨d,by simpa using h,by simp⟩
  | succ j ih =>
    rw [pow_succ p j,pow_mul x,pow_mul y] at h
    have hh : x^(p^j)-y^(p^j) ∉ Q^D := by
      intro h'
      apply h.2
      have he' : e+D = p*D := by rw [← hD,Nat.sub_mul,one_mul,Nat.sub_add_cancel
        (Nat.le_mul_of_pos_left D hp.pos)]
      exact Ideal.pow_le_pow_right ht (pow_error hp he.1 h' he'.le le_rfl)
    have hv := exact_ord Q (show x^(p^j)-y^(p^j) ≠ 0 from fun hz => hh (hz ▸ (Q^D).zero_mem))
    have hl : ord Q (x^(p^j)-y^(p^j)) < D := lt_of_not_ge fun h => hh (hv.lower h)
    obtain ⟨t,hx,ht'⟩ := ih (by omega) hv
    have hf := fast hp he h0 hv (by rw [← hD];exact Nat.mul_lt_mul_of_pos_left hl (Nat.sub_pos_of_lt hp.one_lt))
    exact ⟨t,hx,by rw [pow_succ',mul_assoc,ht']; exact hf.unique h⟩

lemma boost (hp : p.Prime) (hp3 : 3 < p) (he : Exact Q (p:R) e)
    (h0 : Q ≠ ⊥) {D r : ℕ} (hD : (p-1)*D=e) (hDe : D ≤ e) (ha : 0 < a)
    (hr : p*r=e) (hx : x-1 ∈ Q^r) {u : R}
    (hz : x^(p^a)-1-(p:R)^a*u ∈ Q^(a*e+D)) :
    (x-1)^p-(p:R)*(u-(x-1)) ∈ Q^(e+D) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have h2 : D ≤ 2*r := by
    apply le_of_mul_le_mul_left _ hp.pos
    rw [mul_left_comm p 2,hr]
    rw [Nat.sub_mul,one_mul] at hD
    have := Nat.le_mul_of_pos_left D hp.pos
    omega
  have hxp : x^p-1 ∈ Q^e := by simpa using pow_error hp he.1 hx hr.ge (by omega)
  have ht := amplify hp hp3 he.1 hDe (by simp : (1:R)-1 ∈ Q^D) le_rfl hxp a
  rw [one_pow,← pow_mul,← pow_succ',← Nat.succ_mul] at ht
  have hh := (Q^((a+1)*e+D)).sub_mem hz ht
  have hf : x^p-1-(p:R)*u ∈ Q^(e+D) := by
    apply cancel h0 (he.pow h0 a)
    rw [← add_assoc,← Nat.succ_mul]
    convert hh using 1
    simp only [Nat.succ_eq_add_one,pow_succ (p:R)]
    ring
  obtain ⟨c,hc⟩ := SunLayer.shift hp x 1
  rw [one_pow,one_pow] at hc
  have hm := Ideal.pow_le_pow_right (Nat.add_le_add_left h2 e) (mem_mul he.1 (mem_pow hx 2))
  rw [hc] at hf
  convert (Q^(e+D)).sub_mem hf (Ideal.mul_mem_right c _ hm) using 1
  ring
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

def kept (Q : Ideal (𝓞 L)) {A : Type} [MulAction (Q.inertia Gal(L/ℚ)) A] (i : A) (x : 𝓞 L) : Prop :=
  ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x

def rep (Q : Ideal (𝓞 L)) {A : Type} [MulAction (Q.inertia Gal(L/ℚ)) A] (i : A)
    (p k d : ℕ) (x : 𝓞 L) : Prop :=
  ∃ y : 𝓞 L, kept Q i y ∧ x-y^(p^k) ∈ Q^d

omit [Finite A] in
lemma residue_power (b : 𝓞 L) (k : ℕ) :
    ∃ v : 𝓞 L, kept Q i v ∧ b-v^(p^k) ∈ Q := by
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let q := Ideal.Quotient.mk Q
  have hpf : (p : K) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpf
  have hs : Function.Surjective (fun z : K => z^(p^k)) := by
    apply Finite.surjective_of_injective
    intro a b h
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := p^k)
    change a^(p^k) = b^(p^k) at h
    rw [sub_pow_char_pow,h,sub_self]
  obtain ⟨a,ha⟩ := hs (q b)
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨v,hv,hv'⟩ := lift_residue Q u
  refine ⟨v,fun σ _ => hv σ,Ideal.Quotient.eq.mp ?_⟩
  change q b = q _
  change (q u)^(p^k) = q b at ha
  rw [map_pow,← ha,show q u = q v from Ideal.Quotient.eq.mpr hv']

omit [Finite A] in
lemma represent {D : ℕ} (hD : D ≤ Q.ramificationIdx ℤ)
    (hπ : Exact Q x w) (hk : kept Q i x)
    (hl : ∀ z, kept Q i z → ∀ t < D, Exact Q (y-z^(p^k)) t → p^k*w ∣ t) :
    rep Q i p k D y := by
  induction D with
  | zero => exact ⟨0,fun σ _ => smul_zero _,by simp⟩
  | succ D ih =>
    obtain ⟨u,hu,hu'⟩ := ih (by omega) (fun z hz t ht => hl z hz t (by omega))
    by_cases h : y-u^(p^k) ∈ Q^(D+1)
    · exact ⟨u,hu,h⟩
    obtain ⟨r,hr⟩ := hl u hu D (by omega) ⟨hu',h⟩
    have ht : Exact Q ((x^r)^(p^k)) D := by
      rw [hr,show p^k*w*r=p^k*(r*w) by ring]
      exact (hπ.pow (over_ne p Q) r).pow (over_ne p Q) _
    obtain ⟨b,hb⟩ := expand ht hu' (over_ne p Q)
    obtain ⟨v,hv,hv'⟩ := residue_power (p := p) (i := i) b k (Q := Q)
    have hm := Ideal.mul_mem_mul ht.1 hv'
    rw [← pow_succ] at hm
    have hf := fresh (x := u+v*x^r) (y := u) hp.out (ram_exact (p := p) Q).1 k
    rw [show u+v*x^r-u=v*x^r by ring,mul_pow] at hf
    refine ⟨u+v*x^r,fun σ hσ => ?_,?_⟩
    · rw [smul_add,smul_mul',smul_pow',hu σ hσ,hv σ hσ,hk σ hσ]
    convert (Q^(D+1)).sub_mem ((Q^(D+1)).add_mem hb hm) (Ideal.pow_le_pow_right hD hf) using 1
    ring
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

def law {R : Type} [CommRing R] (m n : ℕ) (u t : R) :=
  (m:R)*(1-t^n*u)-(t^m-1)

omit [IsDedekindDomain R] hQ in
lemma tilt (ht : y-x ∈ Q^d) (hd : 0 < d) {r : ℕ} (hr : 0 < r) :
    x*(y^r-x^r)-(r:R)*x^r*(y-x) ∈ Q^(d+1) := by
  have hh := linear x ht r
  rw [add_sub_cancel] at hh
  have hf := Ideal.mul_mem_left _ x (Ideal.pow_le_pow_right (by omega : d+1 ≤ 2*d) hh)
  have h : x*x^(r-1)=x^r := by rw [← pow_succ',Nat.sub_add_cancel hr]
  convert hf using 1
  linear_combination (r:R)*(y-x)*h

lemma incline {u : R} {n : ℕ} (h0 : Q ≠ ⊥) (hd : 0 < d)
    (hm : 0 < m) (hn : 0 < n) (hm' : (m:R) ∉ Q) (hn' : (n:R)+1 ∈ Q)
    (hx : x^m-1 ∈ Q) (hu : 1-x^n*u ∉ Q) (ht : Exact Q (y-x) d) :
    Exact Q (law m n u y-law m n u x) d := by
  let b := (m:R)*(-(n:R)*x^n*u-x^m)
  have hb : b ∉ Q := by
    have hu' : -(n:R)*x^n*u-x^m ∉ Q := by
      intro h
      apply hu
      convert Q.neg_mem (Q.add_mem (Q.add_mem h hx) (Ideal.mul_mem_right (x^n*u) _ hn')) using 1
      ring
    exact hQ.isPrime.mul_notMem hm' hu'
  have hl : x*(law m n u y-law m n u x)-b*(y-x) ∈ Q^(d+1) := by
    have h1 := Ideal.mul_mem_left _ (-(m:R)*u) (tilt ht.1 hd hn)
    convert (Q^(d+1)).sub_mem h1 (tilt ht.1 hd hm) using 1
    unfold law b
    ring
  have hb' := (unit hb).mul ht h0
  rw [zero_add] at hb'
  have hh := hb'.add_hi hl
  rw [add_sub_cancel] at hh
  have hx' : x ∉ Q := by
    intro h
    exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (by simpa using Q.sub_mem (Ideal.pow_mem_of_mem Q h m hm) hx))
  exact (hh.div (unit hx') h0).2
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] in
lemma fresh_law (hp : p.Prime) (he : (p:R) ∈ Q^e) (he' : 0 < e) (j m n : ℕ) :
    law m n (x^(p^j)) (y^(p^j)) - (law m n x y)^(p^j) ∈ Q^e := by
  let K := R ⧸ Q^e
  have hne : Q^e ≠ ⊤ := fun ht => hQ.isPrime.ne_top (top_unique
    (ht ▸ (show Q^e ≤ Q by simpa using Ideal.pow_le_pow_right (I := Q) he')))
  let : Nontrivial K := Ideal.Quotient.nontrivial_iff.mpr hne
  let q := Ideal.Quotient.mk (Q^e)
  have hpf : (p : K) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr he
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hpf
  apply Ideal.Quotient.eq.mp
  have hr (z : R) : q (z^(p^j)) = iterateFrobenius K p j (q z) := map_pow q _ _
  rw [hr]
  simp only [law,map_sub,map_mul,map_one,map_natCast,map_pow,iterateFrobenius_def]
  rfl

omit [IsDedekindDomain R] hQ in
lemma power_delta (hp : p.Prime) (he : (p:R) ∈ Q^e) {D : ℕ} (hD : (p-1)*D=e)
    (hDe : D ≤ e) (h : x-y^(p^k) ∈ Q^D) (m : ℕ) :
    (x^m-1)^p-(y^m-1)^(p^(k+1)) ∈ Q^(e+D) := by
  have hm := pow_close h m
  rw [← pow_mul,mul_comm (p^k),pow_mul y] at hm
  have hf := fresh (x := y^m) (y := 1) hp he k
  rw [one_pow] at hf
  have hh : x^m-1-(y^m-1)^(p^k) ∈ Q^D := by
    convert (Q^D).add_mem hm (Ideal.pow_le_pow_right hDe hf) using 1
    ring
  rw [pow_succ p k,pow_mul (y^m-1)]
  apply pow_error hp he hh _ le_rfl
  rw [← hD,Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left D hp.pos)]
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1000000 in
lemma test (hp3 : 3 < p) {f : 𝓞 L} {D : ℕ}
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 0 < s)
    (hD : (p-1)*D=Q.ramificationIdx ℤ) (hDe : D ≤ Q.ramificationIdx ℤ)
    (hπ : kept Q i x) (hπ' : x^s+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+D))
    (hk : p^(k+1) ∣ s)
    (h : (y^m-1)^p-(p:𝓞 L)*f ∈ Q^(Q.ramificationIdx ℤ+D))
    (hy : rep Q i p k D y) (hz : kept Q i z)
    (hd : d < D) (hf : Exact Q (z^(p^(k+1))-f) d) :
    p^(k+1)*w ∣ d := by
  let e := Q.ramificationIdx ℤ
  obtain ⟨r,hr⟩ := hk
  obtain ⟨v,hv,hv'⟩ := hy
  have he := ram_exact (p := p) Q
  have hv1 := power_delta hp.out he.1 hD hDe hv' m
  have ho : Odd (p^(k+1)) := (hp.out.odd_of_ne_two (by omega)).pow
  have h1 : (-(x^r*z))^(p^(k+1))-(p:𝓞 L)*z^(p^(k+1)) ∈ Q^(e+D) := by
    rw [ho.neg_pow,mul_pow,← pow_mul,mul_comm r,← hr]
    convert (Q^(e+D)).neg_mem (Ideal.mul_mem_right (z^(p^(k+1))) _ hπ') using 1
    ring
  have h2 := he.mul hf (over_ne p Q)
  have hv2 : Exact Q ((-(x^r*z))^(p^(k+1))-(v^m-1)^(p^(k+1))) (e+d) := by
    have hl := (Q^(e+D)).add_mem ((Q^(e+D)).sub_mem h1 h) hv1
    have hh := h2.add_hi (Ideal.pow_le_pow_right (Nat.add_le_add_left hd e) hl)
    convert hh using 1
    ring
  obtain ⟨t,ht,ht'⟩ := scale hp.out he (over_ne p Q) hD (by omega) hv2
  have hw := sub_order (p := p) hs hidx hs0 (fun σ hσ => by
    rw [smul_sub,smul_neg,smul_mul',smul_pow',smul_sub,smul_pow',smul_one,hπ σ hσ,hz σ hσ,hv σ hσ]) ht
  have hdiv : p^(k+1)*w ∣ e+d := ht' ▸ Nat.mul_dvd_mul_left _ hw
  exact (Nat.dvd_add_right (show p^(k+1)*w ∣ e by
    unfold e;rw [← hidx];exact Nat.mul_dvd_mul_right (show p^(k+1) ∣ s from ⟨r,hr⟩) _)).mp hdiv
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

omit [IsGalois ℚ L] [NumberField L] hQ in
lemma switch {t : ℕ} (h : Exact Q (x-y) t) : Exact Q (y-x) t := by
  rw [← neg_sub]
  simpa only [Exact,neg_mem_iff] using h

set_option maxHeartbeats 1300000 in
lemma step (hp3 : 3 < p) {D : ℕ}
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 0 < s)
    (hD : (p-1)*D=Q.ramificationIdx ℤ) (hDe : D ≤ Q.ramificationIdx ℤ)
    (hπ : kept Q i x) (hπ' : x^s+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+D))
    (hx : Exact Q x w) (hm : 0 < m) (hn : 0 < n) (hm' : ¬p ∣ m)
    (hn' : p ∣ n+1) (hy : y^m-1 ∈ Q)
    (hk : p^(k+1) ∣ s) (hz : kept Q i z)
    (hu : 1-y^n*z^(p^(k+1)) ∉ Q)
    (h : (y^m-1)^p-(p:𝓞 L)*law m n (z^(p^(k+1))) y ∈ Q^(Q.ramificationIdx ℤ+D))
    (hv : rep Q i p k D y) :
    rep Q i p (k+1) D y := by
  apply represent hDe hx hπ
  intro b hb t ht hbt
  by_cases ht' : t = 0
  · rw [ht'];exact dvd_zero _
  have h0 := over_ne p Q
  have hnt : (n:𝓞 L)+1 ∈ Q := by rw [← Nat.cast_add_one];exact (under_nat (p := p) Q).mpr hn'
  have h1 := incline h0 (Nat.pos_of_ne_zero ht') hm hn (mt (under_nat (p := p) Q).mp hm')
    hnt hy hu (switch hbt)
  have he := ram_exact (p := p) Q
  have h2 := fresh_law (x := z) (y := b) hp.out he.1 (by omega) (k+1) m n
  have h3 := h1.add_hi (Ideal.pow_le_pow_right (ht.trans_le hDe) ((Q^_).neg_mem h2))
  have hf : Exact Q ((law m n z b)^(p^(k+1))-law m n (z^(p^(k+1))) y) t := by
    convert h3 using 1
    ring
  exact test hp3 hs hidx hs0 hD hDe hπ hπ' hk h hv (fun σ hσ => by
    simp only [law,smul_sub,smul_mul',smul_pow',smul_one,invariant_nat,hz σ hσ,hb σ hσ]) ht hf

lemma lift_power (hp3 : 3 < p) {D : ℕ}
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 0 < s)
    (hD : (p-1)*D=Q.ramificationIdx ℤ) (hDe : D ≤ Q.ramificationIdx ℤ)
    (hπ : kept Q i x) (hπ' : x^s+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+D))
    (hx : Exact Q x w) (hm : 0 < m) (hn : 0 < n) (hm' : ¬p ∣ m)
    (hn' : p ∣ n+1) (hy : y^m-1 ∈ Q) (hy' : kept Q i y)
    (hk : p^k ∣ s) (hz : kept Q i z)
    (hu : 1-y^n*z^(p^k) ∉ Q)
    (h : (y^m-1)^p-(p:𝓞 L)*law m n (z^(p^k)) y ∈ Q^(Q.ramificationIdx ℤ+D)) :
    rep Q i p k D y := by
  induction k generalizing z with
  | zero => exact ⟨y,hy',by simp⟩
  | succ k ih =>
    refine step hp3 hs hidx hs0 hD hDe hπ hπ' hx hm hn hm' hn' hy hk hz hu h ?_
    apply ih ((pow_dvd_pow p (Nat.le_succ k)).trans hk) (z := z^p)
      (fun σ hσ => by rw [smul_pow',hz σ hσ])
    · rwa [← pow_mul,← pow_succ']
    rwa [← pow_mul,← pow_succ']
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

omit [Finite A] in
lemma deep_fixed (hf : ∀ σ : Q.inertia Gal(L/ℚ), σ.val • x = x) (k : ℕ) :
    ∃ v, kept Q i v ∧ v^(p^k)-x ∈ Q^(Q.ramificationIdx ℤ) := by
  obtain ⟨u,_,hu⟩ := residue_power (p := p) (i := i) x k (Q := Q)
  obtain ⟨v,hv,hv'⟩ := lift_residue Q u
  refine ⟨v,fun σ _ => hv σ,fixed_high (p := p) (fun σ => ?_) ?_⟩
  · rw [smul_sub,smul_pow',hv σ,hf σ]
  · have h := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow u v (p^k)) hv'
    simpa using Q.neg_mem (Q.add_mem hu h)

set_option maxHeartbeats 900000 in
omit [Finite A] in
lemma offset {u : 𝓞 L} (hm : ¬p ∣ m) (hn : p ∣ n+1)
    (hy : y ∉ Q) (hd : 0 < d) (hd' : d < Q.ramificationIdx ℤ)
    (hw : Exact Q (y^m-1) d) (hu : u^(n+1)-1 ∈ Q^(d+1))
    (hδ : (y*u)^m-1 ∈ Q^(d+1)) (k : ℕ) :
    ∃ v, kept Q i v ∧ Exact Q (v^(p^k)-law m n u (y*u)) d := by
  obtain ⟨b,hb,hb'⟩ := lift_residue Q y
  have h0 := over_ne p Q
  have hb1 : b^m-1 ∈ Q := by
    have ht := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow y b m) hb'
    simpa using Q.sub_mem (hw.pos.mp hd) ht
  have hb2 := fixed_high (p := p) (x := b^m-1)
    (fun σ => by rw [smul_sub,smul_pow',hb σ,smul_one]) hb1
  have hdiff : Exact Q (y^m-b^m) d := by
    simpa using hw.add_hi ((Q^(d+1)).neg_mem (Ideal.pow_le_pow_right hd' hb2))
  have hx : Exact Q (y-b) d := by
    have ht := unit (slope hm hy hb')
    rw [← geom_sum₂_mul] at hdiff
    exact (hdiff.div ht h0).2
  have hn' : ¬p ∣ n := fun h => hp.out.not_dvd_one ((Nat.dvd_add_right h).mp hn)
  have ht := (unit (slope hn' hy hb')).mul hx h0
  rw [geom_sum₂_mul,zero_add] at ht
  have ht' := (unit (show (m:𝓞 L) ∉ Q from mt (under_nat (p := p) Q).mp hm)).mul ht h0
  rw [zero_add] at ht'
  obtain ⟨v,hv,hv'⟩ := deep_fixed (p := p) (i := i) (Q := Q) (x := (m:𝓞 L)*(1-b^n))
    (fun σ => by rw [smul_mul',invariant_nat,smul_sub,smul_one,smul_pow',hb σ]) k
  have h1 := (Q^(d+1)).add_mem (Ideal.pow_le_pow_right hd' hv')
    (Ideal.mul_mem_left _ ((m:𝓞 L)*y^n) hu)
  refine ⟨v,hv,?_⟩
  convert ht'.add_hi ((Q^(d+1)).add_mem h1 hδ) using 1
  unfold law
  rw [mul_pow y u n,pow_succ u]
  ring
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1300000 in
lemma conflict (hp3 : 3 < p) {D : ℕ}
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs0 : 0 < s)
    (hD : (p-1)*D=Q.ramificationIdx ℤ) (hDe : D ≤ Q.ramificationIdx ℤ)
    (hπ : kept Q i x) (hπ' : x^s+(p:𝓞 L) ∈ Q^(Q.ramificationIdx ℤ+D))
    (hx : Exact Q x w) (hm : ¬p ∣ m) (hn : 0 < n) (hn' : p ∣ n+1)
    (hk : p^(k+1) ∣ s)
    (hy : y ∉ Q) (hy1 : 1-y^n ∉ Q) (hy' : kept Q i y) (hz : kept Q i z)
    (hd : 0 < d) (hd' : d < D) (hd'' : d = p^k*w) (hw : Exact Q (y^m-1) d)
    (hu : (z^(p^k))^(n+1)-1 ∈ Q^(d+1))
    (hδ : (y*z^(p^k))^m-1 ∈ Q^(d+1))
    (h : ((y*z^(p^k))^m-1)^p-(p:𝓞 L)*law m n (z^(p^k)) (y*z^(p^k)) ∈ Q^(Q.ramificationIdx ℤ+D)) :
    False := by
  have hq : (z^(p^k))^(n+1)-1 ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ d+1 by omega) hu
  have hh : 1-(y*z^(p^k))^n*z^(p^k) ∉ Q := by
    intro hf
    apply hy1
    convert Q.add_mem hf (Ideal.mul_mem_left Q (y^n) hq) using 1
    rw [mul_pow,pow_succ]
    ring
  have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro rfl;simp at hm)
  have hyy : (y*z^(p^k))^m-1 ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ d+1 by omega) hδ
  have hl := lift_power hp3 hs hidx hs0 hD hDe hπ hπ' hx hm' hn hm hn' hyy
    (fun σ hσ => by rw [smul_mul',smul_pow',hy' σ hσ,hz σ hσ])
    ((pow_dvd_pow p (Nat.le_succ k)).trans hk) hz hh h
  obtain ⟨v,hv,hv'⟩ := offset (i := i) hm hn' hy hd (hd'.trans_le hDe) hw hu hδ (k+1)
  have hdvd := test hp3 hs hidx hs0 hD hDe hπ hπ' hk h hl hv hd' hv'
  rw [pow_succ',mul_assoc,← hd''] at hdvd
  exact (show d < p*d by simpa using Nat.mul_lt_mul_of_pos_right hp.out.one_lt hd).not_ge (Nat.le_of_dvd hd hdvd)
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [hQ : Q.IsMaximal]
    {p a m e s w d j k : ℕ} {x y : R}

omit [IsDedekindDomain R] hQ in
lemma rotate {r t : ℕ} (hp : p.Prime) (he : (p:R) ∈ Q^e)
    (ha : 0 < a) (ht : 0 < t) (hr : r ≤ e)
    (hx : (x^m)^(p^a)-1 ∈ Q^(a*e))
    (c : ℕ) (hc : y^m-((x^m)^(p^t))^c ∈ Q^r) :
    let z := x^(c*(p^a-1))
    let u := z^(p^t)
    (y*u)^m-1 ∈ Q^r ∧ (u^m)^(p^a)-1 ∈ Q^(a*e+e) := by
  intro z u
  have ha' := Nat.le_mul_of_pos_left e ha
  have hu : u^m = (((x^m)^(p^t))^c)^(p^a-1) := by
    unfold u z
    simp only [← pow_mul]
    ring_nf
  constructor
  · have h1 := Ideal.mul_mem_right (u^m) _ hc
    have h2 := unit_diff hx (p^t*c)
    rw [mul_pow]
    have h3 : ((x^m)^(p^t))^c*u^m-1 ∈ Q^r := by
      rw [hu,← pow_succ',Nat.sub_add_cancel (pow_pos hp.pos _),← pow_mul ((x^m)^(p^t)),← pow_mul (x^m),← mul_assoc,mul_comm _ (p^a),pow_mul (x^m)]
      exact Ideal.pow_le_pow_right (hr.trans ha') h2
    convert (Q^r).add_mem h1 h3 using 1
    ring
  obtain ⟨b,hb⟩ := dvd_pow_self p ht.ne'
  have h4 : ((x^m)^(p^a))^p-1 ∈ Q^(a*e+e) := by
    simpa using pow_error hp he hx (by have := Nat.mul_le_mul_right (a*e) hp.two_le;omega)
      (by omega : a*e+e ≤ e+a*e)
  rw [hu]
  convert unit_diff h4 (b*c*(p^a-1)) using 2
  simp only [← pow_mul,hb]
  ring_nf

omit [IsDedekindDomain R] hQ in
lemma law_value {u : R} {n D : ℕ} (hN : n+1 = p^a*m)
    (he : (p:R) ∈ Q^e) (hD : D ≤ a*e) (hD' : D ≤ e)
    (hu : (u^m)^(p^a)-1 ∈ Q^(a*e+e))
    (hy : y*((y^m)^(p^a)-1) = (p:R)^a*m*(y-1))
    (hy' : (y^m)^(p^a)-1 ∈ Q^(a*e)) :
    ((y*u)^m)^(p^a)-1-(p:R)^a*((m:R)*(1-(y*u)^n*u)) ∈ Q^(a*e+D) := by
  have hy0 : y^(n+1)-1 ∈ Q^(a*e) := by rw [hN,mul_comm (p^a),pow_mul y]; exact hy'
  have hy1 : y*(y^(n+1)-1) = (p:R)^a*m*(y-1) := by rw [hN,mul_comm (p^a),pow_mul y];exact hy
  have hu' : u^(n+1)-1 ∈ Q^(a*e+D) := by
    rw [hN,mul_comm (p^a),pow_mul u]
    exact Ideal.pow_le_pow_right (Nat.add_le_add_left hD' _) hu
  have ht := (Q^(a*e+D)).add_mem
    (Ideal.mul_mem_left _ (y^(n+1)+(p:R)^a*m*y^n) hu')
    ((Q^(a*e+D)).sub_mem (Ideal.mul_mem_left _ (y^n) (show
      y*(y^(n+1)-1)-(p:R)^a*m*(y-1) ∈ Q^(a*e+D) from by rw [hy1,sub_self];simp))
      (mem_mul hy0 (Ideal.pow_le_pow_right hD hy0)))
  have hv := mem_mul (mem_pow he a) (Ideal.mul_mem_left _ (m:R) (Ideal.pow_le_pow_right hD hy0))
  rw [← pow_mul,mul_comm m,← hN,mul_pow]
  convert (Q^(a*e+D)).add_mem ht hv using 1
  rw [mul_pow y u n,pow_succ y,pow_succ u]
  ring
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 2000000 in
lemma unequal {t : ℕ} (hp3 : 3 < p) (ht : 0 < t) (htj : t < j) (hja : j < a)
    (hm : ¬p ∣ m) (hn : 0 < n) (hN : n+1 = p^a*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hr' : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hx0 : x ∉ Q) (hy0 : y ∉ Q) (hy1 : 1-y ∉ Q)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^j*(p-1))
    (hidx : p^j*(p-1)*w = Q.ramificationIdx ℤ) (hw : 0 < w)
    (hxk : kept Q i x) (hyk : kept Q i y)
    (hx : Exact Q (x^m-1) w) (hy : Exact Q (y^m-1) (p^t*w)) : False := by
  let e := Q.ramificationIdx ℤ
  let D := p^j*w
  let r := p^(j-1)*(p-1)*w
  let d := p^t*w
  have hD : (p-1)*D=e := by unfold D e;rw [← mul_assoc,mul_comm (p-1),hidx]
  have hDe : D ≤ e := (Nat.le_mul_of_pos_left D (by omega : 0 < p-1)).trans_eq hD
  have hrp : p*r=e := by
    unfold r e
    rw [← mul_assoc,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ j),hidx]
  have hre : r ≤ e := (Nat.le_mul_of_pos_left r hp.out.pos).trans_eq hrp
  have hd : 0 < d := Nat.mul_pos (pow_pos hp.out.pos _) hw
  have hdD : d < D := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.out.one_lt htj) hw
  have hdr : d < r := by
    have h1 := Nat.pow_le_pow_right hp.out.pos (show t ≤ j-1 by omega)
    have h2 : p^(j-1) < p^(j-1)*(p-1) := by
      simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < p-1) (pow_pos hp.out.pos (j-1))
    exact Nat.mul_lt_mul_of_pos_right (h1.trans_lt h2) hw
  have h0 := over_ne p Q
  have he := ram_exact (p := p) Q
  have ha : 0 < a := by omega
  have hpN : p ∣ n+1 := by rw [hN];exact dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have hx' := high_value (Or.inl hN) hr hx0
  have hy' := high_value (Or.inl hN) hr' hy0
  have hπ' := uniform hp.out hp3 he h0 (by omega) hja hw hx hidx hx'
  have hv := travel hp.out he h0 hx (k := t) (hdD.trans_le hDe)
  have hv' : ((x^m)^(p^t))^(p^a)-1 ∈ Q^(a*e) := by
    rw [← pow_mul,mul_comm (p^t),pow_mul (x^m)]
    exact unit_diff hx' _
  have hidx' : p^(j-t)*(p-1)*d=e := by
    unfold d e
    rw [← mul_assoc,mul_right_comm (p^(j-t)) (p-1),← pow_add,Nat.sub_add_cancel htj.le,hidx]
  obtain ⟨c,hc⟩ := exponent hp3 ha hd hv hy hidx' hv' hy' hdr.le hrp.le
  let z := x^(c*(p^a-1))
  let u := z^(p^t)
  obtain ⟨hδ,hu⟩ := rotate hp.out he.1 ha ht hre hx' c hc
  have hDe' : D ≤ a*e := hDe.trans (Nat.le_mul_of_pos_left e ha)
  have hv0 := law_value hN he.1 hDe' hDe hu ((equations hr').1 hN) hy'
  have hboost := boost hp.out hp3 he h0 hD hDe ha hrp hδ hv0
  have hys : y^(n+1)-1 ∈ Q := by
    rw [hN,mul_comm (p^a),pow_mul y]
    simpa using Ideal.pow_le_pow_right (show 1 ≤ a*e by omega) hy'
  have hys' : 1-y^n ∉ Q := by
    intro h
    exact hy1 (by convert Q.neg_mem (Q.add_mem hys (Ideal.mul_mem_left Q y h)) using 1
                  rw [pow_succ'];ring)
  have hsu : u^(n+1)-1 ∈ Q^(d+1) := by
    rw [hN,mul_comm (p^a),pow_mul u]
    exact Ideal.pow_le_pow_right (by omega : d+1 ≤ a*e+e) hu
  exact conflict hp3 hs hidx (by have := pow_pos hp.out.pos j;exact Nat.mul_pos this (by omega))
    hD hDe (fun σ hσ => by rw [smul_sub,smul_pow',smul_one,hxk σ hσ]) hπ'
    hx hm hn hpN (dvd_mul_of_dvd_left (pow_dvd_pow p htj) _) hy0 hys' hyk
    (z := z) (fun σ hσ => by unfold z;rw [smul_pow',hxk σ hσ])
    hd hdD rfl hy hsu (Ideal.pow_le_pow_right hdr hδ) hboost
end SunFull
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p a l t j k : ℕ} {b i : A} {C : Set A}

set_option maxHeartbeats 1000000 in
lemma pick (hp : p.Prime) (hp3 : 3 < p)
    (hC : IsBlock G C) (hs : p ∣ (orbit G C).ncard)
    (ho : ∀ i ∈ C, ∃ j, (orbit G i).ncard = size p j)
    (htwin : ∀ i ∈ C, ∀ j ∈ C, ¬p ∣ (C ∩ orbit G j).ncard →
      (orbit G j).ncard = (orbit G i).ncard → j ∈ orbit G i)
    (hc : p ∣ C.ncard+1) :
    ∃ i ∈ C, ¬p ∣ (C ∩ orbit G i).ncard ∧ 1 < (C ∩ orbit G i).ncard ∧
      ∃ k : ℕ, 0 < k ∧ (orbit G i).ncard = p^k*(p-1) ∧ p^k ∣ (orbit G C).ncard := by
  let D := good p G C
  have hD : p ∣ D.ncard+1 := by
    have hh := Set.ncard_sdiff_add_ncard_of_subset (show D ⊆ C from fun _ h => h.1)
    rw [← hh,add_assoc] at hc
    exact (Nat.dvd_add_right (rest hC)).mp hc
  let U := {i ∈ D | (orbit G i).ncard = p}
  let V := {i ∈ D | (orbit G i).ncard ≠ p}
  have he : D.ncard = U.ncard + V.ncard := by
    have hh : D = U ∪ V := by ext i; simp only [U,V,Set.mem_union,Set.mem_ofPred_eq]; tauto
    rw [hh,Set.ncard_union_eq (Set.disjoint_left.mpr (fun _ hu hv => hv.2 hu.2))]
  have hU : U.ncard ≤ 1 := by
    rcases U.eq_empty_or_nonempty with h|⟨i,hi,hio⟩
    · simp [h]
    have heq : U ⊆ C ∩ orbit G i :=
      fun _ h => ⟨h.1.1,htwin _ hi.1 _ h.1.1 h.1.2 (h.2.trans hio.symm)⟩
    let : Fact p.Prime := ⟨hp⟩
    exact (Set.ncard_le_ncard heq).trans (Nat.le_of_dvd (by decide : 0<1)
      (small_cut hC hi.1 hs (by simpa)))
  have hV : 1 < V.ncard := by
    have := Nat.le_of_dvd (by omega : 0 < D.ncard+1) hD
    omega
  let l := (orbit G C).ncard
  have hhigh (i : A) (hi : i ∈ V) :
      (orbit G i).ncard = p^(l.factorization p)*(p-1) := by
    obtain ⟨j,hj⟩ := ho i hi.1.1
    have hj' : j ≠ 0 := by rintro rfl;exact hi.2 hj
    simp only [size,if_neg hj'] at hj
    have hmass : l*(C ∩ orbit G i).ncard = p^j*(p-1) := (mass hC hi.1.1).symm.trans hj
    rw [(high hp hp3 hi.1.2 hmass).1,hj]
  obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite V)).mp (by omega)
  have hsub : V ⊆ C ∩ orbit G i := fun j h => ⟨h.1.1,htwin _ hi.1.1 _ h.1.1 h.1.2
    ((hhigh j h).trans (hhigh i hi).symm)⟩
  have hpos : 0 < l := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit_self _⟩
  exact ⟨i,hi.1.1,hi.1.2,hV.trans_le (Set.ncard_le_ncard hsub),l.factorization p,
    (hp.dvd_iff_one_le_factorization hpos.ne').mp hs,hhigh i hi,Nat.ordProj_dvd l p⟩

lemma next_index (hp : p.Prime) (hp3 : 3 < p) (hk : 0 < k)
    (hC : IsBlock G C) (hs : p^k ∣ (orbit G C).ncard)
    (hi : i ∈ C) (hi' : p ∣ (C ∩ orbit G i).ncard)
    (ho : (orbit G i).ncard = size p j) : k < j := by
  have hl : p^(k+1) ∣ size p j := by
    rw [← ho,mass hC hi,pow_succ]
    exact Nat.mul_dvd_mul hs hi'
  by_contra! h
  have hh := (pow_dvd_pow p (Nat.succ_le_succ h)).trans hl
  rw [pow_succ] at hh
  by_cases hj : j = 0
  · change p^(k+1) ∣ _ at hl
    rw [hj] at hl
    exact (Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < k+1)).not_ge (by
      rw [pow_one];exact Nat.le_of_dvd hp.pos hl)
  rw [size,if_neg hj] at hh
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hh)
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}
open Finset

set_option maxHeartbeats 700000 in
include p in
lemma power_action {u : 𝓞 L} {s t : ℕ} {S : Set A} {j : A}
    (ht : S.ncard = t) (htp : ¬ p ∣ t) (ht0 : 0 < t)
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) S).ncard = s)
    (hidx : s*(t*w) = Q.ramificationIdx ℤ) (hs : 0 < s) (hw : 0 < w)
    (y : A → 𝓞 L)
    (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), y (σ • i) = σ.val • y i)
    (hy : ∀ k ∈ S, Exact Q (y k) w) (hj : j ∈ S)
    (hi : Exact Q u w) (hkept : kept Q i u) (σ : Q.inertia Gal(L/ℚ)) (hσ : σ • i = i)
    (hσ' : σ • j ∈ S) : σ • j = j := by
  have hd := inner (p := p) ht htp ht0 hsize hidx hs hw y he hy hj
  let T := S.toFinset.erase j
  have ht' : T.card = t-1 := by
    rw [card_erase_of_mem (Set.mem_toFinset.mpr hj),← ht,Set.ncard_eq_toFinset_card']
  rw [← ht'] at hd
  have hl (k : A) (hk : k ∈ T) : y j-y k ∈ Q^w :=
    (Q^w).sub_mem (hy j hj).1 (hy k (Set.mem_toFinset.mp (mem_erase.mp hk).2)).1
  by_contra hn
  apply tight T (fun k => y j-y k) hl hd (σ • j) (mem_erase.mpr ⟨hn,Set.mem_toFinset.mpr hσ'⟩)
  rw [he]
  exact first_order (p := p) hi (hy j hj).1 σ (hkept σ hσ)

set_option maxHeartbeats 800000 in
lemma same_power {u : 𝓞 L} {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C)
    {j : A} (hi : i ∈ C) (hj : j ∈ C)
    (htp : ¬p ∣ (C ∩ orbit (Q.inertia Gal(L/ℚ)) j).ncard)
    (hidx : (orbit (Q.inertia Gal(L/ℚ)) j).ncard*w = Q.ramificationIdx ℤ) (hw : 0 < w)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hxi : Exact Q u w) (hxj : Exact Q (x j^m-1) w)
    (hkept : kept Q i u)
    (σ : Q.inertia Gal(L/ℚ)) (hσ : σ • i = i) : σ • j = j := by
  let I := Q.inertia Gal(L/ℚ)
  let S := C ∩ orbit I j
  have hj' : j ∈ S := ⟨hj,mem_orbit_self _⟩
  have ht0 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,hj'⟩
  have hs0 : 0 < (orbit I C).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨_,mem_orbit_self _⟩
  have he' (σ : I) (k : A) : x (σ • k)^m-1 = σ.val • (x k^m-1) := by
    rw [smul_sub,smul_pow',smul_one,show x (σ • k) = σ.val • x k from he _ _]
  rw [mass hC hj,mul_assoc] at hidx
  refine power_action (p := p) (S := S) rfl htp ht0 (cut hC hj).2 hidx
    hs0 hw (fun k => x k^m-1) he' ?_ hj' hxi hkept σ hσ ?_
  · rintro k ⟨_,τ,rfl⟩
    rw [he']
    exact exact_smul τ hxj
  · have hfix := hC.smul_eq_of_mem hi (by rw [hσ];exact hi)
    exact ⟨hfix ▸ (show σ • j ∈ σ • C from Set.smul_mem_smul_set hj),mem_orbit j σ⟩
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1200000 in
lemma outside (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C) (hi : i ∈ C)
    (hlt : 1 < (C ∩ orbit (Q.inertia Gal(L/ℚ)) i).ncard)
    (hk : 0 < k) (ho : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p^k*(p-1))
    (hs : p^k ∣ (orbit (Q.inertia Gal(L/ℚ)) C).ncard) : 1-x i ∉ Q := by
  intro h
  have h2 : 2 < p := by omega
  have haf : ((n+2)*(n+2-1)).factorization p = a := by
    rw [show n+2-1=n+1 by omega]
    exact (arithmetic ha hm (Or.inl hN)).2
  have ht := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
  obtain ⟨r,hr',hv⟩ := SunNewton.root_order h2 haf rfl (hr i) ht (ht.pos.mpr h)
  obtain ⟨b,hb,hb'⟩ := SunNewton.level_orbit h2 haf hc x hx hu he hr hr' Q
  have heq := orbit_eq_iff.mpr ((hb' i).mpr hv)
  have hh : width p k = width p r := by
    rw [← hb,← heq,ho]
    simp [width,hk.ne']
  have hkr : k = r := (show StrictMono (width p) from fun _ _ h => SunNewton.width_strict h2 h).injective hh
  subst r
  apply hlt.not_ge
  apply center_cut h2 haf hc x hx hu he hr hk hr' i ho _ hC hi hs
  intro j
  rw [heq,hb']
  simp [width,hk.ne']

lemma regular (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m ∨ n+2 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C) (hs : p ∣ (orbit (Q.inertia Gal(L/ℚ)) C).ncard) (hi : i ∈ C) :
    let I := Q.inertia Gal(L/ℚ)
    x i ∉ Q ∧ (∃ j < a, (orbit I i).ncard = size p j) ∧
    ∃ w, 0 < w ∧ Exact Q (x i^m-1) w ∧ (orbit I i).ncard*w = Q.ramificationIdx ℤ := by
  intro I
  have hd := hs.trans (SunPartitions.orbit_dvd hC hi)
  have hz : x i ∉ Q := fun h => hp.out.not_dvd_one (by rwa [zero_size x hx he hr i h] at hd)
  have h2 : (orbit I i).ncard ≠ p-2 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-2) (by omega : p-2 < p) (h ▸ hd)
  have hh := (profile hp3 ha hm hN hc x hx hu he hr i hz h2).2
  exact ⟨hz,hh.1,hh.2.1⟩
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1800000 in
lemma limited (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    {C : Set A} (hC : IsBlock (Q.inertia Gal(L/ℚ)) C)
    (hs : p ∣ (orbit (Q.inertia Gal(L/ℚ)) C).ncard) (hc' : p ∣ C.ncard+1) :
    let I := Q.inertia Gal(L/ℚ)
    C.ncard ≤ p ∧ ∀ j ∈ C, (orbit I j).ncard = p*(p-1) → 1-x j ∉ Q := by
  intro I
  have ho (i : A) (hi : i ∈ C) : ∃ j, (orbit I i).ncard = size p j := by
    obtain ⟨j,_,hh⟩ := (regular hp3 ha hm (Or.inl hN) hc x hx hu he hr hC hs hi).2.1
    exact ⟨j,hh⟩
  have ht (i : A) (hi : i ∈ C) (j : A) (hj : j ∈ C) :=
    SunFull.twins hp3 ha hm (Or.inl hN) hc x hx hu he hr hC hs hi hj
  obtain ⟨b,hb,hb',hb'',k,hk,hbk,hsk⟩ := pick hp.out hp3 hC hs ho ht hc'
  have hb0 := outside hp3 ha hm hN hc x hx hu he hr hC hb hb'' hk hbk hsk
  obtain ⟨hb1,_,v,hv,hbv,hidx'⟩ := regular hp3 ha hm (Or.inl hN) hc x hx hu he hr hC hs hb
  have hall (i : A) (hi : i ∈ C) : ¬p ∣ (C ∩ orbit I i).ncard := by
    intro hdiv
    obtain ⟨hi0,⟨j,hja,hij⟩,w,hw,hxw,hidx⟩ := regular hp3 ha hm (Or.inl hN) hc x hx hu he hr hC hs hi
    have hkj := next_index hp.out hp3 hk hC hsk hi hdiv hij
    simp only [size,if_neg (by omega : j ≠ 0)] at hij
    have hvw : v = p^(j-k)*w := by
      apply Nat.eq_of_mul_eq_mul_left (by have := pow_pos hp.out.pos k;exact Nat.mul_pos this (by omega) : 0 < p^k*(p-1))
      rw [hbk] at hidx'
      rw [hidx',← mul_assoc,mul_right_comm (p^k) (p-1),← pow_add,Nat.add_sub_of_le hkj.le,← hij,hidx]
    subst v
    have hpow := (hxw.pow (over_ne p Q) (p^(j-k)))
    have hfix := same_power hC hi hb hb' hidx' hv x he hpow hbv (by
      intro σ hσ
      rw [smul_pow',smul_sub,smul_pow',smul_one,← he,show σ.val • i = i from hσ])
    exact unequal (i := i) hp3 (by omega : 0 < j-k) (by omega) hja hm
      (by rw [← hc]; exact Fintype.card_pos_iff.mpr ⟨b⟩) hN (hr i) (hr b) hi0 hb1 hb0 hij
      (by rw [← hij];exact hidx) hw
      (fun σ hσ => by rw [← he,show σ.val • i = i from hσ])
      (fun σ hσ => by rw [← he,show σ.val • b = b from hfix σ hσ]) hxw hbv
  constructor
  · have heq : good p I C = C := Set.ext fun i => ⟨fun h => h.1,fun h => ⟨h,hall i h⟩⟩
    have hh := good_size hp.out hp3 hC hs ho ht
    rw [heq] at hh
    rcases hh with h|h|h
    · omega
    · have := Nat.le_of_dvd (by omega : 0 < p-1) h
      omega
    omega
  intro i hi hi'
  have heq : (orbit I i).ncard = (orbit I b).ncard := by
    have hi1 := (high hp.out hp3 (hall i hi) (j := 1)
      ((mass hC hi).symm.trans (by rw [pow_one];exact hi'))).1
    have hb1 := (high hp.out hp3 hb' ((mass hC hb).symm.trans hbk)).1
    rw [hi',hbk,← hb1,hi1,pow_one]
  have hmem := ht b hb i hi (hall i hi) heq
  exact fun h => hb0 (by simpa using Q.add_mem h (orbit_close x he hmem))
end SunFull
namespace SunFull
open SunLayer SunTower SunPartitions Finset MulAction
open scoped Classical Pointwise
variable {G A : Type} [Group G] [Fintype A] [MulAction G A] {p a l t j k : ℕ} {b i : A} {C : Set A}

set_option maxHeartbeats 1200000 in
lemma collapse [ht : IsPretransitive G A] {z : A} (I : Subgroup G) (hp : p.Prime) (hp3 : 3 < p)
    (ha : (orbit I b).ncard = p-2) (hn : p ∣ Nat.card A+1)
    (hz : (orbit I z).ncard = 1)
    (hor : ∀ i ∉ orbit I b, i ≠ z → ∃ j, (orbit I i).ncard = size p j)
    (hmix : ∀ C : Set A, IsBlock I C → b ∈ C → ¬ C ⊆ orbit I b → (orbit I C).ncard = 1)
    (hlarge : p < (orbit I i).ncard)
    (hl : ∀ C : Set A, IsBlock I C → p ∣ (orbit I C).ncard → p ∣ C.ncard+1 →
      C.ncard ≤ p ∧ i ∉ C)
    {B : Set A} (hB : IsBlock G B) (hb : 1 < B.ncard) : B = Set.univ := by
  have hmain (j : A) (hj : j ∉ orbit I b) (hj' : j ≠ z) : p ∣ (orbit I j).ncard := by
    obtain ⟨r,hr⟩ := hor j hj hj'
    rw [hr]
    exact (prime_size hp hp3 r).1
  have hd := SunDeep.with_simple I hp hp3 ha hz hmain hmix hB hb
  have hle : B.ncard ≤ Nat.card A := by simpa using Set.ncard_le_ncard (Set.subset_univ B)
  have hcon : p ∣ B.ncard+1 := by
    rw [show B.ncard+1 = Nat.card A+1-(Nat.card A-B.ncard) by omega]
    exact Nat.dvd_sub hn hd
  have hm {T : Set A} (hT : IsBlock G T) (hc : T.ncard = B.ncard) {j : A} (hj : j ∈ T)
      (hj' : j ∉ orbit I b) (hs : (orbit I T).ncard ≠ 1) : p ∣ (orbit I T).ncard := by
    refine SunFull.moving hp hp3 ha ?_ hT.subgroup ?_ hj hj' hs
    · intro r hr
      by_cases h : r = z
      · exact Or.inl (h.symm ▸ hz)
      exact Or.inr (hor r hr h)
    rw [hc]
    exact fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hcon)
  obtain ⟨U,hU,hi,hc⟩ := translate_to hB hb i
  have hs : (orbit I U).ncard = 1 := by
    by_contra h
    have hne : i ∉ orbit I b := fun h => by rw [orbit_eq_iff.mpr h,ha] at hlarge;omega
    exact (hl U hU.subgroup (hm hU hc hi hne h) (hc ▸ hcon)).2 hi
  have hsub : orbit I i ⊆ U := by
    rintro _ ⟨σ,rfl⟩
    exact (stable hs σ i).mpr hi
  have hbig : p < B.ncard := hlarge.trans_le ((Set.ncard_le_ncard hsub).trans hc.le)
  have all (T : Set A) (hT : IsBlock G T) (hct : T.ncard = B.ncard) : z ∈ T := by
    have hne : ¬T ⊆ orbit I b := fun h => by have := Set.ncard_le_ncard h; omega
    obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp hne
    have hs' : (orbit I T).ncard = 1 := by
      by_contra h
      have := (hl T hT.subgroup (hm hT hct hj hj' h) (hct ▸ hcon)).1
      omega
    by_contra h
    have hnt : b ∉ T := by
      intro hb'
      have hh := SunDeep.main_orbit (by omega : 2 < p) ha hb' hs'
        (fun k hk hk' => hmain k hk' (fun he => h (he ▸ hk)))
      rw [hct] at hh
      exact hp.not_dvd_one ((Nat.dvd_add_right hcon).mp hh)
    have hh : p ∣ T.ncard := by
      apply SunDeep.count T (stable hs')
      intro k hk
      refine hmain k ?_ (fun he => h (he ▸ hk))
      rintro ⟨σ,rfl⟩
      exact hnt ((stable hs' σ b).mp hk)
    rw [hct] at hh
    exact hp.not_dvd_one ((Nat.dvd_add_right hh).mp hcon)
  have hzB := all B hB rfl
  apply Set.eq_univ_of_forall
  intro j
  obtain ⟨g,hg⟩ := ht.exists_smul_eq z j
  have hj : j ∈ g • B := ⟨z,hzB,hg⟩
  exact (hB.smul_eq_of_nonempty ⟨z,all _ (hB.translate g) (Set.ncard_smul_set _ _),hzB⟩) ▸ hj
end SunFull
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p a m n e s w d j k : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y z : 𝓞 L}

set_option maxHeartbeats 1500000 in
lemma left_blocks [IsPretransitive Gal(L/ℚ) A] (ha' : 1 < a)
    (hp3 : 3 < p) (ha : 0 < a) (hm : ¬p ∣ m) (hN : n+1 = p^a*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hz : (∏ i, -x i) = ((n+1 : ℕ) : 𝓞 L))
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {B : Set A} (hB : IsBlock Gal(L/ℚ) B) (ht : 1 < B.ncard) : B = Set.univ := by
  let I := Q.inertia Gal(L/ℚ)
  have hp2 : 2 < p := by omega
  have hd : p ∣ n+1 := by rw [hN];exact dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have haf : ((n+2)*(n+2-1)).factorization p = a := by
    rw [show n+2-1=n+1 by omega]
    exact (arithmetic ha hm (Or.inl hN)).2
  have hNQ : ((n+1 : ℕ) : 𝓞 L) ∈ Q := (under_nat (p := p) Q).mpr hd
  obtain ⟨z,_,hz'⟩ := Ideal.IsPrime.prod_mem_iff.mp (hz.symm ▸ hNQ : (∏ i, -x i) ∈ Q)
  rw [neg_mem_iff] at hz'
  obtain ⟨b,hb,_,hdiv,hmix⟩ := inertia_structure hp.out hp3 (Or.inl hd) Q hc x hx hu he hr
  obtain ⟨i,hi,hi'⟩ := SunNewton.level_orbit hp2 haf hc x hx hu he hr ha' Q
  simp only [width,one_ne_zero,if_false,pow_one] at hi hi'
  have hil : p < (orbit I i).ncard := by
    rw [hi]
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < p-1) hp.out.pos
  refine collapse I hp.out hp3 hb (by rw [Nat.card_eq_fintype_card,hc];exact hd)
    (zero_size x hx he hr z hz') ?_ hmix hil ?_ hB ht
  · intro j hj hj'
    have h0 : x j ∉ Q := fun h => hj' (zero_unique x hx hr j z h hz')
    have hne : (orbit I j).ncard ≠ p-2 := fun h =>
      Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-2) (by omega : p-2 < p) (h ▸ hdiv j hj h0)
    obtain ⟨r,_,hr'⟩ := (profile hp3 ha hm (Or.inl hN) hc x hx hu he hr j h0 hne).2.1
    exact ⟨r,hr'⟩
  intro C hC hs hc'
  have ht' := limited hp3 ha hm hN hc x hx hu he hr hC hs hc'
  refine ⟨ht'.1,fun hiC => ht'.2 i hiC hi ?_⟩
  have hv := (hi' i).mp (mem_orbit_self _)
  have he' := (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  exact (exact_ord Q (sub_ne_zero.mpr (hu i).symm)).pos.mp
    (Nat.pos_of_mul_pos_left (hv.symm ▸ he'))
end SunFull
namespace SunFull
open SunPartitions SunNewton Finset SunFamilies
open NumberField Polynomial MulAction OeisA217785 SunResidue
open scoped Classical Pointwise

set_option maxHeartbeats 1500000 in
theorem first_primitive {n p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hdv : p ∣ n+1)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : Primitive n := by
  have hn0 : n+1 ≠ 0 := by omega
  have ha : 0 < (n+1).factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hdv
  let m := (n+1) / p^((n+1).factorization p)
  have hm : ¬p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hN : n+1 = p^((n+1).factorization p)*m := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  by_cases ha' : (n+1).factorization p = 1
  · rw [ha',pow_one] at hN
    have hl := Nat.le_of_dvd (Nat.succ_pos n) hdv
    exact SunSimple.primitive hp hp3 hm (Or.inl hN) (by omega) hi
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  change Irreducible f at hi
  by_contra h
  let G := (toPermHom f.Gal A).range
  have ht : IsPretransitive G A := SunBlocks.gal_transitive f hi
  have hn : ∃ B : Set A, IsBlock G B ∧ ¬ IsTrivialBlock B := by
    by_contra! he
    exact h { toIsPretransitive := ht, isTrivialBlock_of_isBlock := fun {B} => he B }
  obtain ⟨B,hB,hnt⟩ := hn
  let L := f.SplittingField
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hi.separable
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  have hfull : IsPretransitive Gal(L/ℚ) A := by
    constructor
    intro a b
    obtain ⟨g,hg⟩ := ht.exists_smul_eq a b
    obtain ⟨σ,hσ⟩ := g.prop
    exact ⟨σ,show (toPermHom f.Gal A σ) a = b by rw [hσ]; exact hg⟩
  have hblock : IsBlock Gal(L/ℚ) B := by
    rw [isBlock_iff_smul_eq_or_disjoint]
    intro σ
    exact hB.smul_eq_or_disjoint ⟨_,σ,rfl⟩
  have hb : 1 < B.ncard := by
    by_contra! h'
    exact hnt (Or.inl (Set.ncard_le_one_iff_subsingleton.mp h'))
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,hz,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  exact hnt (Or.inr (left_blocks (by omega) hp3 ha hm hN hc x hx hu he hr hz Q hblock hb))
end SunFull
namespace SunFull
open SunFamilies Polynomial OeisA217785
open scoped Classical
variable {n : ℕ}

lemma even_prime (hn : 4 ≤ n) (ho : Even n) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ (p ∣ n+1 ∨ p ∣ n+2) := by
  by_contra! h
  obtain ⟨b,hb⟩ := ho
  let a := (n+1).primeFactorsList.length
  have he : n+1 = 3^a := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hq hd
    have := hq.two_le
    have hl : q ≤ 3 := by by_contra! h'; exact (h q hq h').1 hd
    have h2 : q ≠ 2 := by rintro rfl;omega
    omega
  have ha : 1 < a := by
    by_contra! h'
    interval_cases a <;> norm_num at he <;> omega
  obtain ⟨q,hq,h3,hd⟩ := SunIndex.three_neighbor ha
  rw [← he] at hd
  exact (h q hq h3).2 hd

theorem all_primitive (hm : ¬(n+2).Prime)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) : Primitive n := by
  by_cases hn : n ≤ 10000
  · exact SunCensus.primitive hn hm hi
  rcases n.even_or_odd with ho|ho
  · obtain ⟨p,hp,h3,hd|hd⟩ := even_prime (by omega) ho
    · exact first_primitive hp h3 hd hi
    have hl := Nat.le_of_dvd (by omega : 0 < n+2) hd
    exact primitive hp h3 hd (lt_of_le_of_ne hl (fun he => hm (he ▸ hp))) hi
  exact odd_primitive ho hm hi

theorem composite (hn : 1 ≤ n) (hc : ¬(n+1).Prime)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) (hx : Nonexceptional n) :
    {q | Witness n q}.Infinite := by
  rcases n.even_or_odd with ho|ho
  case inr => exact odd_many ho hi
  by_cases hm : (n+2).Prime
  · exact many hn (SunLift.prime_shift_cycle hn hm)
  have hn' : 4 ≤ n := by
    by_contra! hh
    interval_cases n <;> norm_num at *
  obtain ⟨p,hp,h3,hd⟩ := even_prime hn' ho
  have hle : 2*p ≤ n+2 := by
    have h (t : ℕ) (ht : 1 ≤ t) (h : p ∣ t) (hp' : ¬t.Prime) : 2*p ≤ t := by
      obtain ⟨m,rfl⟩ := h
      have hl : 2 ≤ m := by
        by_contra! hl
        interval_cases m <;> simp_all
      simpa [mul_comm] using Nat.mul_le_mul_right p hl
    rcases hd with h'|h'
    · exact (h _ (by omega) h' hc).trans (by omega)
    exact h _ (by omega) h' hm
  apply many hn
  apply SunEarlier.finish hn hx hi (all_primitive hm hi)
  intro _
  obtain ⟨g,hg,hcy,hs⟩ := SunNewton.neighbor_cycle hp h3 hd
  refine ⟨g,hg,hcy,Or.inr ?_⟩
  rw [hs]
  omega
end SunFull
namespace SunShort
open MulAction
open scoped Classical
variable {I A : Type} [Group I] [MulAction I A] [Fintype A]
end SunShort
namespace SunShort
open NumberField Polynomial MulAction OeisA217785
open scoped Classical
end SunShort
namespace SunShort
end SunShort
namespace SunJones
open Equiv
variable {K : Type} [Field K] {A : Type}
end SunJones
namespace SunJones
open MulAction Equiv
open scoped Classical
end SunJones
namespace SunJones
open SunFamilies MulAction Equiv Polynomial OeisA217785
open scoped Classical
variable {n : ℕ}

lemma prime_irr (hn : 2 ≤ n) (hN : (n+1).Prime) :
    Irreducible ((polyS n).map (Int.castRingHom ℚ)) :=
  SunPower.power_irreducible (by decide : 0 < 1) (by decide : 0 < 1) hN
    (by norm_num;omega) (by simp)
end SunJones
end

/- SunPairs -/
section
namespace SunPair
open Equiv Equiv.Perm Finset
open scoped Classical

lemma two_order (a : ℕ) : orderOf (2 : ZMod (3^(a+1))) = 2 * 3^a := by
  let u : ZMod (3^(a+1)) := 2
  have h4 : orderOf (u^2) = 3^a := by
    have h := ZMod.orderOf_one_add_mul_prime Nat.prime_three (by decide) 1 (by norm_num) a
    norm_num [u] at h ⊢
    exact h
  have hd : 3^a ∣ orderOf u := h4 ▸ orderOf_pow_dvd 2
  have he : u^(2*3^a) = 1 := by rw [pow_mul,← h4,pow_orderOf_eq_one]
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one he)
  apply (show Nat.Coprime 2 (3^a) from (by decide : Nat.Coprime 2 3).pow_right a).mul_dvd_of_dvd_of_dvd _ hd
  have hu : (2 : ℕ)^orderOf u ≡ 1 [MOD 3^(a+1)] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    exact pow_orderOf_eq_one u
  have h3 := hu.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero a))
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at h3
  have hh := orderOf_dvd_of_pow_eq_one h3
  rwa [show orderOf (2 : ZMod 3) = 2 by
    apply orderOf_eq_prime <;> decide] at hh

lemma rotation {A : Type} [Fintype A] [Zero A] (f : Perm A) (a : ℕ)
    (h : f^(3^(a+1)) = 1) (h0 : f 0 = 0) (h' : ∀ x, (f^(3^a)) x = x → x = 0) :
    3^(a+1) ∣ Fintype.card A - 1 := by
  have hs : f.support = univ.erase 0 := by
    ext x
    simp only [mem_support,mem_erase,mem_univ,and_true]
    constructor
    · rintro hx rfl;exact hx h0
    intro hx hy
    exact hx (h' x (pow_apply_eq_self_of_apply_eq_self hy _))
  rw [← card_univ,← card_erase_of_mem (mem_univ (0 : A)),← hs,← sum_cycleType]
  apply Multiset.dvd_sum
  intro n hn
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    ((dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one h))
  by_cases hh : a+1 ≤ i
  · exact pow_dvd_pow _ hh
  rw [cycleType,Multiset.mem_map] at hn
  obtain ⟨c,hc,hcard⟩ := hn
  have hc' := (mem_cycleFactorsFinset_iff.mp hc).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < c.support.card from
    (two_le_card_support_of_ne_one hc'.ne_one).trans' (by decide : 0 < 2))
  have hcx := cycle_is_cycleOf hx hc
  have hf : c^(3^a) = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    change c.support.card = 3^i at hcard
    rw [hc'.orderOf,hcard]
    exact pow_dvd_pow _ (by omega)
  have he : x = 0 := h' x (by rw [← cycleOf_pow_apply_self,← hcx,hf];rfl)
  subst x
  rw [hcx] at hc
  exact ((mem_support.mp (cycleOf_mem_cycleFactorsFinset_iff.mp hc)) h0).elim
end SunPair
namespace SunPair
open Equiv Equiv.Perm Finset
open scoped Classical

abbrev B := ZMod 2

abbrev Word := ℕ → B

def shift (u : Word) (k : ℕ) : Word := fun i => u (i+k)

def Rel (u : Word) (t : ℕ) : Prop := ∀ i, u i + u (i+t) = u (i+2*t)
variable {t a : ℕ} {u : Word}

lemma periodic (h : Rel u t) (i : ℕ) : u (i+3*t) = u i := by
  rw [show i+3*t = i+t+2*t by omega,← h,show i+t+t=i+2*t by omega,← h]
  exact (by decide : ∀ a b : B, b+(a+b)=a) _ _

lemma code {S : Submodule B Word} (ht : t = 3^a)
    (hr : ∀ u ∈ S, Rel u t) (hs : ∀ u ∈ S, shift u 1 ∈ S)
    (hu : u ∈ S) (hne : u ≠ 0) (w : Fin (2*t) → B) :
    ∃ v ∈ S, ∀ i : Fin (2*t), v i = w i := by
  have ht0 : 0 < t := ht ▸ by positivity
  let R : S → (Fin (2*t) → B) := fun v i => v.val i
  have hR : Function.Injective R := by
    intro x y he
    apply Subtype.ext
    funext i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < 2*t
      · exact congrFun he ⟨i,hi⟩
      let k := i-2*t
      have hx := hr _ x.prop k
      have hy := hr _ y.prop k
      rw [show k+2*t = i by omega] at hx hy
      rw [← hx,← hy,ih k (by omega),ih (k+t) (by omega)]
  let : Finite S := Finite.of_injective R hR
  let : Fintype S := Fintype.ofFinite _
  let f : S → S := fun v => ⟨shift v.val 1,hs _ v.prop⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i
    rw [← periodic (hr _ x.prop) i, ← periodic (hr _ y.prop) i,
      show i+3*t = (i+3*t-1)+1 by omega]
    exact congrFun (congrArg Subtype.val he) _
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hp (k : ℕ) (x : S) (i : ℕ) : ((σ^k) x).val i = x.val (i+k) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change ((σ^k) x).val (i+1) = _
      rw [ih,show i+1+k = i+k.succ by omega]
  have h0 : σ^(3^(a+1)) = 1 := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    funext i
    rw [hp,pow_succ',← ht,periodic (hr _ x.prop)]
    rfl
  have h1 (x : S) (h : (σ^(3^a)) x = x) : x = 0 := by
    have eq (i : ℕ) : x.val (i+t) = x.val i := by rw [ht,← hp,h]
    apply Subtype.ext
    funext i
    have hx := hr _ x.prop i
    rw [show i+2*t=i+t+t by omega,eq (i+t),eq] at hx
    exact add_right_cancel (hx.trans (zero_add _).symm)
  let d := Module.finrank B S
  have hd : Fintype.card S = 2^d := by
    rw [Module.card_eq_pow_finrank (K := B),ZMod.card]
  have hp2 : 0 < d := by
    by_contra! hh
    have hc := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial S from
      ⟨⟨⟨u,hu⟩,0,fun h => hne (congrArg Subtype.val h)⟩⟩)
    rw [hd,show d = 0 by omega,pow_zero] at hc
    omega
  have hm := rotation σ a h0 rfl h1
  rw [hd,← Nat.modEq_iff_dvd' (Nat.one_le_pow d 2 (by decide)),← ZMod.natCast_eq_natCast_iff,
    Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at hm
  have he := orderOf_dvd_of_pow_eq_one hm.symm
  rw [two_order,← ht] at he
  have he' := Nat.le_of_dvd hp2 he
  have hi := Fintype.card_le_of_injective R hR
  have hc : Fintype.card (Fin (2*t) → B) = 2^(2*t) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have hsur := (Fintype.bijective_iff_injective_and_card R).mpr
    ⟨hR,hi.antisymm (by rw [hc,hd];exact Nat.pow_le_pow_right (by decide) he')⟩
  obtain ⟨v,hv⟩ := hsur.2 w
  exact ⟨v,v.prop,fun i => congrFun hv i⟩
end SunPair
namespace SunPair
open Finset
open scoped Classical
variable {t a : ℕ}

lemma add_self (b : B) : b+b=0 := (by decide : ∀ a : B, a+a=0) b

theorem sparse (ht : t = 3^a) {C : Submodule B Word}
    (hs : ∀ u ∈ C, shift u 1 ∈ C) {v : Word} (hv : v ∈ C)
    (hn : v ≠ 0) (he : ∀ i, v i + v (i+2*t) = v (i+4*t)) :
    ∃ u ∈ C, u 0 = 1 ∧ ∀ k < 6*t, u k ≠ 0 → k ∈ ({0,2*t,3*t,5*t} : Finset ℕ) := by
  have ht0 : 0 < t := ht ▸ by positivity
  let D : Submodule B Word := {
    carrier := {u | u ∈ C ∧ Rel u t}
    zero_mem' := ⟨C.zero_mem,by intro i;simp⟩
    add_mem' := by
      rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      exact ⟨C.add_mem hx hy, fun i => by
        simp only [Pi.add_apply,← hx' i,← hy' i];abel⟩
    smul_mem' := by
      rintro c x ⟨hx,hx'⟩
      exact ⟨C.smul_mem c hx, fun i => by
        simp only [Pi.smul_apply,← hx' i,smul_add]⟩ }
  have hD (u : Word) (hu : u ∈ D) : Rel u t := hu.2
  have hS (u : Word) (hu : u ∈ D) : shift u 1 ∈ D := by
    refine ⟨hs _ hu.1,fun i => ?_⟩
    simp only [shift,show i+t+1=i+1+t by omega,show i+2*t+1=i+1+2*t by omega]
    exact hD u hu (i+1)
  have hne : ∃ u ∈ D, u ≠ 0 := by
    have hC (k : ℕ) : shift v k ∈ C := by
      induction k with
      | zero => exact hv
      | succ k ih =>
        convert hs _ ih using 1
        funext i
        unfold shift
        rw [show i+k.succ = i+1+k by omega]
    by_cases h : Rel v t
    · exact ⟨v,⟨hv,h⟩,hn⟩
    let u := v + shift v (3*t)
    have he' (i : ℕ) : v (i+6*t) = v i := by
      have h' := he (i+2*t)
      rw [show i+2*t+2*t=i+4*t by omega,show i+2*t+4*t=i+6*t by omega,← he i] at h'
      rw [← h']
      exact (by decide : ∀ a b : B,b+(a+b)=a) _ _
    have hu (i : ℕ) : u (i+3*t) = u i := by
      simp only [u,shift,Pi.add_apply,show i+3*t+3*t=i+6*t by omega,he']
      exact add_comm _ _
    have hu' (i : ℕ) : u i + u (i+2*t) = u (i+4*t) := by
      simp only [u,shift,Pi.add_apply,show i+2*t+3*t=i+3*t+2*t by omega,
        show i+4*t+3*t=i+3*t+4*t by omega,← he i,← he (i+3*t)]
      abel
    have hrel : Rel u t := by
      intro i
      have h' := hu' i
      rw [show i+4*t=i+t+3*t by omega,hu] at h'
      rw [← h',← add_assoc,add_self,zero_add]
    refine ⟨u,⟨C.add_mem hv (hC _),hrel⟩,fun hz => ?_⟩
    apply h
    intro i
    have h' := congrFun hz (i+t)
    change v (i+t)+v (i+t+3*t) = 0 at h'
    rw [show i+t+3*t=i+4*t by omega,← he i] at h'
    exact (by decide : ∀ a b c : B,b+(a+c)=0 → a+b=c) _ _ _ h'
  obtain ⟨x,hx,hx'⟩ := hne
  obtain ⟨u,hu,hw⟩ := code ht hD hS hx hx' (fun i => if i.val = 0 then 1 else 0)
  have low (k : ℕ) (hk : k < 2*t) : u k = if k = 0 then 1 else 0 := hw ⟨k,hk⟩
  have mid (k : ℕ) (hk : k < 3*t) (hn : u k ≠ 0) : k = 0 ∨ k = 2*t := by
    by_cases h : k < 2*t
    · exact Or.inl (by by_contra hh;exact hn ((low k h).trans (if_neg hh)))
    right
    by_contra hh
    apply hn
    have hl := hD _ hu (k-2*t)
    rw [low _ (by omega), low (k-2*t+t) (by omega), if_neg (by omega), if_neg (by omega),
      show k-2*t+2*t=k by omega,add_zero] at hl
    exact hl.symm
  refine ⟨u,hu.1,(low 0 (by omega)).trans (if_pos rfl),fun k hk hn => ?_⟩
  simp only [mem_insert,mem_singleton]
  by_cases hl : k < 3*t
  · have := mid k hl hn;omega
  have heq : u k = u (k-3*t) := by
    have hy := periodic (hD _ hu) (k-3*t)
    rwa [Nat.sub_add_cancel (by omega : 3*t ≤ k)] at hy
  have := mid (k-3*t) (by omega) (fun h => hn (heq.trans h))
  omega
end SunPair
namespace SunPair
open Equiv Equiv.Perm Finset
open scoped Classical
variable {A F : Type} [Fintype A] [DecidableEq A]
    {r : A → F} {f g h : Perm A} {i j : A}

def Pairs (r : A → F) := ∀ i, (univ.filter fun j => r j = r i).card = 2

def Holds (r : A → F) (g : Perm A) := ∀ i, r (g i) = r i

def bit (g : Perm A) (i : A) : B := if g i = i then 0 else 1

omit [Fintype A] in
lemma zero_bit : bit g i = 0 ↔ g i = i := by simp [bit]

lemma Pairs.third (hp : Pairs r) {x y z : A} (hy : r y = r x) (hz : r z = r x)
    (h1 : y ≠ x) (h2 : z ≠ x) : y = z := by
  by_contra h
  have he : ({x,y,z} : Finset A) ⊆ univ.filter fun i => r i = r x := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp_all
  have hl := card_le_card he
  rw [hp x] at hl
  simp [h1.symm,h2.symm,h] at hl

lemma same (hp : Pairs r) (hg : Holds r g) (hr : r j = r i) : bit g j = bit g i := by
  by_cases h : j = i
  · rw [h]
  have move {x y : A} (hxy : x ≠ y) (h' : r x = r y) (hy : g y = y) : g x = x := by
    by_contra hx
    have hh : g x = y := hp.third (hg x) h'.symm hx hxy.symm
    exact hxy (g.injective (hh.trans hy.symm))
  simp [bit,show g j = j ↔ g i = i from ⟨move (Ne.symm h) hr.symm,move h hr⟩]

lemma bit_mul (hp : Pairs r) (hg : Holds r g) (hh : Holds r h) (i : A) :
    bit (g*h) i = bit g i + bit h i := by
  by_cases hi : h i = i
  · simp [bit,hi]
  have hj : bit g (h i) = bit g i := same hp hg (hh i)
  by_cases hg' : g i = i
  · have hg'' := zero_bit.mp (hj.trans (zero_bit.mpr hg'))
    simp [bit,hg',hg'',hi]
  have hm : g (h i) = i := by
    by_contra ht
    have ha := hp.third ((hg _).trans (hh i)) (hh i) ht hi
    exact hg' (zero_bit.mp ((same hp hg (hh i)).symm.trans (zero_bit.mpr ha)))
  simp only [bit,mul_apply,hm,if_neg hi,if_neg hg']
  decide

def Rot (r : A → F) (f : Perm A) := ∀ i j, r (f i) = r (f j) ↔ r i = r j

omit [Fintype A] [DecidableEq A] in
lemma rot_pow (hf : Rot r f) (k : ℕ) : Rot r (f^k) := by
  induction k with
  | zero => simp [Rot]
  | succ k ih => intro i j;rw [pow_succ',mul_apply,mul_apply,hf,ih]

omit [Fintype A] [DecidableEq A] in
lemma rotate (hf : Rot r f) (hg : Holds r g) : Holds r (f⁻¹*g*f) := by
  intro i
  apply (hf _ _).mp
  simp [hg _]

omit [Fintype A] in
lemma bit_rotate (f g : Perm A) (i : A) : bit (f⁻¹*g*f) i = bit g (f i) := by
  simp only [bit,mul_apply,inv_eq_iff_eq]
end SunPair
namespace SunPair
open Equiv Equiv.Perm Finset
open scoped Classical
variable {A F : Type} [Fintype A] [DecidableEq A]
    {r : A → F} {G : Subgroup (Perm A)} {f g : Perm A} {b : A} {a t : ℕ}

set_option maxHeartbeats 850000 in
theorem four_pairs (ht : t = 3^a) (hp : Pairs r) (hf : f ∈ G) (hf' : Rot r f)
    (hc : r ((f^(6*t)) b) = r b)
    (hcover : ∀ i, r ((f^(2*t)) i) = r i ∨ ∃ k < 6*t, r i = r ((f^k) b))
    (hg : g ∈ G) (hg' : Holds r g) (hb : g b = b) (hn : g ((f^(2*t)) b) ≠ (f^(2*t)) b) :
    ∃ u ∈ G, u ≠ 1 ∧ u.support.card ≤ 8 := by
  let low (i : A) := r ((f^(2*t)) i) = r i
  let seq (q : Perm A) : Word := fun k => bit q ((f^k) b)
  let C : Submodule B Word := {
    carrier := {v | ∃ q ∈ G, Holds r q ∧ (∀ i, low i → q i = i) ∧ seq q = v}
    zero_mem' := by
      refine ⟨1,G.one_mem,fun i => rfl,fun i _ => rfl,?_⟩
      funext k; exact zero_bit.mpr rfl
    add_mem' := by
      rintro x y ⟨p,hp',hpr,hpl,rfl⟩ ⟨q,hq,hqr,hql,rfl⟩
      refine ⟨p*q,G.mul_mem hp' hq,fun i => (hpr _).trans (hqr i),?_,?_⟩
      · intro i hi; rw [mul_apply,hql i hi,hpl i hi]
      funext i; exact bit_mul hp hpr hqr _
    smul_mem' := by
      intro c x hx
      rcases (by decide : ∀ c : B, c = 0 ∨ c = 1) c with rfl|rfl
      · rw [zero_smul]
        refine ⟨1,G.one_mem,fun i => rfl,fun i _ => rfl,?_⟩
        funext k; exact zero_bit.mpr rfl
      rwa [one_smul] }
  have hS (u : Word) (hu : u ∈ C) : shift u 1 ∈ C := by
    obtain ⟨q,hq,hqr,hql,rfl⟩ := hu
    refine ⟨f⁻¹*q*f,G.mul_mem (G.mul_mem (G.inv_mem hf) hq) hf,rotate hf' hqr,?_,?_⟩
    · intro i hi
      have hli : low (f i) := by
        unfold low
        rw [← mul_apply,← pow_succ,pow_succ',mul_apply,hf']
        exact hi
      simp [hql _ hli]
    funext k
    simp only [shift,seq,bit_rotate,pow_succ',mul_apply]
  let v := seq (g*((f^(2*t))⁻¹*g*f^(2*t)))
  have hv : v ∈ C := by
    have hft := G.pow_mem hf (2*t)
    have hr := rotate (rot_pow hf' (2*t)) hg'
    refine ⟨_,G.mul_mem hg (G.mul_mem (G.mul_mem (G.inv_mem hft) hg) hft),
      fun i => (hg' _).trans (hr i),fun i hi => zero_bit.mp ?_,rfl⟩
    rw [bit_mul hp hg' hr,bit_rotate,same hp hg' (show r ((f^(2*t)) i) = r i from hi),add_self]
  have hv' (i : ℕ) : v i = seq g i + seq g (i+2*t) := by
    unfold v seq
    rw [bit_mul hp hg' (rotate (rot_pow hf' _) hg'),bit_rotate,← mul_apply,← pow_add,add_comm (2*t)]
  have hn' : v ≠ 0 := by
    intro h
    have h' := hv' 0
    rw [h,Pi.zero_apply,zero_add] at h'
    simp only [seq,pow_zero,one_apply,zero_bit.mpr hb,zero_add] at h'
    exact hn (zero_bit.mp h'.symm)
  have he (i : ℕ) : v i + v (i+2*t) = v (i+4*t) := by
    have hh : seq g (i+6*t) = seq g i := by
      unfold seq
      apply same hp hg'
      rw [pow_add,mul_apply]
      exact (rot_pow hf' i _ _).mpr hc
    rw [hv',hv',hv',show i+2*t+2*t=i+4*t by omega,show i+4*t+2*t=i+6*t by omega,hh]
    exact (by decide : ∀ x y z : B, x+y+(y+z)=z+x) _ _ _
  obtain ⟨w,hw,hw',htop⟩ := sparse ht hS hv hn' he
  obtain ⟨q,hq,hqr,hql,rfl⟩ := hw
  refine ⟨q,hq,?_,?_⟩
  · rintro rfl
    exact zero_ne_one ((zero_bit.mpr (by rfl : (1 : Perm A) ((f^0) b) = _)).symm.trans hw')
  let T : Finset ℕ := {0,2*t,3*t,5*t}
  let U (k : ℕ) := univ.filter fun i => r i = r ((f^k) b)
  have hsub : q.support ⊆ T.biUnion U := by
    intro i hi
    have hnq := mem_support.mp hi
    obtain ⟨k,hk,hki⟩ := (hcover i).resolve_left (fun h => hnq (hql i h))
    have hwk : seq q k ≠ 0 := fun h => hnq (zero_bit.mp ((same hp hqr hki).trans h))
    exact mem_biUnion.mpr ⟨k,htop k hk hwk,mem_filter.mpr ⟨mem_univ _,hki⟩⟩
  have hcT : T.card ≤ 4 := by
    have hp0 : 0 < t := ht ▸ by positivity
    simp [T,show 2*t ≠ 3*t by omega,show 2*t ≠ 5*t by omega,show 3*t ≠ 5*t by omega,hp0.ne']
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul T U 2 (fun k _ =>
    (hp ((f^k) b)).le)).trans (by omega))
end SunPair
namespace SunPair
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)}
    {f g h : Perm A} {a : A}

lemma separate (hf : f.IsCycle) (T : Finset A) (ht : T ⊆ f.support)
    (hc : T.card * T.card < f.support.card) :
    ∃ k : ℕ, ∀ i ∈ T, (f^k) i ∉ T := by
  by_contra! hx
  choose y hy h using hx
  let F (i : Fin f.support.card) : T × T := (⟨_,hy i⟩,⟨_,h i⟩)
  have hi : Function.Injective F := by
    intro i j hij
    have he : y i = y j := congrArg (fun u => u.1.val) hij
    have he' : (f^(i:ℕ)) (y i) = (f^(j:ℕ)) (y j) := congrArg (fun u => u.2.val) hij
    rw [← he] at he'
    have hp := hf.pow_eq_pow_iff.mpr ⟨y i,mem_support.mp (ht (hy _)),he'⟩
    have hm := (pow_eq_pow_iff_modEq.mp hp)
    rw [hf.orderOf] at hm
    exact Fin.ext (hm.eq_of_lt_of_lt i.isLt j.isLt)
  have hl := Fintype.card_le_of_injective F hi
  rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe] at hl
  exact hc.not_ge hl

theorem three_cycle (hg : g ∈ G) (hh : h ∈ G) (ha : g a ≠ a) (hb : h a ≠ a)
    (hi : ∀ i, g i ≠ i → h i ≠ i → i = a) :
    ∃ k ∈ G, IsThreeCycle k := by
  have ga : h (g a) = g a := by
    by_contra h'
    exact ha (hi _ (fun e => ha (g.injective e)) h')
  have ha' : g (h a) = h a := by
    by_contra h'
    exact hb (hi _ h' (fun e => hb (h.injective e)))
  have hab : g a ≠ h a := by intro he;rw [he] at ga;exact hb (h.injective ga)
  let k := (h*g)⁻¹*(g*h)
  refine ⟨k,G.mul_mem (G.inv_mem (G.mul_mem hh hg)) (G.mul_mem hg hh),?_⟩
  have hm (i : A) : i ∈ k.support ↔ g (h i) ≠ h (g i) := by
    rw [mem_support,show k = _ from rfl,mul_apply,Ne,inv_eq_iff_eq]
    rfl
  let b := g⁻¹ a
  let c := h⁻¹ a
  have hba : b ≠ a := fun he => ha ((congrArg g he.symm).trans (by simp [b]))
  have hca : c ≠ a := fun he => hb ((congrArg h he.symm).trans (by simp [c]))
  have hgb : g b = a := by simp [b]
  have hhc : h c = a := by simp [c]
  have hhb : h b = b := by
    by_contra h'
    exact hba (hi _ (hgb ▸ hba.symm) h')
  have hgc : g c = c := by
    by_contra h'
    exact hca (hi _ h' (hhc ▸ hca.symm))
  have hbc : b ≠ c := by intro he;rw [he,hgc] at hgb;contradiction
  have heq : k.support = {a,b,c} := by
    ext i
    rw [hm,mem_insert,mem_insert,mem_singleton]
    constructor
    · intro he
      by_cases gi : g i = i
      · rw [gi] at he
        have hne : h i ≠ i := fun e => he (by rw [e,gi])
        have ht := hi (h i) he (fun e => hne (h.injective e))
        exact Or.inr (Or.inr (h.injective (ht.trans hhc.symm)))
      by_cases hj : h i = i
      · rw [hj] at he
        have ht := hi (g i) (fun e => gi (g.injective e)) (Ne.symm he)
        exact Or.inr (Or.inl (g.injective (ht.trans hgb.symm)))
      exact Or.inl (hi i gi hj)
    rintro (rfl|rfl|rfl)
    · rw [ha',ga];exact hab.symm
    · rw [hhb,hgb];exact hb.symm
    · rw [hgc,hhc];exact ha
  rw [← card_support_eq_three_iff,heq]
  simp [hba.symm,hca.symm,hbc]

theorem small (hpr : IsPreprimitive G A) (hf : f ∈ G) (hcy : f.IsCycle)
    (hl : f.support.card + 1 = Fintype.card A) (hg : g ∈ G) (hne : g ≠ 1)
    (hs : (g.support.card - 1) * (g.support.card - 1) < f.support.card) :
    alternatingGroup A ≤ G := by
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (two_le_card_support_of_ne_one hne))
  obtain ⟨b,hb⟩ := card_eq_one.mp (show f.supportᶜ.card = 1 by rw [card_compl];omega)
  have hb' : f b = b := notMem_support.mp (mem_compl.mp (by rw [hb];simp))
  obtain ⟨s,he⟩ := exists_smul_eq G a b
  have hsa : s.val a = b := he
  let T := (g.support.erase a).image s.val
  have ht : T ⊆ f.support := by
    intro i hi
    by_contra h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hm := mem_compl.mpr h
    rw [hb,mem_singleton,← hsa] at hm
    exact (mem_erase.mp hj).1 (s.val.injective hm)
  have hc : T.card = g.support.card - 1 :=
    (card_image_of_injective _ s.val.injective).trans (card_erase_of_mem ha)
  obtain ⟨k,hk⟩ := separate hcy T ht (by rwa [hc])
  let q := s.val⁻¹ * f^k * s.val
  have hq : q ∈ G := G.mul_mem (G.mul_mem (G.inv_mem s.prop) (G.pow_mem hf k)) s.prop
  have hqa : q a = a := by
    simp only [q,mul_apply,hsa,pow_apply_eq_self_of_apply_eq_self hb']
    rw [← hsa];exact s.val.symm_apply_apply a
  have hu := G.mul_mem (G.mul_mem hq hg) (G.inv_mem hq)
  have hmov (i : A) : (q*g*q⁻¹) i ≠ i ↔ g (q⁻¹ i) ≠ q⁻¹ i := by
    rw [mul_apply,mul_apply,Ne,eq_inv_iff_eq.symm]
  have ha' := mem_support.mp ha
  obtain ⟨v,hv,h3⟩ := three_cycle hg hu ha' ((hmov a).mpr (by rwa [inv_eq_iff_eq.mpr hqa.symm]))
    (by
      intro i hi hi'
      by_contra hia
      have hxi : q⁻¹ i ≠ a := fun h => hia ((inv_eq_iff_eq.mp h).trans hqa)
      have hmem : s.val (q⁻¹ i) ∈ T :=
        mem_image_of_mem _ (mem_erase.mpr ⟨hxi,mem_support.mpr ((hmov i).mp hi')⟩)
      apply hk _ hmem
      have heq : (f^k) (s.val (q⁻¹ i)) = s.val i := by
        have hiq := q.apply_symm_apply i
        change s.val⁻¹ ((f^k) (s.val (q⁻¹ i))) = i at hiq
        exact inv_eq_iff_eq.mp hiq
      rw [heq]
      exact mem_image_of_mem _ (mem_erase.mpr ⟨hia,mem_support.mpr hi⟩))
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hpr h3 hv
end SunPair
namespace SunPair
open Equiv Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {t a : ℕ}

lemma period (a : ℕ) {z : F} (hz : z^(3^(a+1)) = 1) :
    z^(2^(2*3^a)) = z := by
  have he : (2:ℕ)^(2*3^a) ≡ 1 [MOD 3^(a+1)] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
      ← two_order a,pow_orderOf_eq_one]
  exact (pow_eq_pow_of_modEq he hz).trans (pow_one z)

lemma distinct {z : F} (hz : IsPrimitiveRoot z (3^(a+1)))
    {i j : ℕ} (hi : i < 2*3^a) (hj : j < 2*3^a) (h : z^(2^i) = z^(2^j)) : i = j := by
  have hz' := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,by positivity,hz.pow_eq_one⟩
  rw [hz'.pow_eq_pow_iff_modEq,← hz.eq_orderOf,← ZMod.natCast_eq_natCast_iff,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at h
  have h2 : IsOfFinOrder (2:ZMod (3^(a+1))) := orderOf_pos_iff.mp (by rw [two_order];positivity)
  rw [h2.pow_eq_pow_iff_modEq,two_order] at h
  exact h.eq_of_lt_of_lt hi hj

lemma cover {z y : F} (hz : IsPrimitiveRoot z (3^(a+1))) (hy : IsPrimitiveRoot y (3^(a+1))) :
    ∃ k < 2*3^a, y = z^(2^k) := by
  let T := range (2*3^a)
  let f (i : ℕ) := z^(2^i)
  have hs : T.image f ⊆ primitiveRoots (3^(a+1)) F := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (mem_primitiveRoots (by positivity)).mpr (hz.pow_of_coprime _
      (((by decide : Nat.Coprime 2 3).pow_right _).pow_left _))
  have he := eq_of_subset_of_card_le hs (by
    rw [hz.card_primitiveRoots,Nat.totient_prime_pow_succ Nat.prime_three,card_image_of_injOn]
    · simp [T,mul_comm]
    intro i hi j hj
    exact distinct hz (mem_range.mp hi) (mem_range.mp hj))
  have hmem := (mem_primitiveRoots (by positivity)).mpr hy
  rw [← he] at hmem
  obtain ⟨k,hk,he⟩ := mem_image.mp hmem
  exact ⟨k,mem_range.mp hk,he.symm⟩

lemma top {z : F} (h : z^(3^(a+1)) = 1) (hn : z^(3^a) ≠ 1) :
    IsPrimitiveRoot z (3^(a+1)) := by
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h)
  have hh : i = a+1 := by
    by_contra h'
    exact hn (orderOf_dvd_iff_pow_eq_one.mp (he ▸ pow_dvd_pow _ (by omega : i ≤ a)))
  rw [hh] at he
  exact he ▸ IsPrimitiveRoot.orderOf z
variable {A : Type} [Fintype A] [DecidableEq A] {r : A → F} {f : Perm A}

lemma primitive_point (ht : t = 3^a) (hp : Pairs r) (hn : 6*t < Fintype.card A) :
    ∃ i, r i ^ (3*t) ≠ 1 := by
  by_contra! h
  let S := univ.image r
  have hsub : S ⊆ nthRootsFinset (3*t) (1:F) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (mem_nthRootsFinset (ht ▸ by positivity) _).mpr (h i)
  have hc : S.card ≤ 3*t :=
    (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_nthRoots _ _))
  let U (z : F) := univ.filter fun i => r i = z
  have hh : (univ : Finset A) ⊆ S.biUnion U := by
    intro i hi
    exact mem_biUnion.mpr ⟨r i,mem_image_of_mem _ hi,mem_filter.mpr ⟨hi,rfl⟩⟩
  have hl := (card_le_card hh).trans (card_biUnion_le_card_mul _ _ 2 (by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (hp i).le))
  rw [card_univ] at hl
  omega
end SunPair
namespace SunPair
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A F : Type} [Fintype A] [DecidableEq A] [Field F] [CharP F 2]
    {r : A → F} {G : Subgroup (Perm A)} {f g : Perm A} {a t : ℕ}

theorem alternating (ht : t = 3^a) (hp : Pairs r) (hn : Fintype.card A + 2 = 18*t)
    (hl : 3 ≤ t) (hr : ∀ i, r i ^ (9*t) = 1)
    (hf : f ∈ G) (hf' : ∀ i, r (f i) = (r i)^2)
    (hd : ∀ i j, r i ≠ r j → ∃ q ∈ G, Holds r q ∧ q i = i ∧ q j ≠ j)
    (hpr : IsPreprimitive G A) (hg : g ∈ G) (hcy : g.IsCycle)
    (hcard : g.support.card + 1 = Fintype.card A) : alternatingGroup A ≤ G := by
  obtain ⟨b,hb⟩ := primitive_point ht hp (by omega)
  have h1 : 3*t = 3^(a+1) := by rw [pow_succ',ht]
  have h2 : 9*t = 3^(a+1+1) := by rw [pow_succ',← h1];ring
  have h3 : 6*t = 2*3^(a+1) := by rw [← h1];ring
  rw [h1] at hb
  simp only [h2] at hr
  have hz := top (hr b) hb
  have hrot : Rot r f := by
    intro i j
    rw [hf',hf']
    exact (frobenius_inj F 2).eq_iff
  have hit (k : ℕ) (i : A) : r ((f^k) i) = (r i)^(2^k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_apply,hf',ih,← pow_mul,pow_succ]
  have hc : r ((f^(6*t)) b) = r b := by rw [hit,h3];exact period _ (hr b)
  have hne : r b ≠ r ((f^(2*t)) b) := by
    rw [hit]
    intro h
    have he : (r b)^(2^0) = (r b)^(2^(2*t)) := by simpa using h
    have := distinct hz (by omega : 0 < 2*3^(a+1)) (by omega : 2*t < 2*3^(a+1)) he
    omega
  have hcov (i : A) : r ((f^(2*t)) i) = r i ∨ ∃ k < 6*t, r i = r ((f^k) b) := by
    by_cases hi : r i ^ (3^(a+1)) = 1
    · left
      rw [hit,ht]
      exact period a hi
    obtain ⟨k,hk,he⟩ := cover hz (top (hr i) hi)
    exact Or.inr ⟨k,h3 ▸ hk,he.trans (hit k b).symm⟩
  obtain ⟨q,hq,hq',hx,hy⟩ := hd _ _ hne
  obtain ⟨u,hu,hu',hu8⟩ := four_pairs ht hp hf hrot hc hcov hq hq' hx hy
  apply small hpr hg hcy hcard hu hu'
  have hle : u.support.card-1 ≤ 7 := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul hle hle) (by omega)
end SunPair
namespace SunPair
open SunResidue SunNewton SunTower SunSimple NumberField Polynomial Finset MulAction
open scoped Classical
variable {A F : Type} [Fintype A] [Field F]

lemma cluster [DecidableEq F] {p m d : ℕ} (hp : 2 ≤ p) (hm : (m : F) ≠ 0)
    (x : A → F) (h : (∏ i, (X - C (x i))) * (X - 1)^2 =
      X^d * ((X : F[X])^m - 1)^p) (b : F) (hb : b ≠ 0) (hr : b^m = 1) :
    (univ.filter fun i => x i = b).card = if b = 1 then p-2 else p := by
  have hm0 : m ≠ 0 := by intro he; simp [he] at hm
  have hne : (X : F[X])^m - 1 ≠ 0 := by
    intro hz
    have ht := congrArg (eval 0) hz
    simp [zero_pow hm0] at ht
  have hsep : ((X : F[X])^m - 1).Separable := by
    simpa using separable_X_pow_sub_C (1 : F) hm one_ne_zero
  have hrt : IsRoot ((X : F[X])^m - 1) b := by simp [IsRoot.def,hr]
  have h1 : rootMultiplicity b ((X : F[X])^m - 1) = 1 :=
    (rootMultiplicity_le_one_of_separable hsep b).antisymm (rootMultiplicity_pos hne |>.mpr hrt)
  have hzero : rootMultiplicity b X = 0 := rootMultiplicity_eq_zero (by simpa [IsRoot.def])
  have hn : (∏ i, (X - C (x i))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
  have hx : (X : F[X])-1 ≠ 0 := by simpa using X_sub_C_ne_zero (1 : F)
  have hc := congrArg (rootMultiplicity b) h
  rw [rootMultiplicity_mul (mul_ne_zero hn (pow_ne_zero _ hx)),fiber_card,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero d X_ne_zero) (pow_ne_zero _ hne)),
    power_count b X_ne_zero,hzero,mul_zero,
    power_count b hne, h1, zero_add, mul_one, power_count b hx] at hc
  have hv : rootMultiplicity b (X - 1) = if b = 1 then 1 else 0 := by
    rw [← C_1, rootMultiplicity_X_sub_C]
  rw [hv] at hc
  by_cases he : b = 1
  · rw [if_pos he] at hc ⊢; omega
  · rw [if_neg he] at hc ⊢; omega
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {m n : ℕ}

set_option maxHeartbeats 1100000 in
theorem paired [Fact (Nat.Prime 2)] (hm : ¬ 2 ∣ m) (hN : n+2 = 2*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hu : ∀ i, x i ≠ 1) (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {((2:ℕ):ℤ)})] :
    let r (i : A) := Ideal.Quotient.mk Q (x i)
    let G := (toPermHom Gal(L/ℚ) A).range
    Pairs r ∧ (∀ i, r i ^ m = 1) ∧
      ∀ i j, r i ≠ r j → ∃ q ∈ G, Holds r q ∧ q i = i ∧ q j ≠ j := by
  intro r G
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let I := Q.inertia Gal(L/ℚ)
  have hpf : ((2:ℕ) : K) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := 2) Q).mpr (dvd_refl _))
  have hmf : (m : K) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp (mt (under_nat (p := 2) Q).mp hm)
  let : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr hpf
  obtain ⟨d,hfac⟩ := mod_factor f hpf (Or.inr hN) hc x hx hu hr
  have hr' (i : A) : r i^m = 1 := by
    have heq : r i^(n+2) = 1 := by
      have h := congrArg f (hr i)
      have h0 : (((n+1 : ℕ) : K)+1) = 0 := by
        rw [← Nat.cast_succ,show (n+1).succ = n+2 from rfl,hN,Nat.cast_mul,hpf,zero_mul]
      rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,h0,zero_mul] at h
      change f (x i) ^ (n+2) = _
      linear_combination h - h0
    have hz : (r i^m-1)^2 = 0 := by
      rw [sub_pow_char,one_pow,← pow_mul,mul_comm m 2,← hN,heq,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  have hne (i : A) : r i ≠ 0 := by
    intro h
    have h' := hr' i
    rw [h,zero_pow (show m ≠ 0 by rintro rfl;simp at hm)] at h'
    exact zero_ne_one h'
  have hnr (i : A) : r i ≠ 1 := by
    intro h
    have h1 := cluster le_rfl hmf r hfac 1 one_ne_zero (one_pow _)
    have h2 := card_pos.mpr (show (univ.filter fun j => r j = 1).Nonempty from
      ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    rw [h1,if_pos rfl] at h2
    omega
  have hp : Pairs r := fun i => (cluster le_rfl hmf r hfac _ (hne i) (hr' i)).trans (if_neg (hnr i))
  have hinv (σ : I) (i : A) : r (σ • i) = r i := by
    unfold r
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact Ideal.Quotient.eq.mpr (σ.prop _)
  have hx0 (i : A) : x i ∉ Q := mt Ideal.Quotient.eq_zero_iff_mem.mpr (hne i)
  have hx1 (i : A) : 1-x i ∉ Q := mt Ideal.Quotient.eq.mpr
    (show Ideal.Quotient.mk Q 1 ≠ Ideal.Quotient.mk Q (x i) by rw [map_one];exact (hnr i).symm)
  refine ⟨hp,hr',fun i j hij => ?_⟩
  have hs : (orbit I i).ncard = 2 := by
    have hsub : (orbit I i).toFinset ⊆ univ.filter fun k => r k = r i := by
      intro k hk
      obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hk
      exact mem_filter.mpr ⟨mem_univ _,hinv σ i⟩
    have hle := card_le_card hsub
    rw [hp i,← Set.ncard_eq_toFinset_card'] at hle
    by_contra h
    have hss := Set.ncard_le_one_iff_subsingleton.mp (show (orbit I i).ncard ≤ 1 by omega)
    have hfix (σ : I) : σ.val • x i = x i := by
      rw [← he]
      exact congrArg x (hss (mem_orbit i σ) (mem_orbit_self _))
    obtain ⟨w,hw,he',hd⟩ := uniform hm (Or.inr hN) (hr i) (hx0 i) (hx1 i)
    have hl := fixed_dvd 2 Q (fun σ => by rw [smul_sub,smul_one,smul_pow',hfix σ]) hd
    have := Nat.le_of_dvd hw hl
    omega
  by_contra! hh
  have he' := twins hm (Or.inr hN) x (fun σ i => he σ.val i) hr i j
    (hx0 i) (hx1 i) (hx0 j) (hx1 j) hs (fun σ hσ =>
      hh _ ⟨σ.val,rfl⟩ (hinv σ) hσ)
  exact hij (Ideal.Quotient.eq.mpr he')
end SunPair
namespace SunPair
open Polynomial NumberField MulAction OeisA217785 SunFamilies
open scoped Classical
variable {n a t : ℕ}

set_option maxHeartbeats 1200000 in
theorem cycle (ht : t = 3^a) (hl : 3 ≤ t) (hm : n+2 = 18*t)
    (hN : (n+1).Prime) (h : Nonexceptional n) : Cycle n := by
  have hi := SunJones.prime_irr (by omega) hN
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  let G := (toPermHom f.Gal A).range
  let L := f.SplittingField
  have hs : f.Separable := hi.separable
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {((2 : ℕ) : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have h2 : ¬ 2 ∣ 9*t := by
    have ho : Odd (9*t) := (by decide : Odd 9).mul (by rw [ht];exact (by decide : Odd 3).pow)
    exact ho.not_two_dvd_nat
  have heq : n+2 = 2*(9*t) := by omega
  obtain ⟨hp,hu',hd⟩ := paired h2 heq hc x hx he hr hu Q
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field _
  let r (i : A) := Ideal.Quotient.mk Q (x i)
  let : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk Q)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((SunNewton.under_nat (p := 2) Q).mpr (dvd_refl _)))
  obtain ⟨σ,hσ⟩ := SunFrobBlocks.lift_frob (p := 2) Q
  have hr' (i : A) : r (σ • i) = (r i)^2 := by unfold r;rw [he];exact hσ _
  have hprim : IsPreprimitive G A := SunFull.first_primitive hN (by omega) (dvd_refl _) hi
  obtain ⟨g,hg,hcy,hcard⟩ := SunNewton.neighbor_cycle (n := n) hN (by omega) (Or.inl (dvd_refl _))
  have halt := alternating (G := G) (r := r) ht hp (by omega) hl hu' (f := toPermHom f.Gal A σ)
    ⟨σ,rfl⟩ hr' hd hprim hg hcy (by omega)
  have hsign := SunEarlier.sign_obstruction
    (by omega : 1 ≤ n) (even_iff_two_dvd.mpr (by omega)) h
  obtain ⟨g,hg,hcy⟩ := SunCycles.full_cycle halt (by omega) (fun _ => hsign)
  exact SunCycles.lift_cycle hg hcy

theorem smooth (_hn : 1 ≤ n) (h4 : 4 ∣ n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n+2 → p = 2 ∨ p = 3) :
    ∃ b : ℕ, n+2 = 2*3^b := by
  obtain ⟨m,hm⟩ := (show 2 ∣ n+2 by omega)
  have he : m = 3^m.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p hp hd
    have hh := hs p hp (by rw [hm];exact dvd_mul_of_dvd_right hd _)
    rcases hh with rfl | rfl
    · omega
    rfl
  exact ⟨_,hm.trans (congrArg (2*·) he)⟩

theorem prime_many (hn : 1 ≤ n) (h4 : 4 ∣ n) (hN : (n+1).Prime) (hx : Nonexceptional n) :
    {p | Witness n p}.Infinite := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ n+2
  · obtain ⟨p,hp,h3,hd⟩ := h
    exact SunFull.conditional hp h3 hd (SunJones.prime_irr (by omega) hN) hx
  obtain ⟨b,hb⟩ := smooth hn h4 (by
    intro p hp hd
    have := hp.two_le
    by_contra hh
    exact h ⟨p,hp,by omega,hd⟩)
  apply many hn
  by_cases hsmall : b ≤ 2
  · interval_cases b <;> norm_num at hb
    · omega
    · rw [show n = 4 by omega];exact SunFrob.four
    exact (hx ⟨1,by decide,by omega⟩).elim
  have he : n+2 = 18*3^(b-2) := by
    rw [hb,show 18*3^(b-2) = 2*(3^2 * 3^(b-2)) by ring,← pow_add,show 2+(b-2) = b by omega]
  exact cycle rfl (Nat.le_self_pow (by omega : b-2 ≠ 0) 3) he hN hx
end SunPair
end

/- SunQuart -/
section
namespace SunQuart
open SunWild
open SunTower SunNewton NumberField Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    {n a w l e : ℕ}

lemma coeff_orders (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = a)
    (he : Q.ramificationIdx ℤ = e) (i : A) (hi : Exact Q (1-x i) w) (hxi : x i ∉ Q) :
    let F := ∏ j, (X+C (diff x i j))
    Exact Q (∏ j, diff x i j) (a*e+w) ∧
      ∀ k, 0 < k → k ≤ n+1 → Exact Q (F.coeff k) (((n+2).choose (k+1)).factorization 2*e) := by
  intro F
  have h0 := over_ne 2 Q
  constructor
  · have hn := nat_exact (p := 2) Q (by positivity : (n+2)*(n+1) ≠ 0)
    rw [show n+2-1 = n+1 by omega] at ha
    rw [ha,he,← identity hc x hx hu hr i] at hn
    have hh := hn.mul (flip hi) h0
    rw [show x i*(x i-1)*(∏ j ∈ univ.erase i, (x i-x j))*(x i-1) =
        x i * ∏ j, diff x i j by
      rw [augmented x i (fun r => r)]
      ring] at hh
    exact (hh.div (unit hxi) h0).2
  · intro k hk hk'
    have hh := ((unit hxi).pow h0 (n+2-(k+1))).mul
      (nat_exact (p := 2) Q (Nat.choose_pos (by omega : k+1 ≤ n+2)).ne') h0
    rw [he,mul_zero,zero_add,← centered hc x hx hu hr i k hk] at hh
    exact hh

set_option maxHeartbeats 650000 in
lemma ball_stats (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = a) (hl : l < a)
    (he : Q.ramificationIdx ℤ = e) (i : A) (hi : Exact Q (1-x i) w) (hxi : x i ∉ Q)
    (s : Finset (Option A)) (hs : ∀ k, k ∈ s ↔ 2^l*ord Q (diff x i k) < e) :
    sᶜ.card+1 = 2^(l+1) ∧
    Exact Q (∏ k ∈ sᶜ, diff x i k) ((l+1)*e+w) ∧
    ∀ k ∈ s, 2^(l+1)*ord Q (diff x i k) ≤ e := by
  obtain ⟨ht,hk⟩ := coeff_orders hc x hx hu hr ha he i hi hxi
  have hw' (k : Option A) := exact_ord Q (diff_ne x hx hu i k)
  have he' : 0 < e := he ▸ (ram_exact (p := 2) Q).pos.mpr ((under_nat (p := 2) Q).mpr (dvd_refl _))
  have hp := Nat.prime_two
  have hnode : node 2 (l+1) = 2^(l+1) := by simp [node]
  have hbound := node_le hp (by omega : 2 ≤ n+2) (by rw [ha];omega : l+1 ≤ _)
  have hv := SunBinary.node_eq hp (by omega : 2 ≤ n+2) (Nat.succ_pos l)
    (by rw [ha];omega)
  rw [ha,hnode] at hv
  rw [hnode] at hbound
  have hpos : 1 < 2^(l+1) := one_lt_pow₀ (by decide) (by omega)
  have hm := hk (2^(l+1)-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel hpos.le,show ((n+2).choose (2^(l+1))).factorization 2 = a-(l+1) by omega] at hm
  have hc' : Fintype.card (Option A) = n+1 := by simp [hc]
  have h0 := over_ne 2 Q
  obtain ⟨hc'',hv',hout⟩ := closest h0 he' (by rw [hc'] : Fintype.card (Option A)+1 = n+2)
    ha hl (diff x i) (fun k => ord Q (diff x i k)) hw' (by
      intro k hnk v hv
      constructor
      · rintro rfl
        rw [coeff_zero_eq_eval_zero,eval_prod] at hv
        simp only [eval_add,eval_X,eval_C,zero_add] at hv
        rw [hv.unique ht]
        omega
      · intro hk'
        exact (hv.unique (hk k hk' (by omega))).symm.le) hm s hs
  rw [← card_compl] at hc''
  refine ⟨hc'',?_,hout⟩
  have hprod := exact_prod h0 (diff x i) _ hw' s
  rw [hv'] at hprod
  rw [← prod_mul_prod_compl s] at ht
  have hh := (ht.div hprod h0).2
  rw [show a*e+w-(a-(l+1))*e = (l+1)*e+w by
    have h := congrArg (· * e) (Nat.sub_add_cancel hl : a-(l+1)+(l+1) = a)
    rw [add_mul] at h
    omega] at hh
  exact hh
end SunQuart
namespace SunQuart
open SunWild
open SunTower SunNewton NumberField Polynomial Finset MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    {n a w l e : ℕ}

set_option maxHeartbeats 650000 in
lemma ball (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = a) (hl : l < a)
    (he : Q.ramificationIdx ℤ = e) (i : A) (hi : Exact Q (1-x i) w)
    (hxi : x i ∉ Q) (hlt : 2^l*w < e) :
    ∃ B : Finset A, i ∈ B ∧ B.card = 2^(l+1) ∧
      Exact Q (∏ k ∈ B.erase i, (x i-x k)) ((l+1)*e+w) ∧
      (∀ k, k ∈ B ↔ k = i ∨ e ≤ 2^l*ord Q (x i-x k)) ∧
      (∀ k ∉ B, 2^(l+1)*ord Q (x i-x k) ≤ e) ∧
      ∀ k ∈ B, ord Q (1-x k) = w := by
  let s := univ.filter fun k => 2^l*ord Q (diff x i k) < e
  have hs (k : Option A) : k ∈ s ↔ 2^l*ord Q (diff x i k) < e := by simp [s]
  obtain ⟨hcard,ht,hout⟩ := ball_stats hc x hx hu hr ha hl he i hi hxi s hs
  let B := univ.filter fun k => k = i ∨ e ≤ 2^l*ord Q (x i-x k)
  have hB (k : A) : k ∈ B ↔ k = i ∨ e ≤ 2^l*ord Q (x i-x k) := by simp [B]
  have hBi := (hB i).mpr (Or.inl rfl)
  have heq : sᶜ = (B.erase i).image some := by
    ext k
    cases k with
    | none => simp [hs,diff,(flip hi).eq,hlt]
    | some k =>
      by_cases h : k = i
      · subst k; simp [hs,diff,(flip hi).eq,hlt]
      · simp [hs,hB,diff,h]
  rw [heq,card_image_of_injective _ (Option.some_injective A),card_erase_add_one hBi] at hcard
  rw [heq,prod_image (Option.some_injective A).injOn] at ht
  refine ⟨B,hBi,hcard,?_,hB,?_,?_⟩
  · convert ht using 1
    apply prod_congr rfl
    intro k hk
    simp [diff,(mem_erase.mp hk).1]
  · intro k hk
    have hne : k ≠ i := fun h => hk (h.symm ▸ hBi)
    have hm : some k ∈ s := by
      rw [hs]
      simpa [diff,hne] using lt_of_not_ge (fun h => hk ((hB k).mpr (Or.inr h)))
    simpa [diff,hne] using hout (some k) hm
  · intro k hk
    rcases (hB k).mp hk with rfl|hk
    · exact hi.eq
    by_cases h : k = i
    · rw [h];exact hi.eq
    have hlt' : w < ord Q (x i-x k) := by
      exact lt_of_not_ge fun h => hlt.not_ge (hk.trans (Nat.mul_le_mul_left _ h))
    have hd := exact_ord Q (sub_ne_zero.mpr (hx.ne (Ne.symm h)))
    have h1 := hi.add_hi (hd.lower hlt')
    rw [sub_add_sub_cancel] at h1
    exact h1.eq
end SunQuart
namespace SunQuart
open SunNewton SunTower NumberField
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {m n e : ℕ} {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(2:ℤ)})] {x : 𝓞 L}

omit [IsGalois ℚ L] in
lemma high (he : Q.ramificationIdx ℤ = e) (h : x^2-1 ∈ Q^(2*e)) : x-1 ∈ Q^e := by
  have hh := ram_exact (p := 2) Q
  rw [he,Nat.cast_ofNat] at hh
  by_contra hn
  have hx := exact_ord Q (show x-1 ≠ 0 by intro hz;rw [hz] at hn;simp at hn)
  have hl : ord Q (x-1) < e := lt_of_not_ge fun h' => hn (hx.lower h')
  have h0 := over_ne 2 Q
  have h2 := (hx.pow h0 2).add_hi ((hh.mul hx h0).lower (by omega))
  rw [show (x-1)^2+(2:𝓞 L)*(x-1) = x^2-1 by ring] at h2
  exact h2.2 (Ideal.pow_le_pow_right (by omega : 2*ord Q (x-1)+1 ≤ 2*e) h)

omit [IsGalois ℚ L] in
lemma deeper (he : Q.ramificationIdx ℤ = e) (h : x ∈ Q^e)
    (σ : Q.inertia Gal(L/ℚ)) : σ.val • x - x ∈ Q^(e+1) := by
  have hh := ram_exact (p := 2) Q
  rw [he,Nat.cast_ofNat] at hh
  obtain ⟨c,hc⟩ := expand hh h (over_ne 2 Q)
  have ht := SunLift.preserves σ _ hc
  rw [smul_sub,smul_mul',show σ.val • (2:𝓞 L) = 2 by rw [one_add_one_eq_two.symm,smul_add,smul_one]] at ht
  have hm := Ideal.mul_mem_mul hh.1 (σ.prop c)
  rw [← pow_succ] at hm
  convert (Q^(e+1)).add_mem ((Q^(e+1)).sub_mem ht hc) hm using 1
  ring

omit [IsGalois ℚ L] in
lemma close (he : Q.ramificationIdx ℤ = e) (hm : ¬2 ∣ m) (hn : n+2 = 4*m)
    (hx : x ∉ Q) (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (σ : Q.inertia Gal(L/ℚ)) (hne : σ.val • x ≠ x) :
    e < 2*ord Q (σ.val • x - x) := by
  have h0 := over_ne 2 Q
  have hh := ram_exact (p := 2) Q
  rw [he,Nat.cast_ofNat] at hh
  have hsq : (x^m)^2-1 ∈ Q^e := by
    apply high he
    rw [← pow_mul,← pow_mul,show m*(2*2) = n+2 by omega,hr,
      show (((n+1:ℕ):𝓞 L)+1)*x-((n+1:ℕ):𝓞 L)-1 = (2:𝓞 L)^2 * (m*(x-1)) by
        have h : ((n+2:ℕ):𝓞 L) = 4*m := by exact_mod_cast hn
        push_cast at h ⊢
        linear_combination (x-1)*h]
    exact Ideal.mul_mem_right _ _ (hh.pow h0 2).1
  have h := deeper he hsq σ
  rw [smul_sub,smul_one,smul_pow',smul_pow',sub_sub_sub_cancel_right] at h
  have ht : (σ.val • x)^m-x^m ∈ Q := by rw [← smul_pow'];exact σ.prop _
  have hm' := Ideal.mul_mem_mul hh.1 ht
  rw [← pow_succ] at hm'
  have hs : ((σ.val • x)^m-x^m)^2 ∈ Q^(e+1) := by
    convert (Q^(e+1)).sub_mem h (Ideal.mul_mem_right (x^m) _ hm') using 1
    ring
  have hx' : σ.val • x ∉ Q := by
    intro h'
    exact hx (by simpa using Q.sub_mem h' (σ.prop x))
  have hd := SunLayer.slope (p := 2) hm hx' (σ.prop x)
  have hm2 : (σ.val • x-x)^2 ∈ Q^(e+1) := by
    apply SunSimple.cancel h0 ((unit hd).pow h0 2)
    rw [mul_zero,zero_add,← mul_pow,geom_sum₂_mul]
    exact hs
  exact lt_of_not_ge (fun h' => ((exact_ord Q (sub_ne_zero.mpr hne)).pow h0 2).2
    (Ideal.pow_le_pow_right (Nat.succ_le_succ h') hm2))
end SunQuart
namespace SunQuart
open SunTower SunNewton NumberField Finset
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]

def Eigen (Q : Ideal (𝓞 L)) (y : 𝓞 L) :=
  ∀ σ : Q.inertia Gal(L/ℚ), σ.val • y = y ∨ σ.val • y = -y

lemma separate {A : Type} (S : Finset A) (z : A → 𝓞 L)
    (hv : ∀ i ∈ S, Exact Q (z i) (Q.ramificationIdx ℤ)) (hz : ∀ i ∈ S, Eigen Q (z i))
    {d : ℕ} {y : 𝓞 L} (he : Exact Q y d) (hd : ¬Q.ramificationIdx ℤ ∣ d)
    (hy : Eigen Q y) :
    ∃ σ : Q.inertia Gal(L/ℚ), σ.val • y ≠ y ∧ ∀ i ∈ S, σ.val • z i = z i := by
  induction S using Finset.induction_on generalizing d y with
  | empty =>
    by_contra! h
    apply hd (fixed_dvd 2 Q _ he)
    intro σ
    by_contra hh
    simpa using h σ hh
  | @insert i S hi ih =>
    have hz' := hz i (mem_insert_self i _)
    have ht := hv i (mem_insert_self i _)
    have hv0 (j) (hj : j ∈ S) := hv j (mem_insert_of_mem hj)
    have hz0 (j) (hj : j ∈ S) := hz j (mem_insert_of_mem hj)
    obtain ⟨σ,hσ,hσ'⟩ := ih hv0 hz0 he hd hy
    by_cases hs : σ.val • z i = z i
    · exact ⟨σ,hσ,by simpa only [forall_mem_insert] using And.intro hs hσ'⟩
    have hp : Eigen Q (y*z i) := by
      intro τ
      rw [smul_mul']
      rcases hy τ with h|h <;> rcases hz' τ with h'|h' <;> simp [h,h']
    obtain ⟨τ,hτ,hτ'⟩ := ih hv0 hz0 (he.mul ht (over_ne 2 Q))
      (fun h => hd (by simpa using Nat.dvd_sub h (dvd_refl (Q.ramificationIdx ℤ)))) hp
    by_cases ht' : τ.val • z i = z i
    · refine ⟨τ,fun h => hτ (by rw [smul_mul',h,ht']),?_⟩
      simpa only [forall_mem_insert] using And.intro ht' hτ'
    have hty : τ.val • y = y := (hy τ).resolve_right (fun h =>
      hτ (by rw [smul_mul',h,(hz' τ).resolve_left ht',neg_mul_neg]))
    refine ⟨σ*τ,?_,?_⟩
    · rw [Subgroup.coe_mul,mul_smul,hty];exact hσ
    rw [forall_mem_insert]
    constructor
    · rw [Subgroup.coe_mul,mul_smul,(hz' τ).resolve_left ht',smul_neg,
        (hz' σ).resolve_left hs,neg_neg]
    intro j hj
    rw [Subgroup.coe_mul,mul_smul,hτ' j hj,hσ' j hj]
end SunQuart
namespace SunQuart
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype A] [MulAction Gal(L/ℚ) A]
    {m n w : ℕ} {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]

set_option maxHeartbeats 950000 in
omit [IsGalois ℚ L] in
theorem mate (hm : ¬ 2 ∣ m) (hn : n+2 = 4*m)
    (ha : ((n+2)*(n+2-1)).factorization 2 = 2)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hu : ∀ i, x i ≠ 1) (i : A) (hi : Exact Q (1-x i) w)
    (hlt : w < Q.ramificationIdx ℤ) (hxi : x i ∉ Q) :
    ∃ z, Exact Q z (Q.ramificationIdx ℤ + w) ∧ Eigen Q z ∧
      ∀ σ : Q.inertia Gal(L/ℚ), σ.val • z = z ↔ σ.val • i = i := by
  let e := Q.ramificationIdx ℤ
  obtain ⟨T,hiT,hcT,ht,hT,hout,_⟩ := ball hc x hx hu hr ha (by decide : 0 < 2)
    rfl i hi hxi (by simpa using hlt)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (T.erase i).card = 1 by rw [card_erase_of_mem hiT,hcT];decide)
  have hij : i ≠ j := (mem_erase.mp (show j ∈ T.erase i by rw [hj];simp)).1.symm
  have heT : T = {i,j} := by rw [← insert_erase hiT,hj]
  rw [hj,prod_singleton,zero_add,one_mul] at ht
  let I := Q.inertia Gal(L/ℚ)
  have hc' (σ : I) : σ.val • i ∈ T := by
    by_contra h
    have hne : σ.val • i ≠ i := fun h' => h (h'.symm ▸ hiT)
    have h' := close rfl hm hn hxi (hr i) σ (by rw [← he];exact hx.ne hne)
    have hh := hout _ h
    have hd := exact_ord Q (sub_ne_zero.mpr (hx.ne hne))
    have hh' : ord Q (x i-x (σ.val • i)) = ord Q (x (σ.val • i)-x i) := by
      apply Exact.eq
      constructor
      · simpa using (Q^_).neg_mem hd.1
      intro h''
      exact hd.2 (by simpa using (Q^_).neg_mem h'')
    rw [hh',he] at hh
    norm_num at hh
    omega
  have hmem (l : A) (h : x i-x l ∈ Q^e) : l ∈ T := by
    apply (hT l).mpr
    by_cases hl : l = i
    · exact Or.inl hl
    right
    rw [pow_zero,one_mul]
    exact le_of_not_gt (fun h' => (exact_ord Q (sub_ne_zero.mpr (hx.ne (Ne.symm hl)))).2
      (Ideal.pow_le_pow_right h' h))
  have hd (σ : I) : σ.val • j ∈ T := by
    have hx' : x i-x (σ.val • i) ∈ Q^e := by
      rcases (hT _).mp (hc' σ) with h|h
      · rw [h,sub_self];exact Ideal.zero_mem _
      rw [pow_zero,one_mul] at h
      by_cases hl : σ.val • i = i
      · simp [hl]
      exact (exact_ord Q (sub_ne_zero.mpr (hx.ne (Ne.symm hl)))).lower h
    have hxy := SunLift.preserves σ e (ht.lower (Nat.le_add_right _ _))
    rw [smul_sub,← he,← he] at hxy
    apply hmem
    simpa using (Q^e).add_mem hx' hxy
  have hnz : x j-x i ≠ x i-x j := by
    intro hh
    have h2 : (2 : 𝓞 L)*(x i-x j) = 0 := by linear_combination -hh
    exact ht.nz ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  refine ⟨_,ht,?_,?_⟩
  all_goals
    intro σ
    have hh := hc' σ
    have hk := hd σ
    have hn' := (MulAction.injective σ.val).ne hij
    rw [heT,mem_insert,mem_singleton] at hh hk
    rw [smul_sub,← he,← he]
    rcases hh with hi'|hi' <;> rcases hk with hj'|hj' <;>
      simp [hi',hj',hnz,hij.symm] at hn' ⊢
end SunQuart
namespace SunQuart
open SunTower SunNewton NumberField Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype A] [MulAction Gal(L/ℚ) A] {n m : ℕ}

set_option maxHeartbeats 1200000 in
theorem transposition (hm : ¬ 2 ∣ m) (hn : n+2 = 4*m)
    (ha : ((n+2)*(n+2-1)).factorization 2 = 2)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hu : ∀ i, x i ≠ 1) (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})] :
    ∃ g ∈ (toPermHom Gal(L/ℚ) A).range, g.IsSwap := by
  let e := Q.ramificationIdx ℤ
  let I := Q.inertia Gal(L/ℚ)
  have hx0 (i : A) : x i ∉ Q := by
    intro h
    have h' := Q.sub_mem (Ideal.mul_mem_left _ (((n+1:ℕ):𝓞 L)+1) h)
      (Ideal.mem_of_dvd Q (dvd_pow_self _ (by omega : n+2 ≠ 0)) h)
    rw [hr,sub_sub_cancel] at h'
    have := (under_nat (p := 2) Q).mp h'
    omega
  have he0 : 0 < e := (ram_exact (p := 2) Q).pos.mpr ((under_nat (p := 2) Q).mpr (dvd_refl _))
  obtain ⟨b,hb,hb'⟩ := SunBinary.level_orbit (p := 2) le_rfl ha hc x hx hu he hr
    (by decide : 0 < 1) (by decide) Q
  change (orbit I b).ncard = 2 at hb
  change ∀ i, i ∈ orbit I b ↔ 2*ord Q (1-x i) = e at hb'
  have hb0 := (hb' b).mp (mem_orbit_self _)
  have hval (i : A) := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
  have hlt : ord Q (1-x b) < e := by omega
  obtain ⟨y,hy,hy',hby⟩ := mate hm hn ha hc x hx he hr hu b (hval b) hlt (hx0 b)
  let S := (orbit I b).toFinsetᶜ
  have hall (i : A) (hi : i ∈ S) :
      ∃ z, Exact Q z e ∧ Eigen Q z ∧ ∀ σ : I, σ.val • z = z ↔ σ.val • i = i := by
    have hn0 : i ∉ orbit I b := fun h => (mem_compl.mp hi) (Set.mem_toFinset.mpr h)
    have hz : ord Q (1-x i) = 0 := by
      by_contra! h'
      obtain ⟨j,hj,hj'⟩ := SunBinary.root_order (p := 2) (by decide : 0 < 2) he0
        le_rfl ha rfl (hr i) (hval i) (Nat.pos_of_ne_zero h')
      interval_cases j
      · change 0*ord Q (1-x i) = e at hj';omega
      exact hn0 ((hb' i).mpr hj')
    have hv := hval i
    rw [hz] at hv
    simpa only [add_zero] using mate hm hn ha hc x hx he hr hu i hv he0 (hx0 i)
  choose! z hz using hall
  have hnd : ¬ e ∣ e + ord Q (1-x b) := by
    intro h
    have hd : e ∣ ord Q (1-x b) := by simpa using Nat.dvd_sub h (dvd_refl e)
    have := Nat.le_of_dvd (by omega : 0 < ord Q (1-x b)) hd
    omega
  obtain ⟨σ,hσ,hfix⟩ := separate S z (fun i h => (hz i h).1)
    (fun i h => (hz i h).2.1) hy hnd hy'
  let g := toPermHom Gal(L/ℚ) A σ.val
  have hg : g b ≠ b := fun h => hσ ((hby σ).mpr h)
  have hsub : g.support ⊆ (orbit I b).toFinset := by
    intro i hi
    by_contra h
    have hh : i ∈ S := mem_compl.mpr h
    exact mem_support.mp hi (((hz i hh).2.2 σ).mp (hfix i hh))
  refine ⟨g,⟨σ.val,rfl⟩,card_support_eq_two.mp ?_⟩
  have h2 := two_le_card_support_of_ne_one (show g ≠ 1 by rintro h;exact hg (by rw [h];rfl))
  exact le_antisymm ((card_le_card hsub).trans (by rw [← Set.ncard_eq_toFinset_card',hb])) h2
end SunQuart
namespace SunQuart
open Polynomial NumberField MulAction OeisA217785 SunFamilies Equiv Equiv.Perm
open scoped Classical
variable {n : ℕ}

lemma force {A : Type} [Fintype A] (G : Subgroup (Perm A))
    (h : IsPreprimitive G A) (g : Perm A) (hs : g.IsSwap) (hg : g ∈ G) : G = ⊤ :=
  subgroup_eq_top_of_isPreprimitive_of_isSwap_mem h g hs hg

set_option maxHeartbeats 1100000 in
theorem symmetric (h8 : n % 8 = 2) (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    (toPermHom f.Gal A).range = ⊤ := by
  obtain ⟨m,hm⟩ := (show 4 ∣ n+2 by omega)
  have hmo : ¬ 2 ∣ m := by omega
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  let G := (toPermHom f.Gal A).range
  let L := f.SplittingField
  have hs : f.Separable := hi.separable
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {((2 : ℕ) : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have ha : ((n+2)*(n+2-1)).factorization 2 = 2 := by
    rw [show n+2-1 = n+1 by omega]
    exact (SunLayer.arithmetic (n := n) hmo (Or.inr hm)).2
  have hQ2 : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by simpa [P] using hQP
  let : Q.LiesOver (Ideal.span {(2 : ℤ)}) := hQ2
  obtain ⟨g,hg,hg'⟩ := transposition hmo hm ha hc x hx he hr hu Q
  have hm' : ¬(n+2).Prime := by
    intro hp
    have hd := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (by omega)
    omega
  exact force G (SunFull.all_primitive hm' hi) g hg' hg

theorem infinite (h8 : n % 8 = 2) (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    {p | Witness n p}.Infinite := by
  apply many (by omega : 1 ≤ n)
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  have h := symmetric h8 hi
  obtain ⟨g,hg,_⟩ := Finset.exists_cycleOn (Finset.univ : Finset A)
  exact SunCycles.lift_cycle (B := f.Gal) (by rw [h];trivial) hg
end SunQuart
end

/- SunSupport -/
section
namespace SunLinear
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)}
    {f g h : Perm A} {a : A}

lemma visits (hf : f.IsCycle) (T : Finset A) (ht : T ⊆ f.support) (x : A) :
    (∑ k ∈ range f.support.card, if x ∈ T.image (⇑(f^k)) then 1 else 0) ≤ T.card := by
  let S := (range f.support.card).filter fun k => x ∈ T.image (⇑(f^k))
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hit (k : S) : ∃ y ∈ T, (f^k.val) y = x :=
    mem_image.mp (mem_filter.mp k.prop).2
  choose y hy he using hit
  let F : S → T := fun k => ⟨y k,hy k⟩
  have hi : Function.Injective F := by
    intro i j hij
    have h : y i = y j := congrArg Subtype.val hij
    have hp := hf.pow_eq_pow_iff.mpr ⟨y i,mem_support.mp (ht (hy _)),
      (he i).trans (by rw [h];exact (he j).symm)⟩
    have hm := pow_eq_pow_iff_modEq.mp hp
    rw [hf.orderOf] at hm
    exact Subtype.ext (hm.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp i.prop).1)
      (mem_range.mp (mem_filter.mp j.prop).1))
  simpa [S] using Fintype.card_le_of_injective F hi

lemma shift (hf : f.IsCycle) (T : Finset A) (ht : T ⊆ f.support) (hy : a ∈ T)
    (hs : 6 ≤ T.card) (hl : 4*T.card+1 ≤ f.support.card)
    (hmul : 3 ∣ T.card+1 → 4*T.card+5 ≤ f.support.card) :
    ∃ k : ℕ, a ∉ T.image (⇑(f^k)) ∧
      3*((T ∩ T.image (⇑(f^k))).card+1) < T.card+1 := by
  let R := range f.support.card
  let w (x : A) (k : ℕ) : ℕ := if x ∈ T.image (⇑(f^k)) then 1 else 0
  let u (k : ℕ) := ∑ x ∈ T.erase a, w x k
  have hu : ∑ k ∈ R, u k ≤ (T.card-1)*T.card := by
    unfold u
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ T.erase a, T.card := sum_le_sum fun x _ => visits hf T ht x
      _ = _ := by rw [sum_const,smul_eq_mul,card_erase_of_mem hy]
  have hw : ∑ k ∈ R, w a k ≤ T.card := visits hf T ht a
  by_contra! h
  let c := 3*(T.card/3)
  have low (k : ℕ) : c ≤ c*w a k + 3*u k := by
    by_cases hk : a ∈ T.image (⇑(f^k))
    · simp only [w,if_pos hk,mul_one];omega
    have he : u k = (T ∩ T.image (⇑(f^k))).card := by
      unfold u w
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1
      ext x
      simp only [mem_filter,mem_erase,mem_inter]
      grind
    rw [he]
    have := h k hk
    unfold c
    omega
  have hh := sum_le_sum (s := R) (fun k _ => low k)
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at hh
  have hr : R.card = f.support.card := card_range _
  rw [hr] at hh
  have hm := hh.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hw) (Nat.mul_le_mul_left _ hu))
  have h1 : T.card-1+1 = T.card := by omega
  by_cases h3 : 3 ∣ T.card+1
  · have h2 : c+2 = T.card := by unfold c;omega
    have hm' := (Nat.mul_le_mul_right c (hmul h3)).trans hm
    nlinarith
  have h2 : T.card ≤ c+1 := by unfold c;omega
  have hm' := (Nat.mul_le_mul_right c hl).trans hm
  nlinarith [Nat.mul_le_mul_right T.card h2]

lemma comm (hg : g ∈ G) (hh : h ∈ G) (ha : h a ≠ a) (hb : h (g a) = g a) :
    ∃ k ∈ G, k ≠ 1 ∧ k.support.card ≤ 3*(g.support ∩ h.support).card := by
  let k := (h*g)⁻¹*(g*h)
  have hm (i : A) : i ∈ k.support ↔ g (h i) ≠ h (g i) := by
    rw [mem_support,show k = _ from rfl,mul_apply,Ne,inv_eq_iff_eq]
    rfl
  have hk : a ∈ k.support := (hm a).mpr (by rw [hb]; exact g.injective.ne ha)
  refine ⟨k,G.mul_mem (G.inv_mem (G.mul_mem hh hg)) (G.mul_mem hg hh),
    fun e => by rw [e] at hk;simp at hk,?_⟩
  let D := g.support ∩ h.support
  have hs : k.support ⊆ D ∪ (D.image (⇑g⁻¹) ∪ D.image (⇑h⁻¹)) := by
    intro i hi
    have he := (hm i).mp hi
    by_cases hgi : g i = i
    · rw [hgi] at he
      have hhi : h i ≠ i := fun e => he (by rw [e,hgi])
      have hd : h i ∈ D := mem_inter.mpr ⟨mem_support.mpr he,mem_support.mpr (h.injective.ne hhi)⟩
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,hd,h.symm_apply_apply i⟩))
    by_cases hhi : h i = i
    · rw [hhi] at he
      have hd : g i ∈ D := mem_inter.mpr ⟨mem_support.mpr (g.injective.ne hgi),mem_support.mpr he.symm⟩
      exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨_,hd,g.symm_apply_apply i⟩))
    exact mem_union_left _ (mem_inter.mpr ⟨mem_support.mpr hgi,mem_support.mpr hhi⟩)
  have hcard := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _))
  exact hcard.trans (by unfold D;omega)

lemma shrink (hpr : IsPreprimitive G A) (hf : f ∈ G) (hcy : f.IsCycle)
    (hl : f.support.card + 1 = Fintype.card A) (hg : g ∈ G) (hne : g ≠ 1)
    (hs : 7 ≤ g.support.card) (hd : 4*g.support.card ≤ Fintype.card A + 2)
    (hmul : 3 ∣ g.support.card → 4*g.support.card+2 ≤ Fintype.card A) :
    ∃ k ∈ G, k ≠ 1 ∧ k.support.card < g.support.card := by
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (two_le_card_support_of_ne_one hne))
  obtain ⟨b,hb⟩ := card_eq_one.mp (show f.supportᶜ.card = 1 by rw [card_compl];omega)
  have hb' : f b = b := notMem_support.mp (mem_compl.mp (by rw [hb];simp))
  obtain ⟨s,he⟩ := exists_smul_eq G a b
  have hsa : s.val a = b := he
  let T := (g.support.erase a).image s.val
  have ht : T ⊆ f.support := by
    intro i hi
    by_contra h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hm := mem_compl.mpr h
    rw [hb,mem_singleton,← hsa] at hm
    exact (mem_erase.mp hj).1 (s.val.injective hm)
  have hc : T.card = g.support.card - 1 :=
    (card_image_of_injective _ s.val.injective).trans (card_erase_of_mem ha)
  have ha' := mem_support.mp ha
  have hga : s.val (g a) ∈ T :=
    mem_image_of_mem _ (mem_erase.mpr ⟨ha',mem_support.mpr (g.injective.ne ha')⟩)
  obtain ⟨k,hk,hk'⟩ := shift hcy T ht hga (by omega) (by omega) (by omega)
  let q := s.val⁻¹ * f^k * s.val
  have hq : q ∈ G := G.mul_mem (G.mul_mem (G.inv_mem s.prop) (G.pow_mem hf k)) s.prop
  have hqa : q a = a := by
    simp only [q,mul_apply,hsa,pow_apply_eq_self_of_apply_eq_self hb']
    rw [← hsa];exact s.val.symm_apply_apply a
  have hu := G.mul_mem (G.mul_mem hq hg) (G.inv_mem hq)
  have hmov (i : A) : (q*g*q⁻¹) i ≠ i ↔ g (q⁻¹ i) ≠ q⁻¹ i := by
    rw [mul_apply,mul_apply,Ne,eq_inv_iff_eq.symm]
  have hit (i : A) (hi : i ≠ a) (hm : (q*g*q⁻¹) i ≠ i) :
      s.val i ∈ T.image (⇑(f^k)) := by
    have hxi : q⁻¹ i ≠ a := fun h => hi ((inv_eq_iff_eq.mp h).trans hqa)
    have hmem : s.val (q⁻¹ i) ∈ T :=
      mem_image_of_mem _ (mem_erase.mpr ⟨hxi,mem_support.mpr ((hmov i).mp hm)⟩)
    refine mem_image.mpr ⟨_,hmem,?_⟩
    have hiq := q.apply_symm_apply i
    change s.val⁻¹ ((f^k) (s.val (q⁻¹ i))) = i at hiq
    exact inv_eq_iff_eq.mp hiq
  have hfix : (q*g*q⁻¹) (g a) = g a := by
    by_contra hn
    exact hk (hit _ ha' hn)
  obtain ⟨v,hv,hv',hv''⟩ := comm hg hu ((hmov a).mpr
    (by rwa [inv_eq_iff_eq.mpr hqa.symm])) hfix
  refine ⟨v,hv,hv',hv''.trans_lt ?_⟩
  let D := g.support ∩ (q*g*q⁻¹).support
  have sub : (D.erase a).image s.val ⊆ T ∩ T.image (⇑(f^k)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hne,hd⟩ := mem_erase.mp hi
    obtain ⟨gi,qi⟩ := mem_inter.mp hd
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_erase.mpr ⟨hne,gi⟩),
      hit i hne (mem_support.mp qi)⟩
  have haD : a ∈ D := mem_inter.mpr ⟨ha,mem_support.mpr
    ((hmov a).mpr (by rwa [inv_eq_iff_eq.mpr hqa.symm]))⟩
  have hc' := card_le_card sub
  rw [card_image_of_injective _ s.val.injective,card_erase_of_mem haD] at hc'
  change 3*D.card < _
  omega

theorem sharp {g : Perm A} (hn : 30 ≤ Fintype.card A) (hpr : IsPreprimitive G A) (hf : f ∈ G) (hcy : f.IsCycle)
    (hl : f.support.card + 1 = Fintype.card A) (hg : g ∈ G) (hne : g ≠ 1)
    (hd : 4*g.support.card ≤ Fintype.card A + 2)
    (hmul : 3 ∣ g.support.card → 4*g.support.card+2 ≤ Fintype.card A) :
    alternatingGroup A ≤ G := by
  by_cases hs : 7 ≤ g.support.card
  · obtain ⟨v,hv,hv',hv''⟩ := shrink hpr hf hcy hl hg hne hs hd hmul
    exact sharp (g := v) hn hpr hf hcy hl hv hv' (by omega) (by omega)
  apply SunPair.small hpr hf hcy hl hg hne
  have h := two_le_card_support_of_ne_one hne
  have hb := Nat.mul_le_mul (show g.support.card - 1 ≤ 5 by omega)
    (show g.support.card - 1 ≤ 5 by omega)
  omega
termination_by g.support.card
decreasing_by exact hv''
end SunLinear
namespace SunLinear
open OeisA217785 Polynomial MulAction
open scoped Classical

theorem cycle {n : ℕ} (hn22 : 22 ≤ n) (h8 : 8 ∣ n+2) (hp : (n+1).Prime) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    let G := (toPermHom f.Gal A).range
    Irreducible f → IsPreprimitive G A →
    (∃ g ∈ G, g ≠ 1 ∧ 4*g.support.card ≤ n+2 ∧
      (3 ∣ g.support.card → 4*g.support.card+2 ≤ n)) →
    ∃ σ : f.Gal, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  intro f A G hi hpr hs
  obtain ⟨g,hg,hn,hg',h3⟩ := hs
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  obtain ⟨q,hq,hcy,hcard⟩ :=
    SunNewton.neighbor_cycle (n := n) hp (by omega) (Or.inl (dvd_refl _))
  have halt : alternatingGroup A ≤ G := by
    by_cases h30 : 30 ≤ n
    · exact sharp (by omega) hpr hq hcy (by omega) hg hn (by omega) (by omega)
    apply SunPair.small hpr hq hcy (by omega) hg hn
    have hs : g.support.card ≤ 5 := by omega
    have hle := Nat.mul_le_mul (show g.support.card-1 ≤ 4 by omega)
      (show g.support.card-1 ≤ 4 by omega)
    omega
  have hx : ¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) := by
    rintro ⟨k,_,he⟩
    rw [mul_assoc] at he
    omega
  have ho := SunEarlier.sign_obstruction (by omega : 1 ≤ n) (even_iff_two_dvd.mpr (by omega)) hx
  obtain ⟨v,hv,hv'⟩ := SunCycles.full_cycle halt (by omega) (fun _ => ho)
  exact SunCycles.lift_cycle hv hv'
end SunLinear
namespace SunLinear
open Polynomial OeisA217785 MulAction
open scoped Classical
open SunFamilies

def Pure : Prop :=
  ∀ n a : ℕ, 5 ≤ a → a.Prime → n+2 = 2^a → (n+1).Prime →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    let G := (toPermHom f.Gal A).range
    Irreducible f → IsPreprimitive G A →
    ∃ g ∈ G, g ≠ 1 ∧ 4*g.support.card ≤ n+2

def Mixed : Prop :=
  ∀ n a b : ℕ, 3 ≤ a → 0 < b → a.Coprime b → n+2 = 2^a*3^b → (n+1).Prime →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    let G := (toPermHom f.Gal A).range
    Irreducible f → IsPreprimitive G A →
    ∃ g ∈ G, g ≠ 1 ∧ 4*g.support.card < n+2

theorem pure (hs : Pure) (n a : ℕ) (ha : 5 ≤ a) (hpa : a.Prime)
    (he : n+2 = 2^a) (hp : (n+1).Prime) : Cycle n := by
  have hd : 32 ∣ n+2 := he.symm ▸ (pow_dvd_pow 2 ha)
  have hn := Nat.le_of_dvd (by omega : 0 < n+2) hd
  have hi := SunJones.prime_irr (by omega) hp
  have hpr := SunFull.first_primitive hp (by omega) (dvd_refl _) hi
  obtain ⟨g,hg,hne,hb⟩ := hs n a ha hpa he hp hi hpr
  refine cycle (by omega) (by omega) hp hi hpr ⟨g,hg,hne,hb,?_⟩
  intro h3
  by_contra! h
  have heq : n+2 = 4*g.support.card := by omega
  have hpow : 3 ∣ 2^a := he ▸ (heq.symm ▸ dvd_mul_of_dvd_right h3 4)
  exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hpow)

theorem mixed (hs : Mixed) (n a b : ℕ) (ha : 3 ≤ a) (hb : 0 < b) (hcop : a.Coprime b)
    (he : n+2 = 2^a*3^b) (hp : (n+1).Prime) : Cycle n := by
  have hd : 24 ∣ n+2 := by
    rw [he]
    exact mul_dvd_mul (pow_dvd_pow 2 ha) (dvd_pow_self 3 hb.ne')
  have hn := Nat.le_of_dvd (by omega : 0 < n+2) hd
  have hi := SunJones.prime_irr (by omega) hp
  have hpr := SunFull.first_primitive hp (by omega) (dvd_refl _) hi
  obtain ⟨g,hg,hne,hg'⟩ := hs n a b ha hb hcop he hp hi hpr
  exact cycle (by omega) (by omega) hp hi hpr ⟨g,hg,hne,by omega,by omega⟩

def Support : Prop := Pure ∧ Mixed

theorem last (hs : Support) (n a b : ℕ) (ha : 3 ≤ a) (he : n+2 = 2^a*3^b)
    (hp : (n+1).Prime) (hc : (b = 0 ∧ a.Prime) ∨ (0 < b ∧ a.Coprime b)) :
    Cycle n := by
  rcases hc with ⟨rfl,hpa⟩ | ⟨hb,hcop⟩
  · rw [pow_zero,mul_one] at he
    by_cases h5 : 5 ≤ a
    · exact pure hs.1 n a h5 hpa he hp
    have h3 : a = 3 := by
      have h4 : a ≠ 4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hpa
      omega
    subst a
    rw [show n = 6 by norm_num at he;omega]
    exact SunFrob.six
  exact mixed hs.2 n a b ha hb hcop he hp
end SunLinear
end

/- Numeric -/
section
namespace SunGap
open Real

lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y + x / y - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  linarith

lemma log5 : 1.607 < log 5 ∧ log 5 < 1.613 := by
  have h1 := tangent (x := (2:ℝ)^4/3) (y := 5) (by positivity) (by norm_num)
  have h2 := tangent (x := 5) (y := (2:ℝ)^4/3) (by positivity) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]

lemma log7 : 1.94 < log 7 ∧ log 7 < 1.948 := by
  have h1 := tangent (x := (3:ℝ)^3/2^2) (y := 7) (by positivity) (by norm_num)
  have h2 := tangent (x := 7) (y := (3:ℝ)^3/2^2) (by positivity) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]

lemma log11 : 2.39 < log 11 := by
  have h := tangent (x := (3:ℝ)^4/2^3) (y := 11) (by positivity) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9,log_three_gt_d9]

lemma log10 : 2.30 < log 10 ∧ log 10 < 2.31 := by
  rw [show (10:ℝ)=2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,log5.1,log5.2]

lemma logbig {N : ℝ} (hN : 10000 ≤ N) :
    9.2 < log N ∧ log (N+1) ≤ log N + 0.0001 ∧ 2*log (N+1) ≤ 0.0021*N ∧
    log (2*N+1) ≤ log N + 0.70 := by
  have h : 0 < N := by linarith
  have h10 := Real.log_le_log (by norm_num : (0:ℝ) < 10^4) (by linarith : (10:ℝ)^4 ≤ N)
  rw [Real.log_pow] at h10
  norm_num at h10
  have ht := tangent (y := 10000) (x := N+1) (by positivity) (by norm_num)
  rw [show (10000:ℝ)=10^4 by norm_num,Real.log_pow] at ht
  norm_num at ht
  have ht' := tangent (y := N) (x := N+1) (by positivity) h
  have h2 := tangent (y := 2*N) (x := 2*N+1) (by positivity) (by positivity)
  rw [Real.log_mul (by norm_num) h.ne'] at h2
  refine ⟨by linarith [log10.1],?_,by linarith [log10.2],?_⟩
  · have : (N+1)/N ≤ 1.0001 := (div_le_iff₀ h).mpr (by linarith)
    linarith
  · have : (2*N+1)/(2*N) ≤ 1.0001 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith [log_two_lt_d9]
end SunGap
end

/- Compare -/
section
namespace SunGap
open Real
variable {t x u r : ℝ}

noncomputable def G (t x : ℝ) := x*(t-log x-(t+0.70)*x)

lemma wide (ht : 9.2 ≤ t) (hx : 0.36 ≤ x) (hx' : x ≤ 0.5) :
    1.45 + 0.1*t < G t x := by
  have hx0 : 0 < x := by linarith
  have h := tangent hx0 (by norm_num : (0:ℝ)<1/2)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
  have hl : log x ≤ 2*x-1.69 := by linarith [log_two_gt_d9]
  have hp : 0 ≤ x*(1-x)-0.1 := by nlinarith
  unfold G
  linarith only [mul_le_mul_of_nonneg_left hl hx0.le, mul_nonneg (sub_nonneg.mpr ht) hp,
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'),hx,hx']

lemma narrow (hx : 0 < x) (t : ℝ) :
    (t+0.70)*x*(1-x)+1.68*x-4*x^2 ≤ G t x := by
  have h := tangent hx (by norm_num : (0:ℝ)<1/2^2)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,Real.log_pow] at h
  norm_num at h
  have hl : log x ≤ 4*x-2.38 := by linarith [log_two_gt_d9]
  unfold G
  linarith only [mul_le_mul_of_nonneg_left hl hx.le]

lemma substantial (ht : 9.2 ≤ t) (hx : 0 < x) (hx' : x ≤ 0.36)
    (hu : 2.39 ≤ (t+0.70)*x) :
    1.50 + 0.2*((t+0.70)*x) < G t x := by
  have hl := narrow hx t
  by_cases h : x ≤ 0.24
  · have hp := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ 0.8-x)
    linarith only [hl,hp,mul_nonneg hx.le (sub_nonneg.mpr h),h]
  have h' : 9.9*x ≤ (t+0.70)*x := by nlinarith
  have hp := mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ 0.8-x)
  linarith only [hl,hp,mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hx'),hx',h]

lemma medium (ht : 9.2 ≤ t) (hx : 0 < x) (hx' : x ≤ 0.36)
    (hu : 1.94 ≤ (t+0.70)*x) : 1.66 < G t x := by
  have hl := narrow hx t
  by_cases h : x ≤ 0.19
  · have hp := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ 1-x)
    linarith only [hl,hp,mul_nonneg hx.le (sub_nonneg.mpr h),h]
  have h' : 9.9*x ≤ (t+0.70)*x := by nlinarith
  have hp := mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ 1-x)
  linarith only [hl,hp,mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hx'),hx',h]

lemma modest (ht : 9.2 ≤ t) (hx : 0 < x) (hx' : x ≤ 0.36)
    (hu : 1.60 ≤ (t+0.70)*x) : 1.26 < G t x := by
  have hl := narrow hx t
  by_cases h : x ≤ 0.16
  · have hp := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ 1-x)
    linarith only [hl,hp,mul_nonneg hx.le (sub_nonneg.mpr h),h,hx]
  have h' : 9.9*x ≤ (t+0.70)*x := by nlinarith
  have hp := mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ 1-x)
  linarith only [hl,hp,mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hx'),hx',h]

lemma incompatible {A : ℕ} (ht : 9.2 ≤ t) (hx : 0 < x) (hx' : x ≤ 0.5)
    (ha : 5 ≤ A) (hu : log A ≤ (t+0.70)*x)
    (hl : G t x ≤ r+0.0021) (hr : r ≤ 1.44+0.1*(t+0.0001))
    (hr' : r ≤ 1.44+0.1*(2*log A+0.51))
    (h6 : A ≤ 6 → r ≤ 1.25) (h10 : A ≤ 10 → r ≤ 1.65) : False := by
  rcases le_total 0.36 x with h|h
  · linarith [wide ht h hx']
  by_cases hh : A ≤ 6
  · have hm := Real.log_le_log (by norm_num : (0:ℝ) < 5) (by exact_mod_cast ha : (5:ℝ) ≤ A)
    linarith [modest ht hx h (by linarith [log5.1]),h6 hh]
  by_cases hs : A ≤ 10
  · have hm := Real.log_le_log (by norm_num : (0:ℝ) < 7)
      (by exact_mod_cast (by omega : 7 ≤ A) : (7:ℝ) ≤ A)
    linarith [medium ht hx h (by linarith [log7.1]),h10 hs]
  have hm := Real.log_le_log (by norm_num : (0:ℝ) < 11)
    (by exact_mod_cast (by omega : 11 ≤ A) : (11:ℝ) ≤ A)
  linarith [substantial ht hx h (by linarith [log11])]
end SunGap
end

/- Cost -/
section
namespace SunGap
open Real Finset
variable {R p : ℕ}

noncomputable def price (p : ℕ) : ℝ := log p / (p-1 : ℝ)

lemma price_bound (hp : Nat.Prime p) :
    price p ≤ 0.1*log p +
      (if p=2 then 0.625 else 0) + (if p=3 then 0.44 else 0) +
      (if p=5 then 0.242 else 0) + (if p=7 then 0.130 else 0) := by
  unfold price
  by_cases h : p < 11
  · have he : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
      interval_cases p <;> first | omega | norm_num at hp
    rcases he with rfl|rfl|rfl|rfl <;> norm_num <;>
      linarith [log_two_lt_d9,log_three_lt_d9,log5.2,log7.2]
  have h11 : (11:ℝ) ≤ p := by exact_mod_cast (by omega : 11 ≤ p)
  rw [if_neg (by omega : p≠2),if_neg (by omega : p≠3),if_neg (by omega : p≠5),
    if_neg (by omega : p≠7),add_zero,add_zero,add_zero,add_zero,div_le_iff₀ (by linarith)]
  nlinarith [log_nonneg (by linarith : (1:ℝ) ≤ p)]

lemma price_tiny (hp : Nat.Prime p) :
    price p ≤ 0.405 + (if p=2 then 0.289 else 0) + (if p=3 then 0.145 else 0) := by
  unfold price
  by_cases h : p < 5
  · have he : p=2 ∨ p=3 := by interval_cases p <;> first | omega | norm_num at hp
    rcases he with rfl|rfl <;> norm_num <;> linarith [log_two_lt_d9,log_three_lt_d9]
  have h5 : (5:ℝ) ≤ p := by exact_mod_cast (by omega : 5 ≤ p)
  rw [if_neg (by omega : p≠2),if_neg (by omega : p≠3),add_zero,add_zero,div_le_iff₀ (by linarith)]
  linarith [tangent (by linarith : 0 < (p:ℝ)) (by norm_num : (0:ℝ) < 5),log5.2]

lemma single (s : Finset ℕ) (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∑ p ∈ s, if p=k then c else 0) ≤ c := by
  rw [sum_ite_eq']
  split <;> first | assumption | simp

lemma prices (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, price p) ≤ 1.44+0.1*log (∏ p ∈ s, p : ℕ) := by
  have h := sum_le_sum (s := s) (fun p h => price_bound (hp p h))
  simp only [sum_add_distrib,← mul_sum] at h
  rw [Nat.cast_prod,Real.log_prod (fun p h => by exact_mod_cast (hp p h).ne_zero)]
  linarith only [h,single s 2 (by norm_num : (0:ℝ) ≤ 0.625),
    single s 3 (by norm_num : (0:ℝ) ≤ 0.44),single s 5 (by norm_num : (0:ℝ) ≤ 0.242),
    single s 7 (by norm_num : (0:ℝ) ≤ 0.130)]

lemma tiny (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, price p) ≤ 0.405*s.card+0.434 := by
  have h := sum_le_sum (s := s) (fun p h => price_tiny (hp p h))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  linarith only [h,single s 2 (by norm_num : (0:ℝ) ≤ 0.289),
    single s 3 (by norm_num : (0:ℝ) ≤ 0.145)]

lemma sum_cost {N : ℕ} (h : ∀ p ∈ R.primeFactors, R.factorization p * (p-1) ≤ N) :
    log R ≤ (∑ p ∈ R.primeFactors, price p) * N := by
  rw [log_nat_eq_sum_factorization,Finsupp.sum,Finset.sum_mul]
  refine sum_le_sum fun p hp => ?_
  have h2 := (Nat.mem_primeFactors.mp hp).1.two_le
  have hh : (R.factorization p : ℝ) * ((p:ℝ)-1) ≤ N := by
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ p)]
    exact_mod_cast h p hp
  have h2' : (2:ℝ) ≤ p := by exact_mod_cast h2
  rw [price,div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_left hh (log_nonneg (by linarith : 1 ≤ (p:ℝ)))]

set_option maxHeartbeats 6000000 in
lemma counts {q : ℕ} (hq : q < 210) :
    q.primeFactors.card ≤ 3 ∧ (q < 30 → q.primeFactors.card ≤ 2) := by
  have h : ∀ i : Fin 210, i.val.primeFactors.card ≤ 3 ∧
      (i.val < 30 → i.val.primeFactors.card ≤ 2) := by decide +kernel
  exact h ⟨q,hq⟩
end SunGap
end

/- Radical -/
section
namespace SunGap
open Finset Real
variable {A B M R W : ℕ}

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos

lemma rad_set (n : ℕ) : (rad n).primeFactors = n.primeFactors :=
  Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors h

lemma dvd_rad {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n) : p ∣ rad n :=
  dvd_prod_of_mem (fun p => p) (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩)

lemma rad_square (hw : 0 < W) (hsq : ∀ p ∈ R.primeFactors, p^2 ∣ W) :
    rad R ^ 2 ∣ W := by
  have hrad : Squarefree (rad R) := by
    refine squarefree_prod_of_pairwise_isCoprime ?_ (fun p h => (Nat.prime_of_mem_primeFactors h).squarefree)
    intro p hp q hq hne
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne
  have hpos := rad_pos R
  rw [Nat.factorization_le_iff_dvd (by positivity : rad R ^ 2 ≠ 0) hw.ne' |>.symm]
  rw [Nat.factorization_pow]
  intro p
  simp only [Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hp : p ∈ R.primeFactors
  · have hg := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hw.ne').mp (hsq p hp)
    have := hrad.natFactorization_le_one p
    omega
  have hz : (rad R).factorization p = 0 := by
    by_contra hh
    have h : p ∈ (rad R).primeFactors := Finsupp.mem_support_iff.mpr hh
    exact hp (rad_set _ ▸ h)
  simp [hz]

lemma two_bounds (ha : 0 < A) (hb : 0 < B) (hm : 0 < M)
    (hsq : ∀ p ∈ R.primeFactors, p^2 ∣ A*B*M) :
    rad R ^ 2 ≤ A*B*M ∧ rad R ^ 2 ≤ A*(rad B*rad M)^2 ∧
    (Squarefree A → rad R ≤ rad B*rad M) := by
  have h (p : ℕ) (hp : p ∈ R.primeFactors) : p^2 ∣ A ∨ p ∣ rad B*rad M := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases hd : p ∣ B*M
    · right
      rcases hpr.dvd_mul.mp hd with h|h
      · exact dvd_mul_of_dvd_left (dvd_rad hpr hb h) _
      exact dvd_mul_of_dvd_right (dvd_rad hpr hm h) _
    have hh := hsq p hp
    rw [mul_assoc] at hh
    exact Or.inl (((hpr.coprime_iff_not_dvd.mpr hd).pow_left 2).dvd_of_dvd_mul_right hh)
  have hbp := rad_pos B
  have hmp := rad_pos M
  refine ⟨Nat.le_of_dvd (by positivity) (rad_square (by positivity) hsq),
    Nat.le_of_dvd (by positivity) (rad_square (by positivity) ?_),?_⟩
  · intro p hp
    rcases h p hp with h|h
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 2) _
  intro hs
  apply Nat.le_of_dvd (by positivity)
  refine prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
  intro p hp
  exact (h p hp).resolve_left fun hd => (Nat.squarefree_iff_prime_squarefree.mp hs p
    (Nat.prime_of_mem_primeFactors hp)) (by rwa [← sq])

lemma four (ha : 3 ≤ A) (hb : 3 ≤ B) (hm : 3 ≤ M) (hab : A.Coprime B)
    (ham : A.Coprime M) (hbm : B.Coprime M)
    (hr : ((rad B*rad M : ℕ) : ℝ) ≤ 2.25*A*log A) : 5 ≤ A := by
  let p := B.minFac
  let q := M.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hp' : p ∣ B := Nat.minFac_dvd _
  have hq' : q ∣ M := Nat.minFac_dvd _
  have hne := (Nat.coprime_primes hp hq).mp ((hbm.coprime_dvd_left hp').coprime_dvd_right hq')
  have hpr := Nat.le_of_dvd (rad_pos B) (dvd_rad hp (by omega) hp')
  have hqr := Nat.le_of_dvd (rad_pos M) (dvd_rad hq (by omega) hq')
  have ht : ((p*q:ℕ):ℝ) ≤ 2.25*A*log A := le_trans (by exact_mod_cast Nat.mul_le_mul hpr hqr) hr
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hpA := hp.coprime_iff_not_dvd.mp (hab.coprime_dvd_right hp').symm
  have hqA := hq.coprime_iff_not_dvd.mp (ham.coprime_dvd_right hq').symm
  by_contra! h
  have ht' (k : ℕ) (hk : 2.25*A*log A < k) : p*q < k := by exact_mod_cast lt_of_le_of_lt ht hk
  rcases (by omega : A=3 ∨ A=4) with rfl|rfl
  · have hl := ht' 10 (by norm_num;linarith [log_three_lt_d9])
    have f (r : ℕ) (h : r.Prime) (hd : ¬ r ∣ 3) : r = 2 ∨ 5 ≤ r := by
      by_cases he : r ≤ 4
      · interval_cases r <;> first | omega | (exfalso; revert h; decide)
      omega
    rcases f p hp hpA with hP|hP <;> rcases f q hq hqA with hQ|hQ <;> first | omega | nlinarith
  have hl := ht' 15 (by
    norm_num
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9])
  have f (r : ℕ) (h : r.Prime) (hd : ¬ r ∣ 4) : r = 3 ∨ 5 ≤ r := by
    by_cases he : r ≤ 4
    · interval_cases r <;> first | omega | (exfalso; revert h; decide)
    omega
  rcases f p hp hpA with hP|hP <;> rcases f q hq hqA with hQ|hQ <;> first | omega | nlinarith
end SunGap
end

/- Budget -/
section
namespace SunGap
open Real Finset
variable {A B M N R : ℕ}

lemma logQ {V : ℕ} (hA : 5 ≤ A) (hV : 0 < V)
    (ht : (V:ℝ) ≤ 2.25*A*log A) (h : rad R ^ 2 ≤ A*V^2) :
    log (rad R) ≤ 2*log A + 0.51 := by
  have hA' : 0 < (A:ℝ) := by positivity
  have hpos : 0 < log A := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hq : 0 < (rad R : ℝ) := by exact_mod_cast rad_pos R
  have hh := Real.log_le_log (sq_pos_of_pos hq) (by exact_mod_cast h :
    (rad R : ℝ)^2 ≤ (A:ℝ)*V^2)
  rw [Real.log_pow, Real.log_mul hA'.ne' (by positivity), Real.log_pow] at hh
  norm_num at hh
  have hV' := Real.log_le_log (by positivity) ht
  rw [Real.log_mul (by positivity) hpos.ne',Real.log_mul (by norm_num) hA'.ne'] at hV'
  have h225 : log 2.25 = 2*log 3 - 2*log 2 := by
    rw [show (2.25:ℝ) = 3^2/2^2 by norm_num,Real.log_div (by norm_num) (by norm_num),
      Real.log_pow,Real.log_pow]
    norm_num
  linarith [tangent hpos (by norm_num : (0:ℝ) < 2),log_three_lt_d9,log_two_gt_d9]

lemma smallQ {V : ℕ} (hA : 5 ≤ A)
    (ht : (V:ℝ) ≤ 2.25*A*log A) (h : rad R ^ 2 ≤ A*V^2)
    (hs : Squarefree A → rad R ≤ V) :
    (A ≤ 6 → rad R < 30) ∧ (A ≤ 10 → rad R < 210) := by
  constructor
  · intro ha
    have hv : (V:ℝ) < 30 := by
      have hh : log A ≤ 2 := by
        have hle := Real.log_le_log (by positivity : 0 < (A:ℝ)) (by exact_mod_cast ha : (A:ℝ) ≤ 6)
        rw [show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at hle
        linarith [log_two_lt_d9,log_three_lt_d9]
      have ha' : (A:ℝ) ≤ 6 := by exact_mod_cast ha
      nlinarith
    exact lt_of_le_of_lt (hs (by interval_cases A <;> (rw [Nat.squarefree_iff_nodup_primeFactorsList (by decide)];decide +kernel))) (by exact_mod_cast hv)
  intro ha
  have hh := Real.log_le_log (by positivity : 0 < (A:ℝ)) (by exact_mod_cast ha : (A:ℝ) ≤ 10)
  have ha' : (A:ℝ) ≤ 10 := by exact_mod_cast ha
  have hv : V ≤ 52 := by
    have : (V:ℝ) < 53 := by nlinarith [log10.2]
    exact Nat.le_of_lt_succ (by exact_mod_cast this : V < 53)
  have hh' := h.trans (Nat.mul_le_mul ha (Nat.pow_le_pow_left hv 2))
  nlinarith

set_option maxHeartbeats 900000 in
lemma budget (hn : 10000 ≤ N) (ha : 3 ≤ A) (hb : 3 ≤ B) (hab : A.Coprime B) (he : A*B=N)
    (hm : M=N+1)
    (ht : ((rad B*rad M : ℕ) : ℝ) ≤ 2.25*A*log A)
    (hsq : ∀ p ∈ R.primeFactors, p^2 ∣ N*M)
    (hv : ∀ p ∈ R.primeFactors, R.factorization p * (p-1) ≤ N)
    (x : ℝ) (hx : 0 < x) (hx' : x ≤ 0.5) (hu : log A ≤ (log N+0.70)*x)
    (hl : G (log N) x * N ≤ log R + 2*log M) : False := by
  have hN : 0 < N := by omega
  have hp : (0:ℝ) < N := by positivity
  have hm' : 3 ≤ M := by omega
  have hco : N.Coprime M := by rw [hm];exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have ham := hco.coprime_dvd_left (show A ∣ N by rw [← he];exact dvd_mul_right _ _)
  have hbm := hco.coprime_dvd_left (show B ∣ N by rw [← he];exact dvd_mul_left _ _)
  have h5 := four ha hb hm' hab ham hbm ht
  obtain ⟨h1,h2,h3⟩ := two_bounds (R := R) (by omega : 0 < A) (by omega : 0 < B)
    (by omega : 0 < M) (by rw [he];exact hsq)
  rw [he] at h1
  have hs := smallQ h5 ht h2 h3
  have hq := logQ h5 (Nat.mul_pos (rad_pos _) (rad_pos _)) ht h2
  have hq' : rad R ≤ M := by nlinarith
  have hlog := Real.log_le_log (by exact_mod_cast rad_pos R : (0:ℝ) < rad R)
    (by exact_mod_cast hq' : (rad R:ℝ) ≤ M)
  have hfc := fun p (h : p ∈ R.primeFactors) => Nat.prime_of_mem_primeFactors h
  have hcost := prices _ hfc
  have htiny := tiny _ hfc
  change _ ≤ 1.44+0.1*log (rad R) at hcost
  obtain ⟨ht0,hM,hM',_⟩ := logbig (by exact_mod_cast hn : (10000:ℝ) ≤ N)
  have hM0 : log (M:ℝ) = log ((N:ℝ)+1) := by rw [hm,Nat.cast_add,Nat.cast_one]
  rw [← hM0] at hM hM'
  refine incompatible (r := ∑ p ∈ R.primeFactors, price p) ht0.le hx hx' h5 hu ?_ ?_ ?_ ?_ ?_
  · apply le_of_mul_le_mul_right _ hp
    linarith only [hl,hM',sum_cost hv]
  · linarith only [hcost,hlog,hM]
  · linarith only [hcost,hq]
  · intro h
    have hc := (counts (hs.2 (by omega))).2 (hs.1 h)
    rw [rad_set] at hc
    have hh : (R.primeFactors.card:ℝ) ≤ 2 := by exact_mod_cast hc
    linarith
  intro h
  have hc := (counts (hs.2 h)).1
  rw [rad_set] at hc
  have hh : (R.primeFactors.card:ℝ) ≤ 3 := by exact_mod_cast hc
  linarith
end SunGap
end

/- Column -/
section
namespace SunGap
open Matrix Real Finset
open scoped ComplexOrder
variable {d : ℕ}

lemma mean (hd : 0 < d) (f : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i)
    (ht : ∑ i, f i ≤ (d:ℝ)^2) : ∏ i, f i ≤ (d:ℝ)^d := by
  have hd' : (0:ℝ) < d := by positivity
  have hi (i : Fin d) : f i ≤ exp (f i / d - 1)*d := by
    rw [← div_le_iff₀ hd']
    linarith [add_one_le_exp (f i / d - 1)]
  calc
    _ ≤ ∏ i : Fin d, exp (f i / d - 1)*d :=
      prod_le_prod (fun i _ => hf i) (fun i _ => hi i)
    _ = exp ((∑ i, f i) / d - d)*d^d := by
      rw [prod_mul_distrib,← exp_sum,sum_sub_distrib,← sum_div,sum_const,prod_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,mul_one]
    _ ≤ (d:ℝ)^d := by
      have ht' : (∑ i, f i) / d ≤ (d:ℝ) := (div_le_iff₀ hd').mpr (by rwa [← sq])
      exact mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (by linarith))

lemma column (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℂ) (hv : ∀ i j, ‖V i j‖ ≤ 1) :
    ‖V.det‖ ^ 2 ≤ (d:ℝ)^d := by
  have h := posSemidef_conjTranspose_mul_self V
  let f := h.isHermitian.eigenvalues
  have he : ‖V.det‖^2 = ∏ i, f i := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod,Complex.ofReal_pow,← Complex.conj_mul']
    have hd := h.isHermitian.det_eq_prod_eigenvalues
    rw [det_mul,det_conjTranspose] at hd
    exact hd
  rw [he]
  apply mean hd f h.eigenvalues_nonneg
  have ht : ∑ i, f i = ∑ i, ∑ j, ‖V j i‖^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.conj_mul']
    have ht := h.isHermitian.trace_eq_sum_eigenvalues
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply] at ht
    exact ht.symm
  rw [ht]
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (1:ℝ) := by
      exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
        pow_le_one₀ (norm_nonneg _) (hv j i)
    _ = _ := by simp [sq]

lemma disk (hd : 0 < d) (v : Fin d → ℂ) {t : ℝ} (ht : 0 < t)
    (hv : ∀ i, ‖v i‖ ≤ t) : ‖(vandermonde v).det‖ ^ 2 ≤ (d:ℝ)^d * t^(d*(d-1)) := by
  let u (i) := v i / (t:ℂ)
  have he : vandermonde v = vandermonde u * diagonal (fun j : Fin d => (t:ℂ)^j.val) := by
    ext i j
    rw [mul_diagonal,vandermonde_apply,vandermonde_apply,← mul_pow]
    unfold u
    rw [div_mul_cancel₀ _ (by exact_mod_cast ht.ne')]
  have hu (i j) : ‖vandermonde u i j‖ ≤ 1 := by
    rw [vandermonde_apply,norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    unfold u
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_le_one ht]
    exact hv i
  rw [he,det_mul,det_diagonal,prod_pow_eq_pow_sum,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ht,mul_pow,← pow_mul,← sum_range_id_mul_two]
  rw [← Finset.sum_range (f := fun k => k)]
  exact mul_le_mul_of_nonneg_right (column hd _ hu) (by positivity)
end SunGap
end

/- Energy -/
section
namespace SunGap
open Real Matrix
variable {d N M A R : ℕ}

noncomputable def radius (N : ℕ) := exp ((log N + 0.70) / N)

lemma bound_root (hn : 10000 ≤ N) (z : ℂ)
    (hz : z^(N+1) = ((N:ℂ)+1)*z - N) : ‖z‖ ≤ radius N := by
  have hp : (0:ℝ)<N := by positivity
  obtain ⟨ht,_,_,hl⟩ := logbig (by exact_mod_cast hn : (10000:ℝ) ≤ N)
  by_cases h : ‖z‖ ≤ 1
  · exact h.trans (one_le_exp_iff.mpr (div_nonneg (by linarith) hp.le))
  have hz' := norm_sub_le (((N:ℂ)+1)*z) (N:ℂ)
  rw [← hz,norm_pow,pow_succ,norm_mul,show (N:ℂ)+1=((N+1:ℕ):ℂ) by push_cast;rfl,
    Complex.norm_natCast,Complex.norm_natCast,Nat.cast_add,Nat.cast_one] at hz'
  have hu : ‖z‖^N ≤ 2*N+1 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < ‖z‖)
    nlinarith
  apply le_of_not_gt
  intro hg
  have hh := pow_lt_pow_left₀ hg (le_of_lt (exp_pos _)) (by omega : N≠0)
  unfold radius at hh
  rw [← exp_nat_mul,mul_div_cancel₀ _ hp.ne'] at hh
  exact (not_lt_of_ge (exp_le_exp.mpr hl)) (by rw [exp_log (by positivity)];exact hh.trans_le hu)

lemma log_radius : log (radius N) = (log N+0.70)/N := log_exp _

set_option maxHeartbeats 900000 in
lemma energy (hn : 0 < N) (hm : M=N+1) (ha : 0 < A) (hd : 0 < d) (hr : 0 < R)
    (hu : (A:ℝ) ≤ radius N ^ d)
    (h : ((M:ℝ)*N)^d ≤ (A:ℝ)*((M:ℝ)*N)*R*((d:ℝ)^d * radius N ^ (d*(d-1)))) :
    log A ≤ (log N+0.70)*((d:ℝ)/N) ∧
    G (log N) ((d:ℝ)/N) * N ≤ log R + 2*log M := by
  have hmp : 0 < M := by omega
  have hp : (0:ℝ)<N := by positivity
  have ht : 0 < radius N := exp_pos _
  have hlu := log_le_log (by positivity) hu
  rw [log_pow,log_radius] at hlu
  refine ⟨by convert hlu using 1;ring,?_⟩
  have hl := log_le_log (by positivity) h
  rw [log_pow, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_radius,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_one] at hl
  have hnm := log_le_log hp (by exact_mod_cast (by omega : N ≤ M) : (N:ℝ) ≤ M)
  have hG : G (log N) ((d:ℝ)/N) * N =
      d*(2*log N - log d - d*((log N+0.70)/N)) := by
    unfold G
    rw [log_div (by positivity) hp.ne']
    field_simp
    ring
  rw [hG]
  linarith only [hlu,hl,hnm,mul_le_mul_of_nonneg_left hnm (Nat.cast_nonneg (α := ℝ) d)]

lemma tighter (n : ℕ) (hn : 10000 ≤ n+1) :
    (1.25:ℝ)⁻¹^(n+1)*(2*(n:ℝ)+3) ≤ 1 := by
  rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
  suffices he : ∀ k : ℕ, 30 ≤ k → 2*(k:ℝ)+3 ≤ (1.25:ℝ)^(k+1) from he n (by omega)
  intro k hk
  induction k,hk using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    have h30 : (30:ℝ) ≤ k := by exact_mod_cast h
    rw [pow_succ]
    push_cast
    linarith
end SunGap
end

/- Cross -/
section
namespace SunGap
open NumberField Finset MulAction
open scoped Classical
variable {L I : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype I] [MulAction Gal(L/ℚ) I] {s : Finset I} {x : I → 𝓞 L}

noncomputable def cross {R : Type} [CommRing R] (x : I → R) (s : Finset I) :=
  ∏ i ∈ s, ∏ j ∈ sᶜ, (x i-x j)

def Stable (L : Type) [Field L] [NumberField L] [MulAction Gal(L/ℚ) I] (s : Finset I) :=
  ∀ (σ : Gal(L/ℚ)) i, σ • i ∈ s ↔ i ∈ s

omit [IsGalois ℚ L] in
lemma Stable.compl (hs : Stable L s) : Stable L sᶜ := by
  intro σ i
  rw [mem_compl,mem_compl,hs]

omit [Fintype I] in
lemma integer (hs : Stable L s) (he : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i) :
    ∃ z : ℤ, ∏ i ∈ s, x i = (z : 𝓞 L) := by
  let : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ ℚ L
  have h (σ : Gal(L/ℚ)) : σ • ∏ i ∈ s, x i = ∏ i ∈ s, x i := by
    rw [smul_prod']
    exact prod_equiv (toPerm σ) (fun i => (hs σ i).symm) (fun i _ => (he σ i).symm)
  obtain ⟨z,hz⟩ := Algebra.IsInvariant.isInvariant (A := ℤ) _ h
  exact ⟨z,by rw [← hz];simp⟩

lemma resultant (hs : Stable L s) (he : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i) :
    ∃ z : ℤ, cross x s = (z : 𝓞 L) := by
  apply integer hs (x := fun i => ∏ j ∈ sᶜ, (x i-x j))
  intro σ i
  rw [smul_prod']
  symm
  exact prod_equiv (toPerm σ) (fun j => (hs.compl σ j).symm)
    (fun j _ => by change σ • (x i-x j) = x (σ • i)-x (σ • j);rw [he,he,smul_sub])

omit [NumberField L] [IsGalois ℚ L] [MulAction Gal(L/ℚ) I] in
lemma cross_ne (hx : Function.Injective x) (s : Finset I) : cross x s ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (hx.ne (by rintro rfl;exact mem_compl.mp hj hi))

lemma at_one {n : ℕ} (hs : Stable L s)
    (he : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L)) :
    ∃ z : ℤ, (∏ i ∈ s, (1-x i)) = (z:𝓞 L) ∧ z.natAbs ≤ (n+2)*(n+1) := by
  have h (σ : Gal(L/ℚ)) (i : I) : 1-x (σ • i) = σ • (1-x i) := by rw [he,smul_sub,smul_one]
  obtain ⟨z,hz⟩ := integer (x := fun i => 1-x i) hs h
  obtain ⟨w,hw⟩ := integer (x := fun i => 1-x i) hs.compl h
  rw [← prod_mul_prod_compl s,hz,hw] at ho
  have ht : 2*(z*w) = ((n+1 : ℕ) : ℤ)*((n+2 : ℕ) : ℤ) := by exact_mod_cast ho
  refine ⟨z,hz,Nat.le_of_dvd (by positivity) ?_⟩
  have hd : z ∣ ((n+1 : ℕ) : ℤ)*((n+2 : ℕ) : ℤ) := by
    rw [← ht];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [mul_comm]
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
end SunGap
end

/- Inner -/
section
namespace SunGap
open Finset Matrix
open scoped Classical
variable {I : Type} [Fintype I] {n d : ℕ} {s : Finset I}

omit [Fintype I] in
lemma internal (hc : s.card = d) (hd : 0 < d) {t : ℝ} (ht : 0 < t) (v : I → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ t) :
    ‖∏ i ∈ s, ∏ j ∈ s.erase i, (v i - v j)‖ ≤ (d:ℝ)^d*t^(d*(d-1)) := by
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hc)).symm
  let r (i : Fin d) := v (e i)
  have h : ∏ i : Fin d, ∏ j ∈ ({i}ᶜ : Finset (Fin d)), (r i-r j) =
       ∏ i ∈ s, ∏ j ∈ s.erase i, (v i-v j) := by
    refine prod_bij (fun i _ => (e i).val) (fun i _ => (e i).prop)
      (fun _ _ _ _ he => e.injective (Subtype.ext he)) ?_ ?_
    · intro i hi
      exact ⟨e.symm ⟨i,hi⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩
    intro i _
    refine prod_bij (fun j _ => (e j).val) ?_
      (fun _ _ _ _ he => e.injective (Subtype.ext he)) ?_ (fun _ _ => rfl)
    · intro j hj
      have hne : j ≠ i := by simpa using hj
      exact mem_erase.mpr ⟨fun he => hne (e.injective (Subtype.ext he)),(e j).prop⟩
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have he : e.symm ⟨j,hj⟩ ≠ i := fun ht => hne (by rw [← ht,e.apply_symm_apply])
    exact ⟨_,by simpa using he,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hh := congrArg norm (SunSign.vandermonde_square r)
  rw [norm_pow,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,h] at hh
  rw [← hh]
  exact disk hd r ht (fun i => hv (e i))

lemma derivative_product (hc : Fintype.card I = n) (v : I → ℂ)
    (hx : Function.Injective v) (hu : ∀ i, v i ≠ 1)
    (hr : ∀ i, v i ^ (n+2) = (((n+1 : ℕ) : ℂ)+1)*v i - ((n+1 : ℕ) : ℂ))
    (s : Finset I) :
    (((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ))^s.card =
    ‖∏ i ∈ s, v i‖ * ‖∏ i ∈ s, (1-v i)‖ * ‖cross v s‖ *
    ‖∏ i ∈ s, ∏ j ∈ s.erase i, (v i-v j)‖ := by
  have ht (i : I) (hi : i ∈ s) :
      ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ) = ‖v i‖*‖1-v i‖ *
        ‖∏ j ∈ sᶜ, (v i-v j)‖ * ‖∏ j ∈ s.erase i, (v i-v j)‖ := by
    have h := congrArg norm (SunTower.identity hc v hx hu hr i)
    have hu' : univ.erase i = sᶜ ∪ s.erase i := by
      ext j
      by_cases hj : j = i
      · simp [hj,hi]
      by_cases h : j ∈ s <;> simp [hj,h]
    have hdis : Disjoint sᶜ (s.erase i) := disjoint_left.mpr (fun j hj h =>
      mem_compl.mp hj (mem_erase.mp h).2)
    rw [hu',prod_union hdis,norm_mul,norm_mul,norm_mul,Complex.norm_natCast,Nat.cast_mul,
      norm_sub_rev (v i) 1,← mul_assoc] at h
    exact h.symm
  unfold cross
  rw [← prod_const,norm_prod,norm_prod,norm_prod,norm_prod,← prod_mul_distrib,
    ← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl ht
end SunGap
end

/- Height -/
section
namespace SunGap
open NumberField Polynomial OeisA217785 Finset
open scoped Classical
variable {L I : Type} [Field L] [NumberField L]

lemma abs_cast (z : ℤ) : ‖(z:ℂ)‖ = (z.natAbs:ℝ) := by
  rw [Complex.norm_intCast,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]

def emb (φ : L →ₐ[ℚ] ℂ) : 𝓞 L →+* ℂ :=
  φ.toRingHom.comp (algebraMap (𝓞 L) L)

lemma emb_inj (φ : L →ₐ[ℚ] ℂ) : Function.Injective (emb φ) :=
  φ.injective.comp RingOfIntegers.coe_injective

lemma height (φ : L →ₐ[ℚ] ℂ) {a : ℤ[X]} (ha : a ≠ 0) (hu : IsUnit (a.coeff 0))
    (s : Finset I) (hc : s.card = a.natDegree)
    (z : I → L) (hz : Function.Injective z)
    (h : ∀ i ∈ s, aeval (z i) (a.map (Int.castRingHom ℚ)) = 0)
    (x : I → 𝓞 L) (hxi : ∀ i, (x i : L) = (z i)⁻¹) :
    ‖∏ i ∈ s, emb φ (x i)‖ = (a.leadingCoeff.natAbs:ℝ) := by
  have he (i : I) (hi : i ∈ s) : aeval (z i) a = 0 := by
    have hh := h i hi
    rwa [aeval_def,eval₂_map,show (algebraMap ℚ L).comp (Int.castRingHom ℚ) =
      Int.castRingHom L by ext;simp] at hh
  let f := a.map (Int.castRingHom L)
  have hf : f ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr ha
  have hd : f.natDegree = a.natDegree := natDegree_map_eq_of_injective Int.cast_injective a
  have hh : s.val.map z = f.roots := by
    apply Multiset.eq_of_le_of_card_le
    · apply (Multiset.le_iff_subset (Multiset.Nodup.map hz s.nodup)).mpr
      intro u hu
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hu
      apply (mem_roots hf).mpr
      simpa [IsRoot.def,f,eval_map,aeval_def] using he i hi
    · rw [Multiset.card_map,← Finset.card_def,hc,← hd]
      exact card_roots' _
  have hsp : f.Splits := splits_iff_card_roots.mpr (by
    rw [← hh,Multiset.card_map,← Finset.card_def,hc,hd])
  have hlead : f.leadingCoeff = (a.leadingCoeff : L) :=
    leadingCoeff_map_of_injective Int.cast_injective a
  have hcoeff (k) : f.coeff k = (a.coeff k : L) := coeff_map ..
  have hp := hsp.coeff_zero_eq_leadingCoeff_mul_prod_roots
  rw [hcoeff,hlead,← hh,show (s.val.map z).prod = ∏ i ∈ s, z i from rfl] at hp
  have ht := congrArg norm (congrArg φ hp)
  have h0 : ‖(a.coeff 0 : ℂ)‖ = 1 := by
    rcases Int.isUnit_iff.mp hu with h|h <;> simp [h]
  rw [map_intCast,h0,map_mul,map_mul,map_intCast,map_pow,map_neg,map_one,norm_mul,norm_mul,
    norm_pow,norm_neg,norm_one,one_pow,one_mul,abs_cast] at ht
  have hprod : (∏ i ∈ s, emb φ (x i)) = (φ (∏ i ∈ s, z i))⁻¹ := by
    rw [map_prod,← prod_inv_distrib]
    refine prod_congr rfl fun i _ => ?_
    change φ (x i : L) = _
    rw [hxi,map_inv₀]
  rw [hprod,norm_inv]
  exact (eq_inv_of_mul_eq_one_left ht.symm).symm
end SunGap
end

/- Measure -/
section
namespace SunGap
open Real NumberField Polynomial Finset OeisA217785
open scoped Classical
variable {I L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  [Fintype I] [MulAction Gal(L/ℚ) I] {n A : ℕ} {s : Finset I} {x : I → 𝓞 L}

set_option maxHeartbeats 1000000 in
theorem lower (φ : L →ₐ[ℚ] ℂ) (hs : Stable L s)
    (hc : Fintype.card I = n) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : I), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L))
    (hn : 10000 ≤ n+1) (hd : 0 < s.card) (ha : 0 < A)
    (ha' : ‖∏ i ∈ s, emb φ (x i)‖ = (A:ℝ))
    (z : ℤ) (hz : cross x s = (z : 𝓞 L)) :
    log A ≤ (log ((n+1:ℕ):ℝ)+0.70)*((s.card:ℝ)/((n+1:ℕ):ℝ)) ∧
    G (log ((n+1:ℕ):ℝ)) ((s.card:ℝ)/((n+1:ℕ):ℝ)) * ((n+1:ℕ):ℝ) ≤
      log z.natAbs + 2*log ((n+2:ℕ):ℝ) := by
  let v := emb φ ∘ x
  have hv (i : I) : v i ^ (n+2) = (((n+1 : ℕ) : ℂ)+1)*v i - ((n+1 : ℕ) : ℂ) := by
    simpa only [v,Function.comp_apply,map_pow,map_sub,map_mul,map_add,map_natCast,map_one]
      using congrArg (emb φ) (hr i)
  have hv' (i) : v i ≠ 1 := fun h => hu i ((emb_inj φ) (h.trans (map_one _).symm))
  have hb (i) := bound_root hn _ (hv i)
  have hw : ‖∏ i ∈ s, (1 - v i)‖ ≤ ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ) := by
    obtain ⟨w,hw,hw'⟩ := at_one hs he ho
    have h := congrArg (emb φ) hw
    simp only [map_prod,map_sub,map_one,map_intCast] at h
    unfold v
    simp only [Function.comp_apply,h,abs_cast]
    exact_mod_cast hw'
  have hcr : ‖cross v s‖ = (z.natAbs : ℝ) := by
    have h := congrArg (emb φ) hz
    simp only [cross,map_prod,map_sub,map_intCast] at h
    exact (congrArg norm h).trans (abs_cast z)
  have hz' : 0 < z.natAbs := Int.natAbs_pos.mpr fun h =>
    cross_ne hx s (by rw [hz,h,Int.cast_zero])
  apply energy (by positivity) rfl ha hd hz'
  · rw [← ha',norm_prod,← prod_const]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hb i)
  rw [derivative_product hc v ((emb_inj φ).comp hx) hv' hv s,hcr]
  change ‖∏ i ∈ s, emb φ (x i)‖ * _ * _ * _ ≤ _
  rw [ha']
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (internal rfl hd (exp_pos _) v hb)
    (norm_nonneg _) (by positivity)
end SunGap
end

/- Exclude -/
section
namespace SunGap
open Real NumberField Polynomial Finset OeisA217785 SunWindow SunResultantProof
open SunBasic
open scoped Classical

def Local : Prop :=
  ∀ (n : ℕ) (I L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype I] [MulAction Gal(L/ℚ) I], Fintype.card I = n →
    ∀ (x : I → 𝓞 L), Function.Injective x → (∀ i, x i ≠ 1) →
    (∀ (σ : Gal(L/ℚ)) (i : I), x (σ • i) = σ • x i) →
    (∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) →
    ∀ (s : Finset I), Stable L s → ∀ z : ℤ, cross x s = (z : 𝓞 L) →
    ∀ p ∈ z.natAbs.primeFactors, p^2 ∣ (n+1)*(n+2) ∧ z.natAbs.factorization p * (p-1) ≤ n+1

lemma trace_limit {n : ℕ} {a b : ℤ[X]} (hn : 10000 ≤ n+1) (hab : polyS n = a*b)
    (ha : 3 ≤ a.leadingCoeff.natAbs) (hb : 3 ≤ b.leadingCoeff.natAbs)
    (hAB : a.leadingCoeff.natAbs*b.leadingCoeff.natAbs = n+1)
    (hc : a.leadingCoeff.natAbs.Coprime b.leadingCoeff.natAbs) :
    ((rad b.leadingCoeff.natAbs*rad (n+2):ℕ):ℝ) ≤ 2.25*a.leadingCoeff.natAbs*log a.leadingCoeff.natAbs := by
  obtain ⟨hd,hpos,_⟩ := SunTrace.necessary (by omega) hab ha hb hAB hc
  have h := Nat.le_of_dvd hpos hd
  have hl := SunTrace.trace_natAbs_le_log (a := a) (n := n) ⟨b,hab⟩ 1.25 (by norm_num) (tighter n hn)
  rw [show (1:ℝ)+1.25 = 2.25 by norm_num] at hl
  exact le_trans (by exact_mod_cast h) hl

set_option maxHeartbeats 2200000 in
theorem exclude (hlocal : Local) {n : ℕ} (hn : 10000 ≤ n+1) :
    Irreducible ((polyS n).map (Int.castRingHom ℚ)) := by
  by_contra h
  obtain ⟨a,b,hab,ha,hdeg⟩ := SunShift.factor_pair (by omega : 1 ≤ n) h
  obtain ⟨hA,hB,hAB,hc,_⟩ := constraints n a b hab ha (ha.trans_le hdeg)
  have ht := trace_limit hn hab hA hB hAB hc
  let f := (polyS n).map (Int.castRingHom ℚ)
  let L := f.SplittingField
  let I := f.rootSet L
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let φ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨x,hx,hxi,he,hr,ho⟩ := reciprocal_identified n
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (sunDegree n)
  have hcard : Fintype.card I = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  have hu (i : I) : x i ≠ 1 := by
    intro hi
    have hh : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [hh,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have h0 : (polyS n).coeff 0 = 1 := by simp [polyS,finsetSum_coeff,coeff_X_pow]
  have hu0 : IsUnit (a.coeff 0) := isUnit_of_dvd_one
    ⟨b.coeff 0, by simpa [hab, coeff_mul] using h0.symm⟩
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [h] at hdeg;omega
  obtain ⟨s,hc',hroot,hstab⟩ := divisor_set hs (Polynomial.map_dvd _ (show a ∣ polyS n from ⟨b,hab⟩))
  rw [natDegree_map_eq_of_injective Int.cast_injective] at hc'
  have hh := height φ ha0 hu0 s hc' (fun i : I => i.val) Subtype.val_injective hroot x hxi
  have hs' : Stable L s := hstab
  obtain ⟨z,hz⟩ := resultant hs' he
  have hv := hlocal n I L hcard x hx hu he hr s hs' z hz
  obtain ⟨hl,hg⟩ := lower φ hs' hcard hx hu he hr ho hn (by omega)
    (by omega : 0 < a.leadingCoeff.natAbs) hh z hz
  have hsum := sunDegree n
  rw [hab,natDegree_mul ha0 hb0] at hsum
  refine budget hn hA hB hc hAB rfl ht (R := z.natAbs)
    (fun p h => (hv p h).1) (fun p h => (hv p h).2) _ ?_ ?_ hl hg
  · exact div_pos (by exact_mod_cast (by omega : 0 < s.card)) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have hle : 2*(s.card:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (by omega : 2*s.card ≤ n+1)
  linarith
end SunGap
end

/- Knot -/
section
namespace SunPacket
open SunNewton
variable {p a i j k M : ℕ}

def size (p i : ℕ) := if i=0 then 0 else p^i

def span (p i : ℕ) := if i=0 then p else p^i*(p-1)

lemma step (hp : 2 ≤ p) (i : ℕ) : size p (i+1) = size p i + span p i := by
  by_cases h : i=0
  · simp [h,size,span]
  simp only [size,span,if_neg h,if_neg (Nat.succ_ne_zero i),pow_succ,Nat.mul_sub,mul_one]
  have h : p^i ≤ p^i*p := Nat.le_mul_of_pos_right _ (by omega)
  omega

lemma span_pos (hp : 2 ≤ p) (j : ℕ) : 0 < span p j := by
  unfold span
  split
  · omega
  have : 0 < p-1 := by omega
  positivity

lemma mono (hp : 2 ≤ p) (h : i ≤ j) : span p i ≤ span p j := by
  unfold span
  by_cases hi : i=0
  · rw [if_pos hi]
    split
    · exact le_rfl
    exact le_trans (Nat.le_self_pow (by omega) _) (Nat.le_mul_of_pos_right _ (by omega))
  rw [if_neg hi,if_neg (by omega : j ≠ 0)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

lemma size_mono (hp : 2 ≤ p) : StrictMono (size p) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [step hp]
  exact Nat.lt_add_of_pos_right (span_pos hp i)

lemma strict (hp : 2 ≤ p) (hj : 0 < j ∨ 2 < p) : span p j < span p (j+1) := by
  by_cases hz : j=0
  · simp [hz,span]
    exact lt_mul_of_one_lt_right (by omega) (by omega)
  rw [span,span,if_neg hz,if_neg (by omega : j+1 ≠ 0)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega) (by omega)) (by omega)

lemma left (hp : 2 ≤ p) (hj : j < a) (hi : i ≤ j+1) :
    (a-(j+1))*span p j+size p (j+1) ≤ (a-i)*span p j+size p i := by
  induction hi using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ i h ih =>
    rw [step hp i] at ih
    have h1 := mono hp (show i ≤ j by omega)
    rw [show a-i=a-(i+1)+1 by omega,add_mul,one_mul]
    omega

lemma right (hp : 2 ≤ p) (_hj : j < a) (hj' : 0 < j ∨ 2 < p ∨ j+1=a)
    (hi : j+1 < i) (hia : i ≤ a) :
    (a-(j+1))*span p j+size p (j+1) < (a-i)*span p j+size p i := by
  have hs := strict hp (show 0 < j ∨ 2 < p by omega)
  induction i,hi using Nat.le_induction with
  | base =>
    rw [step hp (j+1),show a-(j+1) = (a-(j+1+1))+1 by omega,add_mul,one_mul]
    rw [Nat.succ_eq_add_one]
    omega
  | succ i hi ih =>
    specialize ih (by omega)
    rw [step hp i]
    rw [show a-i = a-(i+1)+1 by omega,add_mul,one_mul] at ih
    have := mono hp (show j ≤ i by omega)
    omega

lemma vertex (hp : p.Prime) (ha : (M*(M-1)).factorization p = a) (hj : j < a)
    (hj' : 0 < j ∨ 2 < p ∨ j+1=a)
    {t : ℕ} (h : (k ≤ 1 → a ≤ t) ∧ (2 ≤ k → (M.choose k).factorization p ≤ t)) (hk : k ≤ M) :
    (a-(j+1))*span p j+p^(j+1) ≤ t*span p j+k ∧
    (p^(j+1) < k → (a-(j+1))*span p j+p^(j+1) < t*span p j+k) := by
  obtain ⟨i,hi,hi',hi''⟩ : ∃ i ≤ a, size p i ≤ k ∧ a-i ≤ t := by
    by_cases h2 : 2 ≤ k
    · obtain ⟨i,hi,hk,ht⟩ := dominates hp h2 hk
      rw [ha] at hi ht
      refine ⟨i,hi,?_,ht.trans (h.2 h2)⟩
      unfold size node at *
      split_ifs at * <;> omega
    exact ⟨0,by omega,by simp [size],by simpa using h.1 (by omega)⟩
  have h1 := Nat.mul_le_mul_right (span p j) hi''
  rw [← show size p (j+1) = p^(j+1) by simp [size]]
  rcases le_or_gt i (j+1) with h'|h'
  · have h2 := left hp.two_le hj h'
    have h3 := (size_mono hp.two_le).monotone h'
    by_cases he : i = j+1
    · subst i;omega
    have h4 := (size_mono hp.two_le) (lt_of_le_of_ne h' he)
    omega
  have h2 := right hp.two_le hj hj' h' hi
  omega
end SunPacket
end

/- Threshold -/
section
namespace SunPacket
open SunNewton Finset Polynomial
open scoped Classical
variable {I R : Type} [Fintype I] [CommRing R] [IsDedekindDomain R]
  {Q : Ideal R} [Q.IsMaximal] {M p a j e : ℕ}

lemma threshold (h0 : Q ≠ ⊥) (he : 0 < e) (hc : Fintype.card I = M)
    (hp : p.Prime) (hM : 2 ≤ M) (ha : (M*(M-1)).factorization p = a) (hj : j < a)
    (hj' : 0 < j ∨ 2 < p ∨ j+1=a)
    (x : I → R) (w : I → ℕ) (hw : ∀ i, Exact Q (x i) (w i))
    (hlo : ∀ k ≤ M, ∀ v, Exact Q ((∏ i, (X+C (x i))).coeff k) v →
      (k ≤ 1 → a*e ≤ v) ∧ (2 ≤ k → (M.choose k).factorization p*e ≤ v))
    (hv : Exact Q ((∏ i, (X+C (x i))).coeff (p^(j+1))) ((a-(j+1))*e))
    (s : Finset I) (hs : ∀ i, i ∈ s ↔ span p j * w i < e) :
    sᶜ.card = p^(j+1) ∧ (∑ i ∈ s, w i) = (a-(j+1))*e := by
  let b := p^(j+1)
  have ht : b ≤ M := split_bound hp hM (by rw [ha];exact hj)
  let k := Fintype.card I - s.card
  have hk : k ≤ M := hc ▸ Nat.sub_le _ _
  have hv' := threshold_exact h0 x w hw s hs
  have ht' := threshold_bound h0 x w hw s hs (ht.trans_eq hc.symm) hv
  have hc' := hlo k hk _ hv'
  let t := if k ≤ 1 then a else (M.choose k).factorization p
  have ht0 : t*e ≤ ∑ i ∈ s, w i := by
    unfold t
    split
    · exact hc'.1 (by assumption)
    exact hc'.2 (by omega)
  have hdom := vertex hp ha hj hj' (t := t)
    ⟨fun h => by simp [t,h],fun h => by simp [t,show ¬k ≤ 1 by omega]⟩ hk
  have his : (t*span p j+k)*e ≤ span p j*(∑ i ∈ s, w i) + k*e := by
    rw [add_mul,mul_right_comm t,mul_comm (t*e)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ht0) _
  have hr : ((a-(j+1))*span p j+b)*e = span p j*((a-(j+1))*e)+b*e := by ring
  have hcard : k = b := by
    rcases lt_trichotomy k b with h|h|h
    · have hlt := lt_of_le_of_lt his (ht'.2 h)
      rw [← hr] at hlt
      exact ((Nat.mul_le_mul_right e hdom.1).not_gt hlt).elim
    · exact h
    have hle := his.trans ht'.1
    rw [← hr] at hle
    exact (hle.not_gt (Nat.mul_lt_mul_of_pos_right (hdom.2 h) he)).elim
  rw [card_compl]
  refine ⟨hcard,?_⟩
  change Exact Q _ (∑ i ∈ s, w i) at hv'
  rw [show Fintype.card I - s.card = p^(j+1) from hcard] at hv'
  exact hv'.unique hv
end SunPacket
end

/- Center -/
section
namespace SunPacket
open NumberField Finset SunNewton
variable {L : Type} [Field L] [NumberField L] {p m a n e : ℕ} [hp : Fact p.Prime]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {x y : 𝓞 L}

omit hp in
lemma exponents (hp : p.Prime) (hm : ¬p ∣ m) (a : ℕ) :
    ∃ u t : ℕ, p^(a+1)*u = m*t+1 := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => hm (h.symm ▸ dvd_zero _))
  have hpc := (hp.coprime_iff_not_dvd.mpr hm).pow_left (a+1)
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.mpr hm0).ne'
  have hv : (p^(a+1))^m.totient ≡ 1 [MOD m] := Nat.ModEq.pow_totient hpc
  have h1 : 1 ≤ (p^(a+1))^m.totient :=
    (Nat.one_le_pow _ _ (Nat.pow_pos hp.pos))
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' h1).mp hv.symm
  refine ⟨(p^(a+1))^b,t,?_⟩
  rw [hb,pow_succ'] at ht h1
  omega

omit [NumberField L] hp hQ in
lemma lift_power (he : 0 < e) (h : y-1 ∈ Q^e) : y^p-1 ∈ Q^(e+1) := by
  let f := Ideal.Quotient.mk Q
  have hy : Ideal.Quotient.mk Q y = 1 := by
    rw [← map_one f]
    exact Ideal.Quotient.eq.mpr (Ideal.pow_le_self he.ne' h)
  have hs : ∑ k ∈ range p, y^k ∈ Q := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sum]
    simp only [map_pow,hy,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,← map_natCast (Ideal.Quotient.mk Q)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  rw [← geom_sum_mul,pow_succ' Q]
  exact Ideal.mul_mem_mul hs h

omit [NumberField L] in
lemma lift_center (hm : ¬p ∣ m) (ha : 0 < a) (he : 0 < e)
    (h : (x^m)^(p^a)-1 ∈ Q^(a*e)) :
    ∃ c : 𝓞 L, c-x ∈ Q ∧ c^m-1 ∈ Q^(a*e+1) := by
  have hx : x^m-1 ∈ Q := by
    let K := 𝓞 L ⧸ Q
    let f := Ideal.Quotient.mk Q
    let : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast (Ideal.Quotient.mk Q)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _)))
    apply hQ.isPrime.mem_of_pow_mem (p^a)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh : f ((x^m)^(p^a)-1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_self (by positivity) h)
    rw [map_sub,map_pow,map_one] at hh
    change f _ = _
    rw [map_pow,map_sub,map_one,sub_pow_char_pow,one_pow,hh]
  obtain ⟨u,t,ht⟩ := exponents hp.out hm a
  refine ⟨x^(p^(a+1)*u),?_,?_⟩
  · rw [ht,pow_succ,pow_mul,← sub_one_mul]
    apply Ideal.mul_mem_right
    simpa using Q.mem_of_dvd (sub_dvd_pow_sub_pow (x^m) 1 t) hx
  have h' := lift_power (p := p) (by positivity) h
  rw [← pow_mul,mul_comm _ m,pow_mul x,pow_mul (x^m),pow_succ p,pow_mul (x^m)]
  simpa using (Q^(a*e+1)).mem_of_dvd (sub_dvd_pow_sub_pow (((x^m)^(p^a))^p) 1 u) h'
end SunPacket
end

/- Taylor -/
section
namespace SunPacket
open NumberField Polynomial SunNewton Finset
variable {L : Type} [Field L] [NumberField L] {p m a n e k : ℕ} [hp : Fact p.Prime]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {c : 𝓞 L}

lemma values (hm : ¬p ∣ m) (he : Q.ramificationIdx ℤ = e)
    (hN : n+1 = p^a*m ∨ n+2 = p^a*m) (hc : 1-c ∉ Q) (ht : c^m-1 ∈ Q^(a*e+1)) :
    Exact Q (c^(n+2)+(((n+1:ℕ):𝓞 L)-((n+2:ℕ):𝓞 L)*c)) (a*e) ∧
    ((n+2:ℕ):𝓞 L)*(c^(n+1)-1) ∈ Q^(a*e) := by
  have h0 := over_ne p Q
  have hb := ((ram_exact (p := p) Q).pow h0 a).mul
    (unit (mt (under_nat (p := p) Q).mp hm)) h0
  rw [he,add_zero,← Nat.cast_pow,← Nat.cast_mul] at hb
  have h := hb.mul (unit hc) h0
  rw [add_zero] at h
  have hd : c^(p^a*m)-1 ∈ Q^(a*e+1) := by
    rw [mul_comm (p^a),pow_mul]
    simpa using (Q^(a*e+1)).mem_of_dvd (sub_dvd_pow_sub_pow (c^m) 1 (p^a)) ht
  rcases hN with hn|hn <;> rw [← hn] at h hd hb
  · refine ⟨?_,Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Nat.le_succ _) hd)⟩
    convert h.add_hi (Ideal.mul_mem_left _ c hd) using 1
    rw [pow_succ c (n+1)]
    push_cast
    ring
  refine ⟨?_,Ideal.mul_mem_right _ _ hb.1⟩
  convert h.add_hi hd using 1
  push_cast
  ring

def aug {A R : Type} [One R] (x : A → R) : Option (Option A) → R
  | some (some i) => x i
  | _ => 1
variable {A R : Type} [Fintype A] [CommRing R] [IsDomain R]

lemma taylor (hd : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R))
    (c : R) :
    ∏ i, (X+C (c-aug x i)) =
    (X+C c)^(n+2)+(C ((n+1:ℕ):R)-C ((n+2:ℕ):R)*(X+C c)) := by
  have h := congrArg (fun f : R[X] => f.comp (X + C c)) (SunResidue.sparse_factor hd x hx hu hr)
  simp only [mul_comp,Polynomial.prod_comp,sub_comp,X_comp,C_comp,one_comp,pow_comp,add_comp] at h
  rw [← h,Fintype.prod_option,Fintype.prod_option]
  simp only [aug,map_sub,map_one,← add_sub_assoc]
  ring

lemma coeffs (hc : c ∉ Q) (he : Q.ramificationIdx ℤ = e)
    (h : ((n+2:ℕ):𝓞 L)*(c^(n+1)-1) ∈ Q^(a*e)) :
    let f : (𝓞 L)[X] := (X+C c)^(n+2)+(C ((n+1:ℕ):𝓞 L)-C ((n+2:ℕ):𝓞 L)*(X+C c))
    f.coeff 1 ∈ Q^(a*e) ∧ ∀ k, 2 ≤ k → k ≤ n+2 →
      Exact Q (f.coeff k) (((n+2).choose k).factorization p*e) := by
  dsimp only
  constructor
  · rw [coeff_add,coeff_X_add_C_pow,coeff_sub,coeff_C,coeff_C_mul,coeff_add,coeff_X,coeff_C]
    simp only [Nat.choose_one_right,if_true,if_neg (by decide : (1:ℕ) ≠ 0),add_zero,mul_one,
      show n+2-1=n+1 by omega]
    convert h using 1
    ring
  intro k hk hk'
  rw [coeff_add,coeff_X_add_C_pow,coeff_sub,coeff_C,coeff_C_mul,coeff_add,coeff_X,coeff_C]
  simp only [if_neg (by omega : k ≠ 0),if_neg (by omega : 1 ≠ k),add_zero,mul_zero,sub_zero]
  have h0 := over_ne p Q
  have ht := ((unit hc).pow h0 (n+2-k)).mul
    (nat_exact (p := p) Q (Nat.choose_pos hk').ne') h0
  rwa [mul_zero,zero_add,he] at ht
end SunPacket
end

/- Shells -/
section
namespace SunPacket
open NumberField Polynomial SunNewton Finset
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {p m a n e k : ℕ} [hp : Fact p.Prime]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {c : 𝓞 L} {A : Type} [Fintype A]

def near (b e : ℕ) (v : A → ℕ) := univ.filter (fun i => e ≤ b*v i)

set_option maxHeartbeats 1300000 in
lemma shells (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hm : ¬p ∣ m) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : Q.ramificationIdx ℤ = e) (h0e : 0 < e)
    (hN : n+1 = p^a*m ∨ n+2 = p^a*m) (hc : 1-c ∉ Q) (hc0 : c ∉ Q)
    (ht : c^m-1 ∈ Q^(a*e+1)) :
    ∃ v : A → ℕ, (∀ i, Exact Q (c-x i) (v i)) ∧ (∑ i, v i) = a*e ∧
      ∀ j < a, 0 < j ∨ 2 < p ∨ j+1 = a →
      (near (span p j) e v).card = p^(j+1) ∧
      ∑ i ∈ near (span p j) e v, v i = (j+1)*e := by
  obtain ⟨hval,hl⟩ := values hm he hN hc ht
  let d := fun i => c-aug x i
  let w := fun i => ord Q (d i)
  have hh : Exact Q (∏ i, d i) (a*e) := by
    have h := congrArg (eval (0:𝓞 L)) (taylor hd x hx hu hr c)
    simp only [eval_prod,eval_add,eval_X,eval_C,zero_add,eval_pow,eval_mul,eval_sub] at h
    unfold d
    rw [h]
    exact hval
  have hw (i) : Exact Q (d i) (w i) := by
    apply exact_ord
    intro hz
    exact hh.2 (by rw [prod_eq_zero (mem_univ i) hz]; exact Ideal.zero_mem _)
  have h0 := over_ne p Q
  have hsum := (exact_prod h0 d w hw univ).unique hh
  have h1 : c-1 ∉ Q := fun h => hc (by simpa using Q.neg_mem h)
  let v := fun i => ord Q (c-x i)
  have hsum' : (∑ i, v i) = a*e := by
    rw [Fintype.sum_option,Fintype.sum_option] at hsum
    simpa only [w,d,aug,(unit h1).eq,zero_add] using hsum
  refine ⟨v,fun i => hw (some (some i)),hsum',?_⟩
  intro j hj hj'
  have hp' := hp.out
  have hc' : Fintype.card (Option (Option A)) = n+2 := by simp [hd]
  have hl' := coeffs (p := p) hc0 he hl
  have hlo : ∀ k ≤ n+2, ∀ t, Exact Q ((∏ i, (X+C (d i))).coeff k) t →
      (k ≤ 1 → a*e ≤ t) ∧ (2 ≤ k → ((n+2).choose k).factorization p*e ≤ t) := by
    intro k hk t hg
    constructor
    · intro hk'
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk' with rfl|rfl
      · rw [coeff_zero_eq_eval_zero,eval_prod] at hg
        simp only [eval_add,eval_X,eval_C,zero_add] at hg
        exact (hh.unique hg).le
      unfold d at hg
      rw [taylor hd x hx hu hr] at hg
      exact le_of_not_gt fun h => hg.2 (Ideal.pow_le_pow_right h hl'.1)
    intro hk'
    unfold d at hg
    rw [taylor hd x hx hu hr] at hg
    exact ((hl'.2 k hk' hk).unique hg).le
  have hm2 : 2 ≤ n+2 := by omega
  have hj'' : j+1 ≤ ((n+2)*(n+2-1)).factorization p := ha.symm ▸ hj
  have hv : Exact Q ((∏ i, (X+C (d i))).coeff (p^(j+1))) ((a-(j+1))*e) := by
    unfold d
    rw [taylor hd x hx hu hr]
    have h := choose_node hp' (by omega : 1 ≤ j+1) hm2 (split_pow hp' hm2 hj'')
    rw [ha] at h
    rw [show a-(j+1) = ((n+2).choose (p^(j+1))).factorization p by omega]
    exact hl'.2 _ (hp'.two_le.trans (Nat.le_self_pow (by omega) _)) (split_bound hp' hm2 hj'')
  let S := near (span p j) e w
  obtain ⟨hcard,hs⟩ := threshold h0 h0e hc' hp' hm2 ha hj hj' d w hw hlo hv Sᶜ
    (by simp [S,near])
  have hcard : S.card = p^(j+1) := by
    convert hcard using 2
    ext i; simp

  have hsub := sum_add_sum_compl S w
  rw [hsum,hs,Nat.sub_mul] at hsub
  have hh' : (∑ i ∈ S, w i) = (j+1)*e := by
    have : (j+1)*e ≤ a*e := Nat.mul_le_mul_right e hj
    omega
  have hEq : S = (near (span p j) e v).image (fun i => some (some i)) := by
    have hmem (k) : k ∈ S ↔ e ≤ span p j*w k := (mem_filter.trans (and_iff_right (mem_univ k)))
    ext i
    rcases i with _|(_|i) <;> simp [hmem,near,w,d,aug,v,(unit h1).eq,h0e.not_ge]
  have hi : Function.Injective (fun i : A => some (some i)) := by simp [Function.Injective]
  rw [hEq,card_image_of_injective _ hi] at hcard
  rw [hEq,sum_image hi.injOn] at hh'
  exact ⟨hcard,hh'⟩
end SunPacket
end

/- RingCount -/
section
namespace SunPacket
open Finset
open scoped Classical
variable {A : Type} [Fintype A] {p b e a : ℕ} {v : A → ℕ}

omit [Fintype A] in
lemma boundary {S T : Finset A} (ht : T ⊆ S)
    (h : ∀ i ∈ S, e ≤ b*v i)
    (heq : b*(∑ i ∈ S, v i) = b*(∑ i ∈ T, v i)+(S.card-T.card)*e) :
    ∀ i ∈ S \ T, b*v i = e := by
  have hsum := sum_sdiff ht (f := v)
  have hs : ∑ i ∈ S \ T, b*v i = ∑ _ ∈ S \ T, e := by
    rw [← mul_sum,sum_const,smul_eq_mul,card_sdiff_of_subset ht]
    rw [← hsum,mul_add] at heq
    omega
  intro i hi
  apply le_antisymm _ (h _ (mem_sdiff.mp hi).1)
  by_contra! hh
  exact (sum_lt_sum (fun j hj => h j (mem_sdiff.mp hj).1) ⟨i,hi,hh⟩).ne hs.symm

lemma inside {i : A} (hv : 0 < v i) (h : (∑ i, v i) = a*e)
    (hs : (∑ i ∈ near b e v, v i) = a*e) : i ∈ near b e v := by
  by_contra hi
  have hc := sum_add_sum_compl (near b e v) v
  have hl := single_le_sum (f := v) (fun j _ => Nat.zero_le _) (mem_compl.mpr hi)
  omega

lemma annulus (hp : 2 ≤ p) (ha : 0 < a) (_he : 0 < e)
    (h : (∑ i, v i) = a*e)
    (hs : ∀ j < a, 0 < j ∨ 2 < p ∨ j+1 = a →
      (near (span p j) e v).card = p^(j+1) ∧
      ∑ i ∈ near (span p j) e v, v i = (j+1)*e)
    (i : A) (hi : 0 < v i) :
    ∃ j < a, ∃ T : Finset A, let S := near (span p j) e v
      T ⊆ S ∧ i ∈ S \ T ∧ (∀ k ∈ S \ T, span p j*v k = e) ∧
      (∀ k ∈ T, v i < v k) ∧ T.card*(p-1) ≤ span p j ∧
      (T.Nonempty → 1 < a) ∧
      ((S \ T).card = span p j ∨ (p = 2 ∧ 1 < a ∧ 2*v i = e ∧ T = ∅)) := by
  have hex : ∃ j < a, (0 < j ∨ 2 < p ∨ j+1 = a) ∧ i ∈ near (span p j) e v := by
    refine ⟨a-1,by omega,by omega,inside hi h ?_⟩
    simpa only [Nat.sub_add_cancel ha] using (hs (a-1) (by omega) (by omega)).2
  let j := Nat.find hex
  obtain ⟨hj,hj',hij⟩ : j < a ∧ (0 < j ∨ 2 < p ∨ j+1 = a) ∧
      i ∈ near (span p j) e v := Nat.find_spec hex
  let S := near (span p j) e v
  have hS (k) (hk : k ∈ S) : e ≤ span p j*v k := (mem_filter.mp hk).2
  obtain ⟨hc,hw⟩ := hs j hj hj'
  change S.card = _ at hc
  change (∑ i ∈ S, v i) = _ at hw
  refine ⟨j,hj,?_⟩
  by_cases hbot : j = 0 ∨ (p = 2 ∧ j = 1)
  · have heq : span p j*(∑ k ∈ S, v k) = span p j*(∑ k ∈ (∅ : Finset A), v k) +
        (S.card-(∅ : Finset A).card)*e := by
      rw [hw,hc]
      rcases hbot with hh|⟨hp,hh⟩
      · simp [span,hh]
      · simp [span,hh,hp];ring
    have hB := boundary (empty_subset S) hS heq
    have hi' : i ∈ S \ ∅ := by simpa using hij
    refine ⟨∅,empty_subset S,hi',hB,by simp,by simp,by simp,?_⟩
    rcases hbot with hj|⟨hp,hj0⟩
    · left; simp [S,hj,span] at hc ⊢; exact hc
    right
    exact ⟨hp,by omega,by simpa [span,hp,hj0] using hB i hi',rfl⟩
  let T := near (span p (j-1)) e v
  have hj0 : 0 < j := by omega
  have hj1 : j-1+1 = j := by omega
  have hh := strict hp (show 0 < j-1 ∨ 2 < p by omega)
  rw [hj1] at hh
  obtain ⟨hc',hw'⟩ := hs (j-1) (by omega) (by omega)
  rw [hj1] at hc' hw'
  change T.card = _ at hc'
  change (∑ k ∈ T, v k) = _ at hw'
  have ht : T ⊆ S := fun k hk => mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hk).2
    (Nat.mul_le_mul_right (v k) hh.le)⟩
  have hi' : i ∈ S \ T := mem_sdiff.mpr ⟨hij,fun hk =>
    Nat.find_min hex (show j-1 < j by omega) ⟨by omega,by omega,hk⟩⟩
  have hsp : span p j = p^j*(p-1) := if_neg hj0.ne'
  have hcT : S.card-T.card = span p j := by
    rw [hc,hc',hsp,pow_succ,Nat.mul_sub,mul_one]
  have hB := boundary ht hS (by rw [hw,hw',hcT]; ring)
  refine ⟨T,ht,hi',hB,?_,by rw [hc',hsp],fun _ => by omega,Or.inl ?_⟩
  · intro k hk
    by_contra! hki
    exact (mem_sdiff.mp hi').2 (mem_filter.mpr ⟨mem_univ _,
      le_trans (mem_filter.mp hk).2 (Nat.mul_le_mul_left _ hki)⟩)
  rw [card_sdiff_of_subset ht,hcT]
end SunPacket
end

/- Acute -/
section
namespace SunPacket
open NumberField SunNewton Finset
variable {R : Type} [CommRing R] {P : Ideal R} {x y z : R} {b d : ℕ}

lemma reverse (h : Exact P (x-y) b) : Exact P (y-x) b := by
  exact ⟨by simpa using (P^b).neg_mem h.1,fun hh => h.2 (by simpa using (P^(b+1)).neg_mem hh)⟩

lemma diff (h : Exact P (z-x) b) (h' : Exact P (z-y) d) (hlt : b < d) :
    Exact P (x-y) b := by
  simpa using (reverse h).add_hi (h'.lower hlt)

lemma trans {P : Ideal R} (h : x-y ∈ P) (hy : y-z ∈ P) : x-z ∈ P := by
  simpa using P.add_mem h hy

lemma nmem {P : Ideal R} (h : x-y ∈ P) (hy : y ∉ P) : x ∉ P :=
  fun hx => hy (by simpa using P.sub_mem hx h)
variable {L : Type} [Field L] [NumberField L] {p m w : ℕ} [hp : Fact p.Prime]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {c r : 𝓞 L}

lemma coordinate (hm : ¬p ∣ m) (hc : c ∉ Q) (h : c^m-1 ∈ Q^(w+1)) (hb : b ≤ w)
    (hr : Exact Q (c-r) b) (hr' : 0 < b) : Exact Q (r^m-1) b := by
  have hs := unit (SunLayer.slope hm hc (hr.pos.mp hr'))
  have hd := hs.mul hr (over_ne p Q)
  rw [zero_add,geom_sum₂_mul] at hd
  simpa using (reverse hd).add_hi (Ideal.pow_le_pow_right (Nat.succ_le_succ hb) h)

omit [NumberField L] in
lemma unique_zero {n : ℕ} {s : 𝓞 L}
    (hr : r ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*r - ((n+1 : ℕ) : 𝓞 L))
    (hs : s ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*s - ((n+1 : ℕ) : 𝓞 L))
    (h : r ∈ Q) (h' : s ∈ Q) : r = s := by
  by_contra hne
  have hh : ∑ k ∈ range (n+2), r^k*s^(n+2-1-k) = (((n+1:ℕ):𝓞 L)+1) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [geom_sum₂_mul,hr,hs]; ring
  have hm : (((n+1:ℕ):𝓞 L)+1) ∈ Q := by
    rw [← hh]
    apply Ideal.sum_mem
    intro k hk
    by_cases h0 : k = 0
    · exact Ideal.mul_mem_left _ _ (Q.pow_mem_of_mem h' _ (by omega))
    exact Ideal.mul_mem_right _ _ (Q.pow_mem_of_mem h _ (by omega))
  have ht := Q.sub_mem (Ideal.mul_mem_right r _ hm) (Q.pow_mem_of_mem h (n+2) (by omega))
  rw [hr,sub_sub_cancel] at ht
  have h1 := Q.sub_mem hm ht
  rw [add_sub_cancel_left] at h1
  exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
end SunPacket
end

/- Orient -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset MulAction
open scoped Classical
variable {A L : Type} [Fintype A] [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p m e a b : ℕ} [hp : Fact p.Prime] [hqp : Q.LiesOver (Ideal.span {(p : ℤ)})]
    {i : A} {s T : Finset A} {x : A → 𝓞 L} {v : A → ℕ}

noncomputable def charge (Q : Ideal (𝓞 L)) (m : ℕ) (x : A → 𝓞 L) (i k : A) :=
  let u := ord Q (x i^m-1)
  let w := ord Q (x k^m-1)
  if w < u then 0 else if w = u then ord Q (x i-x k) else 2*ord Q (x i-x k)

include hp hqp in
lemma together (he : Q.ramificationIdx ℤ = e)
    (hg : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (hv : ∀ k, 0 < v k → Exact Q (x k^m-1) (v k))
    (hclass : ∀ k, x i-x k ∈ Q → 0 < v k)
    (hi : 0 < v i) (hb : b*v i = e) (hc : (univ.filter (fun k => v k = v i)).card ≤ b)
    (hs : Stable L s) (his : i ∈ s) : ∀ k, v k = v i → k ∈ s := by
  let I := Q.inertia Gal(L/ℚ)
  let B := (orbit I i).toFinset
  have hx (σ : Gal(L/ℚ)) (k : A) : x (σ • k)^m-1 = σ • (x k^m-1) := by
    rw [hg,smul_sub,smul_one,smul_pow']
  have hd : e ∣ (orbit I i).ncard * v i := by
    rw [← he]
    exact orbit_order p Q (fun k => x k^m-1) hx i (hv i hi)
  let S := univ.filter (fun k => v k = v i)
  have hsub : B ⊆ S := by
    intro k hk
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hk
    have h1 : x i-x (σ • i) ∈ Q := by
      change x i-x (σ.val • i) ∈ Q
      rw [hg]
      simpa using Q.neg_mem (σ.prop (x i))
    refine mem_filter.mpr ⟨mem_univ _,(hv _ (hclass _ h1)).unique ?_⟩
    rw [show x (σ • i)^m-1 = σ.val • (x i^m-1) from hx _ _]
    exact exact_smul σ (hv i hi)
  have hl := Nat.le_of_dvd (Nat.mul_pos ((Set.ncard_pos (Set.toFinite _)).mpr (show
      (orbit I i).Nonempty from ⟨i,mem_orbit_self i⟩)) hi) hd
  have hec : B.card = (orbit I i).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have heq : B = S := eq_of_subset_of_card_le hsub (hc.trans (by
    rw [hec]; exact Nat.le_of_mul_le_mul_right (hb.le.trans hl) hi))
  intro k hk
  have hk' : k ∈ B := heq.symm ▸ (show k ∈ S from mem_filter.mpr ⟨mem_univ _,hk⟩)
  obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hk'
  exact (hs σ.val i).mpr his

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] hp hQ [Q.LiesOver (Ideal.span {(p : ℤ)})] in
lemma ordinary {c : 𝓞 L} (hv : ∀ k, Exact Q (c-x k) (v k))
    (hf : ∀ k, 0 < v k → Exact Q (x k^m-1) (v k))
    (hi : 0 < v i) (hb : b*v i = e) (hs : ∀ k, v k = v i → k ∈ s)
    (ht : ∀ k, v i < v k → k ∈ T) (hc : T.card*(p-1) ≤ b) (ha : T.Nonempty → 1 < a) :
    (∑ k ∈ sᶜ, charge Q m x i k)*(p-1) ≤ 2*e ∧
    (a ≤ 1 → (∑ k ∈ sᶜ, charge Q m x i k) = 0) := by
  have hle : ∑ k ∈ sᶜ, charge Q m x i k ≤ ∑ _ ∈ T, 2*v i := by
    have h : ∀ k ∈ sᶜ, charge Q m x i k ≤ if k ∈ T then 2*v i else 0 := by
      intro k hk
      have hne : v k ≠ v i := mt (hs k) (mem_compl.mp hk)
      unfold charge
      dsimp only
      rw [(hf i hi).eq]
      rcases lt_or_gt_of_ne hne with hk'|hk'
      · rw [(reverse (diff (hv k) (hv i) hk')).eq]
        by_cases h0 : 0 < v k
        · rw [(hf k h0).eq,if_pos hk'];omega
        have hz : v k = 0 := by omega
        simp [hz]
      rw [(hf k (hi.trans hk')).eq,(diff (hv i) (hv k) hk').eq,if_pos (ht k hk'),
        if_neg hk'.not_gt,if_neg hne]
    refine (sum_le_sum h).trans ?_
    rw [← sum_filter]
    exact sum_le_sum_of_subset (fun k hk => (mem_filter.mp hk).2)
  rw [sum_const,smul_eq_mul] at hle
  constructor
  · apply (Nat.mul_le_mul_right _ hle).trans
    rw [show T.card*(2*v i)*(p-1) = 2*(T.card*(p-1)*v i) by ring,← hb]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
  intro h
  have hz := not_nonempty_iff_eq_empty.mp (mt ha h.not_gt)
  rw [hz,card_empty,zero_mul] at hle
  omega
end SunPacket
end

/- Central -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset MulAction
open scoped Classical
variable {A L : Type} [Fintype A] [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p m e a n : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {i : A} {s : Finset A}

lemma central (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hg : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hm : ¬p ∣ m) (ha : ((n+2)*(n+2-1)).factorization p = a) (ha0 : 0 < a)
    (he : Q.ramificationIdx ℤ = e) (he0 : 0 < e)
    (hs : Stable L s) (his : i ∈ s) (hi : 1-x i ∈ Q) :
    (∑ k ∈ sᶜ, charge Q m x i k)*(p-1) ≤ 2*e ∧
    (a ≤ 1 → (∑ k ∈ sᶜ, charge Q m x i k) = 0) := by
  let v := fun k => ord Q (1-x k)
  have hv (k) : Exact Q (1-x k) (v k) := exact_ord _ (sub_ne_zero.mpr (hu k).symm)
  have h1 : (1:𝓞 L) ∉ Q := fun h => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have hf (k) (hk : 0 < v k) : Exact Q (x k^m-1) (v k) :=
    coordinate hm h1 (w := v k) (by simp) le_rfl (hv k) hk
  have hp2 := hp.out.two_le
  have hpos := (hv i).pos.mpr hi
  have hr' (k) (hk : 0 < v k) := SunBinary.root_order ha0 he0 hp2 ha he (hr k) (hv k) hk
  obtain ⟨j,hj,hb⟩ := hr' i hpos
  have hc (r : ℕ) (hr' : r < a) : (near (width p r) e v).card + 2 = p^(r+1) := by
    have h := SunBinary.count_layers hp2 ha hd x hx hu hr hr' (near (width p r) e v)ᶜ
      (P := Q) (by simp [near,v,he])
    rw [card_compl,hd,Nat.sub_sub_self (hd ▸ card_le_univ _)] at h
    exact h
  let B := univ.filter (fun k => width p j*v k = e)
  have hB : B.card = width p j := SunBinary.level_count hp2 he0 v hr' hc hj
  have hsize : (univ.filter fun k => v k = v i).card ≤ width p j := by
    rw [← hB]
    apply card_le_card
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hk).2,hb]⟩
  have hall := together (p := p) he hg hf (fun k hk => (hv k).pos.mpr (trans hi hk))
    hpos hb hsize hs his
  let T := near (width p j) e v \ B
  have hsub : B ⊆ near (width p j) e v :=
    fun k hk => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.ge⟩
  have ht : T.card + width p j + 2 = p^(j+1) := by
    unfold T
    rw [card_sdiff_of_subset hsub]
    have := card_le_card hsub
    have := hc j hj
    omega
  refine ordinary (T := T) hv hf hpos hb hall ?_ ?_ ?_
  · intro k hk
    have ht : e < width p j*v k := by
      rw [← hb]
      exact Nat.mul_lt_mul_of_pos_left hk (Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at hb;omega))
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht.le⟩,
      fun h => ht.ne' (mem_filter.mp h).2⟩
  · by_cases hj0 : j = 0
    · simp [width,hj0] at ht
      rw [show T.card = 0 by omega,zero_mul];omega
    rw [width,if_neg hj0] at ht ⊢
    rw [pow_succ,Nat.mul_sub,mul_one] at ht
    exact Nat.mul_le_mul_right _ (by omega)
  intro h
  have := card_pos.mpr h
  by_contra! h'
  simp [width,show j = 0 by omega] at ht
  omega
end SunPacket
end

/- Quartet -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset MulAction
open scoped Classical
variable {A L : Type} [Fintype A] [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p m e a n : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {i : A} {s : Finset A}

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] in
lemma derivative_sum (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization p = a) (he : Q.ramificationIdx ℤ = e)
    (hi : x i ∉ Q) (hi' : 1-x i ∉ Q) :
    ∑ k ∈ univ.erase i, ord Q (x i-x k) = a*e := by
  have h0 := over_ne p Q
  have h := SunTower.exact_prod_on h0 (s := univ.erase i) (f := fun k => x i-x k)
    (g := fun k => ord Q (x i-x k)) (fun k hk =>
      exact_ord _ (sub_ne_zero.mpr (hx.ne (mem_erase.mp hk).1.symm)))
  have hh := ((unit hi).mul (reverse (unit hi')) h0).mul h h0
  rw [zero_add,zero_add,SunTower.identity hd x hx hu hr] at hh
  have ht := nat_exact (p := p) Q (show (n+2)*(n+1) ≠ 0 by positivity)
  rw [show n+2-1 = n+1 by omega] at ha
  rw [ha,he] at ht
  exact hh.unique ht

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] hQ in
lemma quartet {x : A → 𝓞 L} {v : A → ℕ} {c : 𝓞 L} {S : Finset A}
    (hv : ∀ k, Exact Q (c-x k) (v k))
    (hf : ∀ k, 0 < v k → Exact Q (x k^m-1) (v k))
    (hi : 0 < v i) (his : i ∈ s) (hiS : i ∈ S)
    (hS : ∀ k, k ∈ S ↔ v i ≤ v k) (hSame : ∀ k ∈ S, v k = v i)
    (hsum : (∑ k, v k) = a*e) (hin : (∑ k ∈ S, v k) = 2*e)
    (hd : ∑ k ∈ univ.erase i, ord Q (x i-x k) = a*e) :
    (∑ k ∈ sᶜ, charge Q m x i k) ≤ 2*e := by
  let D := fun k => ord Q (x i-x k)
  have hout (k) (hk : k ∉ S) : D k = v k ∧ charge Q m x i k = 0 := by
    have hk' := lt_of_not_ge (mt (hS k).mpr hk)
    have he := (reverse (diff (hv k) (hv i) hk')).eq
    refine ⟨he,?_⟩
    unfold charge
    dsimp only
    rw [he,(hf i hi).eq]
    by_cases h : 0 < v k
    · rw [(hf k h).eq,if_pos hk']
    simp [show v k = 0 by omega]
  have heq : (∑ k ∈ Sᶜ, D k) = ∑ k ∈ Sᶜ, v k := sum_congr rfl
    (fun k hk => (hout k (mem_compl.mp hk)).1)
  have hs := sum_add_sum_compl S v
  rw [hsum,hin,← heq] at hs
  have ht : Sᶜ ⊆ univ.erase i := fun k hk =>
    mem_erase.mpr ⟨fun h => mem_compl.mp hk (h.symm ▸ hiS),mem_univ _⟩
  have hh := sum_sdiff ht (f := D)
  have hle : (∑ k ∈ sᶜ, charge Q m x i k) ≤ ∑ k ∈ univ.erase i \ Sᶜ, D k := by
    rw [← sum_filter_of_ne (p := fun k => k ∈ S)
      (fun k _ hk => by_contra fun h => hk (hout k h).2)]
    apply le_trans _ (sum_le_sum_of_subset (show (sᶜ.filter fun k => k ∈ S) ⊆ univ.erase i \ Sᶜ from ?_))
    · apply sum_le_sum
      intro k hk
      have h := hSame k (mem_filter.mp hk).2
      simp [charge,D,(hf i hi).eq,(hf k (h.symm ▸ hi)).eq,h]
    intro k hk
    obtain ⟨h1,h2⟩ := mem_filter.mp hk
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => mem_compl.mp h1 (h.symm ▸ his),
      mem_univ _⟩,fun h => mem_compl.mp h h2⟩
  change (∑ k ∈ univ.erase i, D k) = _ at hd
  omega
end SunPacket
end

/- Peripheral -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset MulAction
open scoped Classical
variable {A L : Type} [Fintype A] [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p m e a n : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {i : A} {s : Finset A}

set_option maxHeartbeats 1400000 in
lemma peripheral (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hg : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hm : ¬p ∣ m) (ha : ((n+2)*(n+2-1)).factorization p = a) (ha0 : 0 < a)
    (he : Q.ramificationIdx ℤ = e) (he0 : 0 < e)
    (hs : Stable L s) (his : i ∈ s) (hN : n+1 = p^a*m ∨ n+2 = p^a*m) (hi : x i ∉ Q) (hi' : 1-x i ∉ Q) :
    (∑ k ∈ sᶜ, charge Q m x i k)*(p-1) ≤ 2*e ∧
    (a ≤ 1 → (∑ k ∈ sᶜ, charge Q m x i k) = 0) := by
  have hh := SunFull.high_value hN (hr i) hi
  rw [he] at hh
  obtain ⟨c,hci,ht⟩ := lift_center hm ha0 he0 hh
  have hc : c ∉ Q := nmem hci hi
  have hc1 : 1-c ∉ Q := fun h => hi' (trans h hci)
  obtain ⟨v,hv,hsum,hcount⟩ := shells hd x hx hu hr hm ha he he0 hN hc1 hc ht
  have hf (k) (hk : 0 < v k) : Exact Q (x k^m-1) (v k) :=
    coordinate hm hc ht ((single_le_sum (f := v) (fun k _ => Nat.zero_le _) (mem_univ k)).trans_eq
      hsum) (hv k) hk
  have hpos := (hv i).pos.mpr hci
  obtain ⟨j,hj,T,hsub,hij,hb,hT,hcT,haT,hdich⟩ := annulus hp.out.two_le ha0 he0 hsum hcount i hpos
  let S := near (span p j) e v
  have heq := hb i hij
  have hsp := span_pos hp.out.two_le j
  have hS (k) : k ∈ S ↔ v i ≤ v k := by
    simp only [S,near,mem_filter,mem_univ,true_and]
    rw [← heq, Nat.mul_le_mul_left_iff hsp]
  rcases hdich with hsiz | ⟨hp2,ha2,h2,hT0⟩
  · have hsize : (univ.filter (fun k => v k = v i)).card ≤ span p j := by
      rw [← hsiz]
      apply card_le_card
      intro k hk
      have hk' := (mem_filter.mp hk).2
      exact mem_sdiff.mpr ⟨(hS k).mpr hk'.ge,fun h => (hT k h).ne hk'.symm⟩
    have hall := together (p := p) he hg hf (fun k hk => (hv k).pos.mpr (trans hci hk))
      hpos heq hsize hs his
    refine ordinary hv hf hpos heq hall ?_ hcT haT
    intro k hk
    by_contra h
    have h' := hb k (mem_sdiff.mpr ⟨(hS k).mpr hk.le,h⟩)
    exact (Nat.mul_lt_mul_of_pos_left hk hsp).ne (heq.trans h'.symm)
  have hss : S = near (span p 1) e v := by
    have he' : span p j = span p 1 := by
      rw [show span p 1 = 2 by simp [span,hp2]]
      exact Nat.eq_of_mul_eq_mul_right hpos (heq.trans h2.symm)
    unfold S
    rw [he']
  have hin : ∑ k ∈ S, v k = 2*e := by
    rw [hss]
    exact (hcount 1 ha2 (by omega)).2
  have hsame (k) (hk : k ∈ S) : v k = v i :=
    Nat.eq_of_mul_eq_mul_left hsp ((hb k (mem_sdiff.mpr ⟨hk,by rw [hT0];simp⟩)).trans heq.symm)
  have hq := quartet hv hf hpos his (mem_sdiff.mp hij).1 hS hsame hsum hin
    (derivative_sum hd x hx hu hr ha he hi hi')
  exact ⟨by simpa [hp2] using hq,fun h => (ha2.not_ge h).elim⟩
end SunPacket
end

/- SumCut -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset MulAction
open scoped Classical
variable {A L : Type} [Fintype A] [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p m e a n : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {i : A} {s : Finset A}

lemma row (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hg : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hm : ¬p ∣ m) (ha : ((n+2)*(n+2-1)).factorization p = a) (ha0 : 0 < a)
    (he : Q.ramificationIdx ℤ = e) (he0 : 0 < e)
    (hs : Stable L s) (his : i ∈ s) (hN : n+1 = p^a*m ∨ n+2 = p^a*m) :
    (∑ k ∈ sᶜ, charge Q m x i k)*(p-1) ≤ 2*e ∧
    (a ≤ 1 → (∑ k ∈ sᶜ, charge Q m x i k) = 0) := by
  by_cases hi : x i ∈ Q
  · have hz : ∑ k ∈ sᶜ, charge Q m x i k = 0 := by
      apply sum_eq_zero
      intro k hk
      have h : x i-x k ∉ Q := by
        intro h
        have h' : x k ∈ Q := by simpa using Q.sub_mem hi h
        exact mem_compl.mp hk ((hx (unique_zero (hr i) (hr k) hi h')) ▸ his)
      simp [charge,(unit h).eq]
    simp [hz]
  by_cases hi' : 1-x i ∈ Q
  · exact central hd x hx hu hg hr hm ha ha0 he he0 hs his hi'
  exact peripheral hd x hx hu hg hr hm ha ha0 he he0 hs his hN hi hi'

omit [Fintype A] [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] hQ hp in
lemma pair {x : A → 𝓞 L} (hx : Function.Injective x) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (m : ℕ) (i k : A) (h : i ≠ k) :
    charge Q m x i k + charge Q m x k i = 2*ord Q (x i-x k) := by
  have hh := exact_ord Q (sub_ne_zero.mpr (hx.ne h))
  unfold charge
  dsimp only
  rw [(reverse hh).eq]
  split_ifs <;> omega

lemma sum_cut (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hg : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hm : ¬p ∣ m) (ha : ((n+2)*(n+2-1)).factorization p = a) (ha0 : 0 < a)
    (he : Q.ramificationIdx ℤ = e) (he0 : 0 < e) (hs : Stable L s)
    (hN : n+1 = p^a*m ∨ n+2 = p^a*m) :
    let D := ∑ i ∈ s, ∑ k ∈ sᶜ, ord Q (x i-x k)
    D*(p-1) ≤ n*e ∧ (a ≤ 1 → D = 0) := by
  let f := charge Q m x
  let D := ∑ i ∈ s, ∑ k ∈ sᶜ, ord Q (x i-x k)
  let C := fun t : Finset A => ∑ i ∈ t, ∑ k ∈ tᶜ, f i k
  have hC (t : Finset A) (ht : Stable L t) :
      C t*(p-1) ≤ t.card*(2*e) ∧ (a ≤ 1 → C t = 0) := by
    have h (i) (hi : i ∈ t) := row hd x hx hu hg hr hm ha ha0 he he0 ht hi hN
    unfold C
    constructor
    · rw [sum_mul,← smul_eq_mul,← sum_const]
      exact sum_le_sum (fun i hi => (h i hi).1)
    intro h'
    exact sum_eq_zero (fun i hi => (h i hi).2 h')
  have heq : C s + C sᶜ = 2*D := by
    unfold C D
    rw [compl_compl, sum_comm (s := sᶜ),← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl (fun k hk => pair hx Q m i k (fun h => mem_compl.mp hk (h ▸ hi)))
  obtain ⟨h1,h1'⟩ := hC s hs
  obtain ⟨h2,h2'⟩ := hC sᶜ hs.compl
  constructor
  · have h := Nat.add_le_add h1 h2
    rw [← add_mul,heq,← add_mul,card_add_card_compl,hd] at h
    change D * _ ≤ _
    nlinarith
  intro h
  rw [h1' h,h2' h] at heq
  change D = 0
  omega
end SunPacket
end

/- Complete -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset
open scoped Classical

lemma decompose {p a n : ℕ} (hp : p.Prime) (ha : ((n+2)*(n+2-1)).factorization p = a) :
    ∃ m, ¬p ∣ m ∧ (n+1 = p^a*m ∨ n+2 = p^a*m) := by
  have h : ∃ m, n+1 = p^a*m ∨ n+2 = p^a*m := by
    rcases split_pow hp (by omega : 2 ≤ n+2) ha.ge with ⟨m,hm⟩|⟨m,hm⟩
    · exact ⟨m,Or.inr hm⟩
    exact ⟨m,Or.inl (by omega)⟩
  obtain ⟨m,hm⟩ := h
  refine ⟨m,?_,hm⟩
  intro h
  have ht : p^(a+1) ∣ (n+2)*(n+2-1) := by
    rw [pow_succ,show n+2-1=n+1 by omega]
    have hd := mul_dvd_mul_left (p^a) h
    rcases hm with hh|hh
    · exact dvd_mul_of_dvd_right (hh.symm ▸ hd) _
    exact dvd_mul_of_dvd_left (hh.symm ▸ hd) _
  have h' := (hp.pow_dvd_iff_le_factorization (by exact Nat.mul_ne_zero (by omega) (by omega))).mp ht
  omega
variable {A L : Type} [Fintype A] [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]

lemma exact_cut {x : A → 𝓞 L} (hx : Function.Injective x) (s : Finset A)
    {z : ℤ} (hz : cross x s = (z:𝓞 L)) (hz0 : z.natAbs ≠ 0) :
    Exact Q (cross x s) (z.natAbs.factorization p*Q.ramificationIdx ℤ) ∧
    (∑ i ∈ s, ∑ k ∈ sᶜ, ord Q (x i-x k)) = z.natAbs.factorization p*Q.ramificationIdx ℤ := by
  have hh : Exact Q (cross x s) (z.natAbs.factorization p*Q.ramificationIdx ℤ) := by
    have hn := nat_exact (p := p) Q hz0
    rw [hz]
    rcases Int.natAbs_eq z with h|h
    · exact (show (z:𝓞 L) = (z.natAbs:𝓞 L) by simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun t : ℤ => (t:𝓞 L)) h).symm ▸ hn
    have h' : (z:𝓞 L) = -(z.natAbs:𝓞 L) := by simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun t : ℤ => (t:𝓞 L)) h
    rw [h']
    exact ⟨(Q^_).neg_mem hn.1,fun ht => hn.2 (by simpa using (Q^_).neg_mem ht)⟩
  refine ⟨hh,Exact.unique ?_ hh⟩
  have h0 := over_ne p Q
  apply SunTower.exact_prod_on h0
  intro i hi
  apply SunTower.exact_prod_on h0
  intro k hk
  exact exact_ord Q (sub_ne_zero.mpr (hx.ne (fun h => mem_compl.mp hk (h ▸ hi))))

set_option maxHeartbeats 1500000 in
theorem local_estimate : Local := by
  intro n I L _ _ _ _ _ hd x hx hu hg hr s hs z hz p hp
  obtain ⟨hp,hpz,hz0⟩ := Nat.mem_primeFactors.mp hp
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let a := ((n+2)*(n+2-1)).factorization p
  let e := Q.ramificationIdx ℤ
  have he0 : 0 < e := Q.ramificationIdx_pos ℤ
  have hv : 0 < z.natAbs.factorization p := (hp.pow_dvd_iff_le_factorization hz0).mp
    (by simpa using hpz : p^1 ∣ z.natAbs)
  obtain ⟨hQz,hD⟩ := exact_cut (p := p) (Q := Q) hx s hz hz0
  have hpos := Nat.mul_pos hv he0
  have ha0 : 0 < a := by
    obtain ⟨i,hi,hh⟩ := Ideal.IsPrime.prod_mem_iff.mp (show (∏ i ∈ s, ∏ k ∈ sᶜ, (x i-x k)) ∈ Q from
      hQz.pos.mp hpos)
    obtain ⟨k,hk,hik⟩ := Ideal.IsPrime.prod_mem_iff.mp hh
    have hne : k ≠ i := fun h => mem_compl.mp hk (h.symm ▸ hi)
    have hm : (((n+2)*(n+1):ℕ):𝓞 L) ∈ Q := by
      rw [← SunTower.identity hd x hx hu hr i]
      apply Ideal.mul_mem_left
      exact Ideal.IsPrime.prod_mem_iff.mpr ⟨k,mem_erase.mpr ⟨hne,mem_univ _⟩,hik⟩
    have hp' := (under_nat (p := p) Q).mp hm
    apply (hp.pow_dvd_iff_le_factorization (by exact Nat.mul_ne_zero (by omega) (by omega))).mp
    simpa using hp'
  obtain ⟨m,hm,hN⟩ := decompose (n := n) hp (a := a) rfl
  obtain ⟨hcut,hzero⟩ := sum_cut hd x hx hu hg hr hm (a := a) rfl ha0 (Q := Q) rfl he0 hs hN
  rw [hD,mul_right_comm] at hcut
  rw [hD] at hzero
  have ha : 2 ≤ a := by_contradiction fun h => hpos.ne' (hzero (by omega))
  rw [mul_comm (n+1)]
  exact ⟨(hp.pow_dvd_iff_le_factorization (by positivity)).mpr ha,
    (Nat.le_of_mul_le_mul_right hcut he0).trans (Nat.le_succ n)⟩
end SunPacket
end

/- Filter -/
section
namespace SunGap
open Polynomial OeisA217785

def pm (a e u : ℕ) : Bool := a^e%u == 1 || a^e%u == u-1

lemma pm_of {a e u : ℕ} (hu : 1 < u)
    (h : (a:ZMod u)^e = 1 ∨ (a:ZMod u)^e = (-1)^e) : pm a e u = true := by
  let : Fact (1 < u) := ⟨hu⟩
  have h' : (a:ZMod u)^e = 1 ∨ (a:ZMod u)^e = -1 := by
    rcases h with h|h
    · exact Or.inl h
    rcases Nat.even_or_odd e with he|he
    · exact Or.inl (h.trans he.neg_one_pow)
    exact Or.inr (h.trans he.neg_one_pow)
  simp only [pm,Bool.or_eq_true,beq_iff_eq]
  rw [← ZMod.val_natCast, Nat.cast_pow]
  rcases h' with h|h
  · exact Or.inl (h ▸ ZMod.val_one u)
  right
  rw [h]
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  exact ZMod.val_neg_one v

def valid (a b : ℕ) : Bool :=
  pm a (a*b) b && pm b (a*b) a && pm a (a*b+1) (a*b+1) && pm b (a*b+1) (a*b+1)
    && decide (40 * (rad b * rad (a*b+1)) ≤ (15*a+132)*a)

def casesFrom (lo count : ℕ) : List (ℕ × ℕ) :=
  (List.range' lo count).flatMap fun a =>
    ((List.range' a (10000/a+1-a)).filter (valid a)).map (fun b => (a,b))

lemma found {A B : ℕ} (ha : 3 ≤ A) (hab : A ≤ B) (h : A*B ≤ 10000)
    (hv : valid A B = true) : (A,B) ∈ casesFrom 3 98 := by
  have hA := Nat.mul_le_mul_left A hab
  have hu : A ≤ 100 := by nlinarith
  have hd : B ≤ 10000/A := by rw [Nat.le_div_iff_mul_le (by omega),mul_comm];exact h
  apply List.mem_flatMap.mpr
  exact ⟨A,List.mem_range'.mpr ⟨A-3,by omega,by omega⟩,List.mem_map.mpr ⟨B,List.mem_filter.mpr
    ⟨List.mem_range'.mpr ⟨B-A,by omega,by omega⟩,hv⟩,rfl⟩⟩
end SunGap
end

/- Census -/
section
namespace SunGap

lemma append_cases (s m n : ℕ) :
    casesFrom s (m+n) = casesFrom s m ++ casesFrom (s+m) n := by
  unfold casesFrom
  rw [← List.range'_append_1,List.flatMap_append]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part0 : casesFrom 3 1 = [] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part1 : casesFrom 4 2 = [(5, 16)] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part2 : casesFrom 6 3 = [(7, 9)] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part3 : casesFrom 9 5 = [] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part4 : casesFrom 14 8 = [] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part5 : casesFrom 22 13 = [] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part6 : casesFrom 35 20 = [(41, 160)] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part7 : casesFrom 55 27 = [] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part8 : casesFrom 82 19 = [] := by decide +kernel

lemma census : casesFrom 3 98 = [(5,16),(7,9),(41,160)] := by
  rw [show 98 = 1+97 by decide,append_cases,part0,show 3+1 = 4 by decide]
  rw [show 97 = 2+95 by decide,append_cases,part1,show 4+2 = 6 by decide]
  rw [show 95 = 3+92 by decide,append_cases,part2,show 6+3 = 9 by decide]
  rw [show 92 = 5+87 by decide,append_cases,part3,show 9+5 = 14 by decide]
  rw [show 87 = 8+79 by decide,append_cases,part4,show 14+8 = 22 by decide]
  rw [show 79 = 13+66 by decide,append_cases,part5,show 22+13 = 35 by decide]
  rw [show 66 = 20+46 by decide,append_cases,part6,show 35+20 = 55 by decide]
  rw [show 46 = 27+19 by decide,append_cases,part7,show 55+27 = 82 by decide]
  rw [part8]
  rfl
end SunGap
end

/- Remaining -/
section
namespace SunGap
open Polynomial OeisA217785 SunResultantProof Real

lemma test_pair {n : ℕ} {a b : ℤ[X]} (hn : 1 ≤ n)
    (hab : polyS n = a*b) (ha : 0 < a.natDegree) (hb : 0 < b.natDegree) :
    3 ≤ a.leadingCoeff.natAbs ∧ a.leadingCoeff.natAbs * b.leadingCoeff.natAbs = n+1 ∧
      valid a.leadingCoeff.natAbs b.leadingCoeff.natAbs = true := by
  obtain ⟨ha',hb',hAB,hc,h⟩ := constraints n a b hab ha hb
  obtain ⟨hd,hpos,_,hl⟩ := SunTrace.necessary hn hab ha' hb' hAB hc
  let A := a.leadingCoeff.natAbs
  let B := b.leadingCoeff.natAbs
  have hr : ((rad B * rad (n+2) : ℕ) : ℝ) ≤ 3*A*log A :=
    le_trans (by exact_mod_cast Nat.le_of_dvd hpos hd) hl
  have h8 : log 8 < 2.1 := by
    rw [show (8:ℝ) = 2^3 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have ht : log A ≤ (A:ℝ)/8+1.1 := by
    have hp : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A from lt_of_lt_of_le (by decide) ha')
    linarith [tangent hp (by norm_num : (0:ℝ) < 8)]
  have hv : 40 * (rad B * rad (n+2)) ≤ (15*A+132)*A := by
    have hr' := hr.trans (mul_le_mul_of_nonneg_left ht (by positivity))
    have hl' : (40:ℝ)*(rad B* (rad (n+2):ℝ)) ≤ (15*A+132)*A := by
      push_cast at hr'
      linarith
    exact_mod_cast hl'
  have hc2 : (n+1).Coprime (n+2) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hdA : A ∣ n+1 := ⟨B,hAB.symm⟩
  have hdB : B ∣ n+1 := ⟨A,hAB.symm.trans (mul_comm ..)⟩
  refine ⟨ha',hAB,?_⟩
  unfold valid
  rw [hAB]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨pm_of (by omega) (h A (n+1) B (Or.inl rfl) (Or.inl rfl) hdB hc),
    pm_of (by omega) (h B (n+1) A (Or.inr rfl) (Or.inl rfl) hdA hc.symm)⟩,
    pm_of (by omega) (h A (n+2) (n+2) (Or.inl rfl) (Or.inr rfl) (dvd_refl _) (hc2.of_dvd_left hdA))⟩,
    pm_of (by omega) (h B (n+2) (n+2) (Or.inr rfl) (Or.inr rfl) (dvd_refl _) (hc2.of_dvd_left hdB))⟩,hv⟩

lemma small_data {n : ℕ} (hn : 1 ≤ n) (hle : n+1 ≤ 10000)
    (hi : ¬ Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    ∃ A B d e : ℕ, (A,B) ∈ casesFrom 3 98 ∧ A*B = n+1 ∧ d+e=n ∧
      (n+1)^d < A^(n+2) ∧ (n+1)^e < B^(n+2) ∧
      (∀ p : ℕ, p.Prime → (p ∣ n+1 ∨ p ∣ n+2) → ¬p ∣ A → p ∣ d ∨ p ∣ d+2) ∧
      (∀ p : ℕ, p.Prime → (p ∣ n+1 ∨ p ∣ n+2) → ¬p ∣ B → p ∣ e ∨ p ∣ e+2) := by
  obtain ⟨a,b,hab,ha,hdeg⟩ := SunShift.factor_pair hn hi
  obtain ⟨a,b,hab,ha,hb,hle'⟩ : ∃ a b : ℤ[X], polyS n = a*b ∧ 0 < a.natDegree ∧
      0 < b.natDegree ∧ a.leadingCoeff.natAbs ≤ b.leadingCoeff.natAbs := by
    rcases le_total a.leadingCoeff.natAbs b.leadingCoeff.natAbs with h|h
    · exact ⟨a,b,hab,ha,ha.trans_le hdeg,h⟩
    exact ⟨b,a,hab.trans (mul_comm ..),ha.trans_le hdeg,ha,h⟩
  obtain ⟨hA,hAB,ht⟩ := test_pair hn hab ha hb
  have hd := sunDegree n
  have h0 (u : ℤ[X]) (hu : 0 < u.natDegree) : u ≠ 0 := fun h => by simp [h] at hu
  rw [hab,natDegree_mul (h0 a ha) (h0 b hb)] at hd
  have ad : a ∣ polyS n := ⟨b,hab⟩
  have bd : b ∣ polyS n := ⟨a,hab.trans (mul_comm ..)⟩
  exact ⟨_,_,_,_,found hA hle' (hAB.trans_le hle) ht,hAB,hd,
    SunWindow.lower ad ha,SunWindow.lower bd hb,fun _ => SunWindow.residue ad,fun _ => SunWindow.residue bd⟩
end SunGap
end

/- FiniteGap -/
section
namespace SunGap
open Polynomial OeisA217785

lemma cap {n d A b : ℕ} (h : (n+1)^d < A^(n+2)) (hb : A^(n+2) ≤ (n+1)^b) : d < b :=
  lt_of_not_ge fun hd => h.not_ge (hb.trans (Nat.pow_le_pow_right (by omega) hd))

theorem small {n : ℕ} (hn : 1 ≤ n) (hle : n+1 ≤ 10000) :
    Irreducible ((polyS n).map (Int.castRingHom ℚ)) := by
  by_contra hi
  obtain ⟨A,B,d,e,h,hN,hd,hA,hB,ha,hb⟩ := small_data hn hle hi
  rw [census] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have : n = 79 := by omega
    rw [this] at hd hA hB ha hb
    have hd' := cap (b := 30) hA (by decide +kernel)
    have he' := cap (b := 52) hB (by decide +kernel)
    have h1 := ha 2 (by decide) (by decide) (by decide)
    have h2 := hb 5 (by decide) (by decide) (by decide)
    omega
  · have : n = 62 := by omega
    rw [this] at hd hA hB ha hb
    have hd' := cap (b := 31) hA (by decide +kernel)
    have he' := cap (b := 34) hB (by decide +kernel)
    have h1 := ha 2 (by decide) (by decide) (by decide)
    have h2 := hb 7 (by decide) (by decide) (by decide)
    omega
  have : n = 6559 := by omega
  rw [this] at hd hA hB ha hb
  have hd' := cap (b := 2773) hA (by decide +kernel)
  have he' := cap (b := 3789) hB (by decide +kernel)
  have h2 := hb 41 (by decide) (by decide) (by decide)
  omega

theorem irreducible {n : ℕ} (hn : 1 ≤ n) :
    Irreducible ((polyS n).map (Int.castRingHom ℚ)) := by
  rcases le_total (n+1) 10000 with h|h
  · exact small hn h
  exact exclude SunPacket.local_estimate h
end SunGap
end

/- SunAdditional -/
section
namespace SunMirror
open Polynomial OeisA217785 SunFamilies SunPower

theorem rational {n : ℕ} (hn : 1 ≤ n) :
    Irreducible ((polyS n).map (Int.castRingHom ℚ)) :=
  SunGap.irreducible hn
end SunMirror
namespace SunMirror
open SunDensity SunFamilies Polynomial OeisA217785 Finset
open scoped Classical
variable {n X u : ℕ}
end SunMirror
namespace SunMirror
open SunDensity Finset
end SunMirror
namespace SunMirror
open Polynomial OeisA217785 SunFamilies SunPower SunDensity
variable {n p m : ℕ}
end SunMirror
namespace SunMirror
open SunDensity SunFamilies Finset
open scoped Classical
variable {n p m X u v z : ℕ}
end SunMirror
namespace SunMirror
open SunDensity SunFamilies Finset
open scoped Classical
variable {n p m X u v z : ℕ}
end SunMirror
namespace SunMirror
open SunDensity SunFamilies Finset
open scoped Classical
variable {n p m X u v z : ℕ}
end SunMirror
namespace SunMirror
open Polynomial OeisA217785 SunFamilies SunPower SunDensity Finset
open scoped Classical
variable {n p X : ℕ}

theorem odd (ho : Odd n) : {q | Witness n q}.Infinite :=
  SunFull.odd_many ho (rational (by obtain ⟨a,ha⟩ := ho;omega))

theorem any_many (hp : p.Prime) (h3 : 3 < p) (hd : p ∣ n+2) (he : Nonexceptional n) :
    {q | Witness n q}.Infinite :=
  SunFull.conditional hp h3 hd (rational (by have := Nat.le_of_dvd (by omega : 0 < n+2) hd;omega)) he

lemma smooth (hn : 1 ≤ n) (hx : Nonexceptional n) (hh : ¬Good n) :
    ∃ a b : ℕ, 0 < a ∧ n+2 = 2^a*3^b := by
  let a := (n+2).factorization 2
  let m := (n+2)/2^a
  have hm : ¬2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (by omega : n+2 ≠ 0)
  have he : n+2 = 2^a*m := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have he' : 2 ∣ n+2 := by
    by_contra h
    have ho : Odd n := Nat.odd_iff.mpr (by omega)
    exact hh ⟨rational hn,odd ho⟩
  have ha : 0 < a := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : n+2 ≠ 0)).mp he'
  refine ⟨a,m.primeFactorsList.length,ha,?_⟩
  have h : m = 3^m.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by intro h;rw [h,mul_zero] at he;omega)
    intro q hq hd
    have := hq.two_le
    have hq2 : q ≠ 2 := by rintro rfl; contradiction
    by_contra h
    exact hh ⟨rational hn,any_many hq (by omega) (he ▸ dvd_mul_of_dvd_right hd _) hx⟩
  rw [he,← h]
end SunMirror
namespace SunMirror
open Polynomial OeisA217785 SunFamilies SunPower SunDensity Finset
open scoped Classical
variable {n X : ℕ}

theorem composite_many (hn : 1 ≤ n) (hc : ¬(n+1).Prime) (he : Nonexceptional n) :
    {q | Witness n q}.Infinite :=
  SunFull.composite hn hc (rational hn) he

theorem remaining (hn : 1 ≤ n) (hx : Nonexceptional n) (hh : ¬ {q | Witness n q}.Infinite) :
    Even n ∧ (n+1).Prime ∧ ∃ a b : ℕ, 0 < a ∧ n+2 = 2^a*3^b := by
  refine ⟨?_,?_,smooth hn hx (fun h => hh h.2)⟩
  · exact n.even_or_odd.resolve_right (fun ho => hh (odd ho))
  exact of_not_not (fun hc => hh (composite_many hn hc hx))
end SunMirror
namespace SunMirror
open SunFamilies SunJones Polynomial OeisA217785
end SunMirror
end

/- SunRemainder -/
section
namespace SunMirror
open Polynomial OeisA217785 SunFamilies
variable {n a b : ℕ}

theorem four_many (hn : 1 ≤ n) (h4 : 4 ∣ n) (hx : Nonexceptional n) :
    {q | Witness n q}.Infinite := by
  by_cases hp : (n+1).Prime
  · exact SunPair.prime_many hn h4 hp hx
  exact composite_many hn hp hx

theorem exponents (hp : (n+1).Prime) (ha : 2 ≤ a) (he : n+2 = 2^a*3^b) :
    (b = 0 ∧ a.Prime) ∨ (0 < b ∧ a.Coprime b) := by
  have h : (2^a*3^b-1).Prime := by rw [← he,show n+2-1=n+1 by omega];exact hp
  by_cases hb : b = 0
  · rw [hb,pow_zero,mul_one] at h
    exact Or.inl ⟨hb,(Nat.prime_of_pow_sub_one_prime (by omega) h).2⟩
  refine Or.inr ⟨by omega,?_⟩
  let d := a.gcd b
  change d = 1
  by_contra hd
  obtain ⟨i,hi⟩ := (show d ∣ a from Nat.gcd_dvd_left a b)
  obtain ⟨j,hj⟩ := (show d ∣ b from Nat.gcd_dvd_right a b)
  have h' : ((2^i*3^j)^d-1).Prime := by
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm i,mul_comm j,← hi,← hj];exact h
  have he' := (Nat.prime_of_pow_sub_one_prime hd h').1
  have hj' : j ≠ 0 := fun hz => hb (by rw [hj,hz,mul_zero])
  have h3 := Nat.le_self_pow hj' 3
  have hle := Nat.le_mul_of_pos_left (3^j) (by positivity : 0 < 2^i)
  omega

theorem sharp (hn : 1 ≤ n) (hx : Nonexceptional n) (h : ¬ {q | Witness n q}.Infinite) :
    n % 4 = 2 ∧ (n+1).Prime ∧ ∃ a b : ℕ, 2 ≤ a ∧ n+2 = 2^a*3^b ∧
      ((b = 0 ∧ a.Prime) ∨ (0 < b ∧ a.Coprime b)) := by
  obtain ⟨he,hp,a,b,ha,hab⟩ := remaining hn hx h
  have hd : ¬4 ∣ n := fun h4 => h (four_many hn h4 hx)
  have hv : n % 4 = 2 := by rw [even_iff_two_dvd] at he;omega
  have ha' : 2 ≤ a := by
    by_contra! h'
    rw [show a=1 by omega,pow_one] at hab
    have ho : Odd (3^b) := (by decide : Odd 3).pow
    obtain ⟨i,hi⟩ := ho
    omega
  exact ⟨hv,hp,a,b,ha',hab,exponents hp ha' hab⟩
end SunMirror
namespace SunMirror
open Polynomial OeisA217785 SunFamilies
variable {n a b : ℕ}

theorem two (h8 : n % 8 = 2) : {p | Witness n p}.Infinite :=
  SunQuart.infinite h8 (rational (by omega))

theorem last_family (hn : 1 ≤ n) (hx : Nonexceptional n) (h : ¬ {q | Witness n q}.Infinite) :
    n % 8 = 6 ∧ (n+1).Prime ∧ ∃ a b : ℕ, 3 ≤ a ∧ n+2 = 2^a*3^b ∧
      ((b = 0 ∧ a.Prime) ∨ (0 < b ∧ a.Coprime b)) := by
  obtain ⟨he,hp,a,b,ha,hab,hc⟩ := sharp hn hx h
  have h2 : n % 8 ≠ 2 := fun he' => h (two he')
  have ha' : 3 ≤ a := by
    by_contra! h'
    rw [show a=2 by omega] at hab
    have ho : Odd (3^b) := (by decide : Odd 3).pow
    obtain ⟨i,hi⟩ := ho
    omega
  exact ⟨by omega,hp,a,b,ha',hab,hc⟩

def LastCycles : Prop :=
  ∀ n a b : ℕ, 3 ≤ a → n+2 = 2^a*3^b → (n+1).Prime →
    ((b = 0 ∧ a.Prime) ∨ (0 < b ∧ a.Coprime b)) → Cycle n

theorem reduce_cycles (hc : LastCycles) (n : ℕ) (hn : 1 ≤ n) (hx : Nonexceptional n) :
    {p | Witness n p}.Infinite := by
  by_contra h
  obtain ⟨_,hp,a,b,ha,hab,hg⟩ := last_family hn hx h
  exact h (many hn (hc n a b ha hab hp hg))

theorem reduce (hc : LastCycles) (n : ℕ) (hn : 1 ≤ n) :
    (∀ p : ℕ, p.Prime → ¬ Irreducible ((polyS n).map (Int.castRingHom (ZMod p)))) ↔
      ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) :=
  SunPower.classify hn (reduce_cycles hc n hn)
end SunMirror
end

/- SunSupportRoot -/
section
namespace SunLinear
open OeisA217785 Polynomial

theorem conjecture_four (hs : Support) (n : ℕ) (hn : 1 ≤ n) :
    (∀ p : ℕ, p.Prime → ¬ Irreducible ((polyS n).map (Int.castRingHom (ZMod p)))) ↔
      ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) :=
  SunMirror.reduce (last hs) n hn
end SunLinear
end

/- Spiral -/
section
namespace SunSpiral
open SunNewton SunTower NumberField
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
  [Q.LiesOver (Ideal.span {(2:ℤ)})] {e w h : ℕ} {x y z : 𝓞 L}

lemma two (he : Q.ramificationIdx ℤ = e) : Exact Q 2 e := by
  have h := ram_exact (p := 2) Q
  rwa [he,Nat.cast_ofNat] at h

lemma extend (he : Q.ramificationIdx ℤ = e) (hw : w ≤ e)
    (hx : x-1 ∈ Q^w) : x^2-1 ∈ Q^(2*w) := by
  have hsq := Ideal.mul_mem_mul hx hx
  have ht := Ideal.mul_mem_mul ((two he).lower hw) hx
  rw [two_mul, pow_add]
  convert (Q^w * Q^w).add_mem hsq ht using 1
  ring

lemma exactly (he : Q.ramificationIdx ℤ = e) (hw : w < e)
    (hx : Exact Q (x-1) w) : Exact Q (x^2-1) (2*w) := by
  have h0 := over_ne 2 Q
  have h2 := (hx.pow h0 2).add_hi (((two he).mul hx h0).lower (by omega))
  rwa [show (x-1)^2+(2:𝓞 L)*(x-1) = x^2-1 by ring] at h2

lemma climb (he : Q.ramificationIdx ℤ = e) (hlo : 0 < w) (hx : Exact Q (x-1) w)
    (hle : 2^h*w ≤ e) : Exact Q (x^(2^h)-1) (2^h*w) := by
  induction h with
  | zero => simpa using hx
  | succ h ih =>
    rw [pow_succ',mul_assoc, mul_comm 2 (2^h),pow_mul] at *
    have ht : 0 < 2^h*w := by positivity
    exact exactly he (by omega) (ih (by omega))

lemma split (he : Q.ramificationIdx ℤ = e) (hy : y ∉ Q)
    (_hw : e ≤ w) (ht : x^2-y^2 ∈ Q^(e+w+1)) :
    x-y ∈ Q^(w+1) ∨ x+y ∈ Q^(w+1) := by
  by_contra! ht'
  obtain ⟨h1,h2⟩ := ht'
  have hx := exact_ord Q (show x-y ≠ 0 by intro hz;rw [hz] at h1;simp at h1)
  have hz := exact_ord Q (show x+y ≠ 0 by intro hz;rw [hz] at h2;simp at h2)
  have h0 := over_ne 2 Q
  have hs := hx.mul hz h0
  rw [mul_comm,← sq_sub_sq] at hs
  have hm : e+w+1 ≤ ord Q (x-y)+ord Q (x+y) := by
    by_contra! h
    exact hs.2 (Ideal.pow_le_pow_right h ht)
  have hi : ord Q (x-y) ≤ w := le_of_not_gt fun h => h1 (hx.lower h)
  have hj : ord Q (x+y) ≤ w := le_of_not_gt fun h => h2 (hz.lower h)
  have hu := (Q^(e+1)).sub_mem (hz.lower (by omega)) (hx.lower (by omega))
  rw [show x+y-(x-y)=2*y by ring] at hu
  exact ((two he).mul (unit hy) h0).2 hu

lemma digits (he : Q.ramificationIdx ℤ = e) (hpos : 0 < h)
    (hx : x ∉ Q) (hx' : x^(2^h)+1 ∈ Q^(h*e+1))
    (hy' : y^(2^(h+1))-1 ∈ Q^((h+1)*e+1)) :
    ∃ k : ℕ, y^2-(x^k)^2 ∈ Q^(e+1) := by
  have aux (j : ℕ) (hj : j ≤ h) (hj0 : 0 < j) :
      ∃ k : ℕ, y^(2^j)-(x^k)^(2^j) ∈ Q^(j*e+1) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [pow_succ 2 h,pow_mul y,add_mul,one_mul,add_comm (h*e)] at hy'
      rcases split he (show (1:𝓞 L) ∉ Q from
        fun hs => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hs))
        (Nat.le_mul_of_pos_left _ hpos) (by simpa using hy' : (y^(2^h))^2 - 1^2 ∈ _) with g|g
      · exact ⟨0,by simpa using g⟩
      refine ⟨1,?_⟩
      rw [pow_one]
      convert (Q^(h*e+1)).sub_mem g hx' using 1
      ring
    | of_succ j hj ih =>
      obtain ⟨k,hk⟩ := ih (by omega)
      rw [pow_succ 2 j,pow_mul y,pow_mul (x^k),add_mul,one_mul,add_comm (j*e)] at hk
      have hk0 : (x^k)^(2^j) ∉ Q := fun hs =>
        hx (hQ.isPrime.mem_of_pow_mem _ (hQ.isPrime.mem_of_pow_mem _ hs))
      rcases split he hk0 (Nat.le_mul_of_pos_left _ hj0) hk with g|g
      · exact ⟨k,g⟩
      refine ⟨k+2^(h-j),?_⟩
      rw [pow_add x,mul_pow,← pow_mul x (2^(h-j)),← pow_add 2,Nat.sub_add_cancel (by omega : j ≤ h)]
      have hu : x^(2^h)+1 ∈ Q^(j*e+1) :=
        Ideal.pow_le_pow_right (Nat.add_le_add_right (Nat.mul_le_mul_right e (by omega)) _) hx'
      convert (Q^(j*e+1)).sub_mem g (Ideal.mul_mem_left _ ((x^k)^(2^j)) hu) using 1
      ring
  simpa using aux 1 hpos (by decide)
end SunSpiral
end

/- Labels -/
section
namespace SunSpiral
open SunNewton SunTower NumberField Finset MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
  [Q.LiesOver (Ideal.span {(2:ℤ)})] {e n w h : ℕ} {x y : 𝓞 L}

lemma near (he : Q.ramificationIdx ℤ = e) (hn : n+2 = 2^(h+1))
    (hr : x^(n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L)) :
    x-1 ∈ Q ∧ x ∉ Q ∧ x^(2^(h+1))-1 ∈ Q^((h+1)*e+1) := by
  have H : x^(2^(h+1))-1 = (2:𝓞 L)^(h+1)*(x-1) := by
    have hcast : (((n+2:ℕ):𝓞 L)) = (2:𝓞 L)^(h+1) := by exact_mod_cast hn
    rw [← hn,hr,← hcast]
    push_cast
    ring
  have hm : x^(2^(h+1))-1 ∈ Q := by
    rw [H]
    apply Ideal.mul_mem_right
    exact Q.pow_mem_of_mem (by simpa using (under_nat (p := 2) Q).mpr (dvd_refl 2)) _ (by omega)
  have hx : x-1 ∈ Q := by
    let K := 𝓞 L ⧸ Q
    let f := Ideal.Quotient.mk Q
    let : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
      rw [← map_natCast f]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := 2) Q).mpr (dvd_refl _)))
    apply hQ.isPrime.mem_of_pow_mem (2^(h+1))
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh : f (x^(2^(h+1))-1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rw [map_sub,map_pow,map_one] at hh
    change f _ = _
    rw [map_pow,map_sub,map_one,sub_pow_char_pow,one_pow,hh]
  have hu : x ∉ Q := by
    intro hh
    have h1 := Q.sub_mem hh hx
    rw [sub_sub_cancel] at h1
    exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  refine ⟨hx,hu,?_⟩
  rw [H,pow_succ Q]
  exact Ideal.mul_mem_mul (((two he).pow (over_ne 2 Q) _).1) hx

lemma top (he : Q.ramificationIdx ℤ = e) (hh : 0 < h)
    (hw : 2^h*w = e) (hw0 : 0 < w) (hx : Exact Q (1-x) w)
    (hp : x^(2^(h+1))-1 ∈ Q^((h+1)*e+1)) :
    x^(2^h)+1 ∈ Q^(h*e+1) ∧
    orderOf (Ideal.Quotient.mk (Q^(e+1)) (x^2)) = 2^h := by
  have ht := climb he hw0 (flip hx) hw.le
  rw [hw] at ht
  have hE : 0 < e := by rw [← hw];positivity
  have hle := Nat.le_mul_of_pos_left e hh
  have h1 : (1:𝓞 L) ∉ Q := fun h => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have hplus : x^(2^h)+1 ∈ Q^(h*e+1) := by
    rw [pow_succ 2 h,pow_mul x,add_mul,one_mul,add_comm (h*e)] at hp
    exact (split he h1 hle (by simpa using hp : (x^(2^h))^2 - 1^2 ∈ _)).resolve_left
      (fun h' => ht.2 (Ideal.pow_le_pow_right (by omega) h'))
  refine ⟨hplus,?_⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  apply orderOf_eq_prime_pow
  · rw [← map_pow,← pow_mul,← pow_succ']
    intro hz
    exact ht.2 (Ideal.Quotient.eq.mp (hz.trans (map_one _).symm))
  rw [← map_pow,← pow_mul,← pow_succ']
  rw [← map_one (Ideal.Quotient.mk (Q^(e+1)))]
  exact Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right (by rw [Nat.succ_mul];omega) hp)

lemma lower (he : Q.ramificationIdx ℤ = e)
    (hw : e < 2^h*w) (hx : Exact Q (1-x) w) :
    x^(2^h)-1 ∈ Q^(e+1) := by
  have step (j : ℕ) : x^(2^j)-1 ∈ Q^(min (2^j*w) (e+1)) := by
    induction j with
    | zero => simp only [pow_zero,one_mul,pow_one]; exact (flip hx).lower (min_le_left _ _)
    | succ j ih =>
      rw [pow_succ 2 j,pow_mul x,mul_comm (2^j),mul_assoc]
      by_cases hm : 2^j*w ≤ e
      · rw [min_eq_left (by omega : 2^j*w ≤ e+1)] at ih
        exact Ideal.pow_le_pow_right (min_le_left _ _) (extend he hm ih)
      rw [min_eq_right (by omega : e+1 ≤ 2^j*w)] at ih
      rw [min_eq_right (by omega : e+1 ≤ 2*(2^j*w))]
      convert Ideal.mul_mem_left _ (x^(2^j)+1) ih using 1
      ring
  simpa only [min_eq_right (show e+1 ≤ 2^h*w by omega)] using step h
variable {A : Type} [Fintype A]

lemma fiber (he : Q.ramificationIdx ℤ = e)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = h+1)
    (i : A) (hi : Exact Q (1-x i) w) (hxi : ∀ k, x k ∉ Q)
    (hl : w < e) :
    (univ.filter fun k => Ideal.Quotient.mk (Q^(e+1)) ((x k)^2) =
      Ideal.Quotient.mk (Q^(e+1)) ((x i)^2)).card ≤ 2 := by
  obtain ⟨B,hB,hc',_,_,hout,_⟩ := SunQuart.ball hc x hx hu hr ha
    (by omega : 0 < h+1) he i hi (hxi i) (by simpa using hl)
  apply le_trans _ hc'.le
  apply card_le_card
  intro k hk
  by_contra hd
  have h1 := hout k hd
  norm_num at h1
  have ht := exact_ord Q (sub_ne_zero.mpr (hx.ne (show i ≠ k by rintro rfl;contradiction)))
  have hz := (two he).mul (unit (hxi k)) (over_ne 2 Q)
  have hh := ht.add_hi (hz.lower (by omega))
  rw [show x i-x k+2*x k = x i+x k by ring] at hh
  have hsq := hh.mul ht (over_ne 2 Q)
  rw [← sq_sub_sq] at hsq
  exact hsq.2 (Ideal.pow_le_pow_right (by omega : ord Q (x i-x k)+ord Q (x i-x k)+1 ≤ e+1) (Ideal.Quotient.eq.mp (mem_filter.mp hk).2.symm))
end SunSpiral
end

/- Det -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset Matrix MulAction SunNewton SunTower NumberField
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {Q : Ideal (𝓞 L)}
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})] {q e h w : ℕ}

lemma square {R : Type} [CommRing R] (r : Fin q → R) :
    (vandermonde r).det ^ 2 = (-1 : R)^(q * (q-1) / 2) *
      ∏ i, ∏ j ∈ ({i}ᶜ : Finset (Fin q)), (r i - r j) := by
  have hsum : ∑ i : Fin q, (Ioi i).card = q * (q-1) / 2 := by
    simp_rw [Fin.card_Ioi]
    rw [← Finset.sum_range (f := fun i => q - 1 - i), ← sum_range_id]
    exact sum_range_reflect (fun i => i) q
  rw [det_vandermonde, ← hsum, ← prod_pow_eq_pow_sum,
    ← prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j => r j - r i), ← prod_mul_distrib,
    ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_const, ← prod_mul_distrib, ← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  ring

set_option maxHeartbeats 800000 in
lemma odd_action (he : Q.ramificationIdx ℤ = e) (hpos : 0 < e)
    (hq : Even q) (hw : q*w = e)
    (r : Fin q → 𝓞 L)
    (π : Q.inertia Gal(L/ℚ) →* Perm (Fin q))
    (hπ : ∀ σ i, r (π σ i) = σ.val • r i)
    (hd : ∀ i, Exact Q (∏ j ∈ ({i}ᶜ : Finset (Fin q)), (r i - r j)) (h*e+w)) :
    ∃ σ, sign (π σ) ≠ 1 := by
  by_contra! hsign
  let V := vandermonde r
  have fixed (σ : Q.inertia Gal(L/ℚ)) : σ.val • V.det = V.det := by
    let F := MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val
    have hmat : V.map F = V.submatrix (π σ) id := by
      ext i j
      simp only [V,Matrix.map_apply,vandermonde_apply,submatrix_apply,id_eq,hπ,map_pow]
      rfl
    change F V.det = V.det
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    rw [hmat,det_permute,hsign]
    simp
  have h0 := over_ne 2 Q
  have hp := exact_prod h0 _ (fun _ => h*e+w) hd univ
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hp
  have hu : (-1:𝓞 L) ∉ Q := fun h' => (Ideal.IsPrime.ne_top (I := Q) inferInstance)
    ((Ideal.eq_top_iff_one _).mpr (by simpa using Q.neg_mem h'))
  have hs := ((unit hu).pow h0 (q*(q-1)/2)).mul hp h0
  rw [← square,mul_zero,zero_add] at hs
  have hn : V.det ≠ 0 := fun h' => hs.nz (by change V.det^2 = _;simp [h'])
  have hx := exact_ord Q hn
  have hdiv := fixed_dvd 2 Q fixed hx
  rw [he] at hdiv
  obtain ⟨b,hb⟩ := hdiv
  have heq := hs.unique (hx.pow h0 2)
  rw [mul_add,hw,hb] at heq
  obtain ⟨k,hk⟩ := hq
  have heq' : (q*h+1)*e = (2*b)*e := by
    rw [add_mul,one_mul,mul_assoc,heq]
    ring
  have ht := Nat.eq_of_mul_eq_mul_right hpos heq'
  rw [hk,add_mul] at ht
  omega
end SunSpiral
end

/- Pattern -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] {f : Perm A} {D d : ℕ}

lemma sizes (hD : D = 2^d) (hno : ∀ i, (f^D) i ≠ i) (hfour : f^(4*D) = 1)
    (g : Perm A) (hg : g ∈ f.cycleFactorsFinset) :
    g.support.card = 2*D ∨ g.support.card = 4*D := by
  have hcy := (mem_cycleFactorsFinset_iff.mp hg).1
  obtain ⟨i,hi⟩ := hcy.nonempty_support
  have hc := cycle_is_cycleOf hi hg
  have hd := (f.orderOf_cycleOf_dvd_orderOf i).trans (orderOf_dvd_of_pow_eq_one hfour)
  rw [← hc,hcy.orderOf,hD,show 4*2^d = 2^(d+2) by ring] at hd
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hl : d < k := by
    by_contra! h
    have hd' : orderOf g ∣ D := by rw [hcy.orderOf,he,hD];exact pow_dvd_pow _ h
    apply hno i
    rw [← cycleOf_pow_apply_self,← hc]
    obtain ⟨r,hr⟩ := hd'
    rw [hr,pow_mul,pow_orderOf_eq_one,one_pow,one_apply]
  rw [he,hD]
  rcases (by omega : k = d+1 ∨ k = d+2) with rfl|rfl
  · left;ring
  · right;ring

lemma pattern (hD : D = 2^d) (hc : Fintype.card A = 8*D) (hs : sign f ≠ 1)
    (hno : ∀ i, (f^D) i ≠ i) (hfour : f^(4*D) = 1) :
    f^(2*D) ≠ 1 ∧ (f^(2*D)).support.card ≤ 4*D := by
  have hpos : 0 < D := hD ▸ (by positivity : 0 < 2^d)
  have hfull : f.support = univ := eq_univ_of_forall fun i =>
    mem_support.mpr fun h => hno i (pow_apply_eq_self_of_apply_eq_self h D)
  have ht := sum_cycleType f
  rw [hfull,card_univ,hc] at ht
  have hsum : ∑ g ∈ f.cycleFactorsFinset, g.support.card = 8*D := ht
  have hf := sizes hD hno hfour
  let S := f.cycleFactorsFinset
  have hlo : 2 ≤ S.card := by
    have hle : 8*D ≤ ∑ _g ∈ S, 4*D := hsum ▸ sum_le_sum fun g hg =>
      (hf g hg).elim (fun he => by omega) le_of_eq
    rw [sum_const,smul_eq_mul] at hle
    by_contra! hh
    nlinarith
  have hhi : S.card ≤ 4 := by
    have hle : ∑ _g ∈ S, 2*D ≤ 8*D := hsum ▸ sum_le_sum fun g hg =>
      (hf g hg).elim (fun he => he.ge) (fun he => by omega)
    rw [sum_const,smul_eq_mul] at hle
    by_contra! hh
    nlinarith
  have hcard : S.card = 3 := by
    by_contra hh
    apply hs
    rw [sign_of_cycleType,ht,cycleType_def,Multiset.card_map]
    change (-1:ℤˣ)^(8*D+S.card) = 1
    exact Even.neg_one_pow (even_iff_two_dvd.mpr (by omega))
  obtain ⟨u,v,z,huv,huz,hvz,he⟩ := card_eq_three.mp hcard
  have hu := hf u (by change u ∈ S;rw [he];simp)
  have hv := hf v (by change v ∈ S;rw [he];simp)
  have hz := hf z (by change z ∈ S;rw [he];simp)
  change (∑ g ∈ S, g.support.card) = _ at hsum
  rw [he,sum_insert (by simp [huv,huz]),sum_insert (by simp [hvz]),sum_singleton] at hsum
  have hex : ∃ g ∈ S, g.support.card = 4*D ∧ ∀ t ∈ S, t ≠ g → t.support.card = 2*D := by
    rw [he]
    simp only [mem_insert,mem_singleton]
    rcases hu with hu|hu
    · rcases hv with hv|hv
      · refine ⟨z,by simp,by omega,?_⟩
        rintro t (rfl|rfl|rfl) hne <;> first | assumption | contradiction
      · refine ⟨v,by simp,hv,?_⟩
        rintro t (rfl|rfl|rfl) hne <;> first | assumption | contradiction | omega
    · refine ⟨u,by simp,hu,?_⟩
      rintro t (rfl|rfl|rfl) hne <;> first | contradiction | omega
  obtain ⟨g,hg,hg',hrest⟩ := hex
  have hcy := (mem_cycleFactorsFinset_iff.mp hg).1
  constructor
  · intro h
    have hd : orderOf g ∣ 2*D := by
      obtain ⟨x,hx⟩ := hcy.nonempty_support
      rw [cycle_is_cycleOf hx hg]
      exact (f.orderOf_cycleOf_dvd_orderOf x).trans (orderOf_dvd_of_pow_eq_one h)
    rw [hcy.orderOf,hg'] at hd
    have := Nat.le_of_dvd (by omega : 0 < 2*D) hd
    omega
  rw [← hg']
  apply card_le_card
  intro i hi
  have hfi := support_pow_le f _ hi
  have hmem := cycleOf_mem_cycleFactorsFinset_iff.mpr hfi
  by_cases heq : f.cycleOf i = g
  · rw [← heq,mem_support,cycleOf_apply_self]
    exact mem_support.mp hfi
  have hc' := hrest _ hmem heq
  have hord := (isCycle_cycleOf _ (mem_support.mp hfi)).orderOf.trans hc'
  apply False.elim
  apply mem_support.mp hi
  rw [← cycleOf_pow_apply_self,← hord,pow_orderOf_eq_one,one_apply]
end SunSpiral
end

/- Powers -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A B R I : Type} [Monoid R] [Group I] {u d q D : ℕ}

lemma power_lift (hu : Odd u) (d : ℕ) :
    ∃ t, u^(2^(d+1)) = 1+2^(d+3)*t := by
  induction d with
  | zero =>
    obtain ⟨k,rfl⟩ := hu
    rcases Nat.even_or_odd k with h|h
    · obtain ⟨m,rfl⟩ := h
      exact ⟨2*m^2+m,by ring⟩
    obtain ⟨m,rfl⟩ := h
    exact ⟨2*m^2+3*m+1,by ring⟩
  | succ d ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+2^(d+2)*t^2,?_⟩
    rw [pow_succ 2 (d+1),pow_mul,ht]
    ring

lemma five (d : ℕ) : ∃ t : ℕ, 5^(2^(d+1)) = 1+2^(d+3)*(2*t+1) := by
  induction d with
  | zero => exact ⟨1,rfl⟩
  | succ d ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+2^(d+1)*(2*t+1)^2,?_⟩
    rw [pow_succ 2 (d+1),pow_mul,ht]
    ring

lemma four_five {x : R} (ho : orderOf x = 2^(d+4)) : x^(5^(2^(d+1))) ≠ x := by
  intro he
  obtain ⟨k,hk⟩ := five d
  have ht : x^(2^(d+3)*(2*k+1)) = 1 := by
    have hp := pow_orderOf_eq_one x
    rw [ho] at hp
    rw [hk,pow_add,pow_one] at he
    have hne : 1 ≤ 2^(d+4) := Nat.succ_le_of_lt (by positivity)
    have hl := congrArg (fun z => x^(2^(d+4)-1)*z) he
    rwa [← mul_assoc,← pow_succ, Nat.sub_add_cancel hne,hp,one_mul] at hl
  have hd := orderOf_dvd_of_pow_eq_one ht
  rw [ho,pow_succ 2 (d+3),Nat.mul_dvd_mul_iff_left (by positivity)] at hd
  omega

lemma by_power {z : B → R} [MulAction I B] {σ : I} (hs : ∀ i, z (σ • i) = z i ^ u)
    (k : ℕ) (i : B) : z (σ^k • i) = z i ^ (u^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_smul,hs,ih,← pow_mul,pow_succ]

lemma close_power {x : R} (hu : Odd u) (hx : x^(2^(d+3)) = 1) :
    x^(u^(2^(d+1))) = x := by
  obtain ⟨t,ht⟩ := power_lift hu d
  rw [ht,pow_add,pow_mul,hx,one_pow,pow_one,mul_one]

lemma full_power {x : R} (hu : Odd u) (hx : x^(2^(d+4)) = 1) :
    x^(u^(2*2^(d+1))) = x := by
  rw [← pow_succ']
  exact close_power hu hx

lemma odd_mul {x : R} (hx : orderOf x = 2^(d+4)) (hu : orderOf (x^u) = 2^(d+4)) :
    Odd u := by
  rcases Nat.even_or_odd u with h|h
  · obtain ⟨k,rfl⟩ := h
    have ht : (x^(k+k))^(2^(d+3)) = 1 := by
      rw [← pow_mul,show (k+k)*2^(d+3) = 2^(d+4)*k by ring,pow_mul,← hx,pow_orderOf_eq_one,one_pow]
    have hd := orderOf_dvd_of_pow_eq_one ht
    rw [hu,Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)] at hd
    omega
  exact h

lemma five_exists [Fintype A] {r : A → R} {x : R}
    (hc : Fintype.card A = 2^(d+4)) (hord : orderOf x = 2^(d+4))
    (ho : ∀ i, orderOf (r i) = 2^(d+4))
    (hp : ∀ i, ∃ k : ℕ, r i = x^k)
    (hf : ∀ i, (univ.filter fun j => r j = r i).card ≤ 2) :
    ∃ i, r i = x^5 := by
  let T := (range (2^(d+3))).image fun k => x^(2*k+1)
  have hsub : univ.image r ⊆ T := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨k,hk⟩ := hp i
    obtain ⟨l,rfl⟩ := odd_mul hord (hk ▸ ho i)
    refine mem_image.mpr ⟨l % 2^(d+3),mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
    rw [hk]
    conv_rhs =>
      rw [← Nat.mod_add_div l (2^(d+3)),mul_add,← mul_assoc,← pow_succ',add_right_comm,
        pow_add,pow_mul,← hord,pow_orderOf_eq_one,one_pow,mul_one]
  have hb : (univ : Finset A).card ≤ 2 * (univ.image r).card := by
    apply card_le_mul_card_image_of_maps_to (f := r) (fun i hi => mem_image_of_mem _ hi)
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact hf i
  have hm : T.card ≤ 2^(d+3) := card_image_le.trans (card_range _).le
  rw [card_univ,hc,pow_succ 2 (d+3)] at hb
  have heq := eq_of_subset_of_card_le hsub (by omega)
  have ht : x^5 ∈ T := mem_image.mpr ⟨2,mem_range.mpr
    (lt_of_lt_of_le (by decide : 2 < 2^3) (Nat.pow_le_pow_right (by decide) (by omega))),rfl⟩
  rw [← heq] at ht
  obtain ⟨i,_,hi⟩ := mem_image.mp ht
  exact ⟨i,hi⟩
end SunSpiral
end

/- Action -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A B R I : Type} [Monoid R] [Group I] [MulAction I B]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {d : ℕ}

omit [Fintype B] [DecidableEq B] in
lemma choose_odd (π : I →* Perm A) (o : B) (z : B → R)
    (hodd : ∃ σ, sign (π σ) ≠ 1)
    (ho : orderOf (z o) = 2^(d+4))
    (h5 : ∃ σ : I, z (σ • o) = z o ^ 5)
    (hp : ∀ σ : I, ∃ u : ℕ, z (σ • o) = z o ^ u)
    (he : ∀ (σ : I) (u : ℕ), z (σ • o) = z o ^ u → ∀ i, z (σ • i) = z i ^ u) :
    ∃ σ : I, sign (π σ) ≠ 1 ∧ z (σ^(2^(d+1)) • o) ≠ z o := by
  obtain ⟨σ,hσ⟩ := hodd
  obtain ⟨τ,hτ⟩ := h5
  let D := 2^(d+1)
  have ht : z (τ^D • o) ≠ z o := by rw [by_power (he τ _ hτ)];exact four_five ho
  by_cases h : sign (π τ) = 1
  · by_cases hs : z (σ^D • o) = z o
    · refine ⟨τ*σ,by rwa [map_mul,map_mul,h,one_mul],?_⟩
      obtain ⟨u,hu⟩ := hp σ
      have hm (i : B) : z ((τ*σ) • i) = z i ^ (u*5) := by
        rw [mul_smul,he τ _ hτ,he σ _ hu,pow_mul]
      rw [by_power hm,mul_pow,pow_mul,← by_power (he σ _ hu)]
      change z (σ^D • o)^(5^D) ≠ z o
      rw [hs]
      exact four_five ho
    exact ⟨σ,hσ,hs⟩
  exact ⟨τ,h,ht⟩

omit [Monoid R] in
lemma twice {z : B → R} (hf : ∀ i, (univ.filter fun j => z j = z i).card ≤ 2)
    (τ : I) (i : B) (h : z (τ • i) = z i) (h' : z (τ • τ • i) = z i) :
    τ • τ • i = i := by
  by_cases hh : τ • i = i
  · rw [hh,hh]
  by_contra hn
  have hne : τ • τ • i ≠ τ • i := fun ht => hh (MulAction.injective τ ht)
  have ht : ({τ • τ • i,τ • i,i} : Finset B) ⊆ univ.filter fun j => z j = z i := by
    simp [insert_subset_iff,h,h']
  have hc := (card_le_card ht).trans (hf i)
  simp [hne,hn,hh] at hc

set_option maxHeartbeats 1200000 in
lemma isolate (π : I →* Perm A) (f : A → B) (hinj : Function.Injective f)
    (heq : ∀ σ i, f (π σ i) = σ • f i)
    (htr : ∀ i j, ∃ σ : I, σ • f i = f j)
    (ha : Fintype.card A = 2^(d+4))
    (hodd : ∃ σ, sign (π σ) ≠ 1)
    (o : A) (z : B → R)
    (ho : ∀ i, orderOf (z (f i)) = 2^(d+4))
    (hl : ∀ j, j ∉ Set.range f → z j ^ (2^(d+3)) = 1)
    (hf : ∀ i, (univ.filter fun j => z j = z i).card ≤ 2)
    (hp : ∀ i, ∃ k : ℕ, z i = z (f o) ^ k)
    (he : ∀ (σ : I) (u : ℕ), z (σ • f o) = z (f o) ^ u → ∀ i, z (σ • i) = z i ^ u) :
    ∃ σ : I, (∃ j : B, σ • j ≠ j) ∧ (univ.filter fun j : B => σ • j ≠ j).card ≤ 2^(d+3) := by
  have hf' (i : A) : (univ.filter fun j => z (f j) = z (f i)).card ≤ 2 := by
    apply le_trans _ (hf (f i))
    apply card_le_card_of_injOn f _ hinj.injOn
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  obtain ⟨i,hi⟩ := five_exists (r := fun i => z (f i)) ha (ho o) ho (fun i => hp _) hf'
  obtain ⟨τ,hτ⟩ := htr o i
  obtain ⟨σ,hσ,hs⟩ := choose_odd π (f o) z hodd (ho o) ⟨τ,by rw [hτ];exact hi⟩
    (fun σ => hp _) he
  obtain ⟨u,hu⟩ := hp (σ • f o)
  have huo : Odd u := odd_mul (ho o) (by rw [← hu,← heq,ho])
  let D := 2^(d+1)
  have hno (j : A) : (π σ ^ D) j ≠ j := by
    intro h
    obtain ⟨γ,hγ⟩ := htr j o
    obtain ⟨v,hv⟩ := hp (γ • f o)
    have hx := congrArg f h
    rw [← map_pow,heq] at hx
    apply hs
    rw [by_power (he σ _ hu),← hγ,he γ _ hv,← pow_mul,mul_comm,pow_mul,← by_power (he σ _ hu)]
    rw [show σ ^ (2^(d+1)) • f j = _ from hx]
  have close (j : B) : z (σ^(2*D) • j) = z j := by
    rw [by_power (he σ _ hu)]
    refine full_power huo ?_
    obtain ⟨t,ht⟩ := hp j
    rw [ht,← pow_mul,mul_comm,pow_mul,← ho o,pow_orderOf_eq_one,one_pow]
  have hfour : π σ ^ (4*D) = 1 := by
    ext j
    apply hinj
    rw [← map_pow,heq,one_apply,show 4*D=2*D+2*D by omega,pow_add,mul_smul]
    exact twice hf _ _ (close _) ((close _).trans (close _))
  have hlow (j : B) (hj : j ∉ Set.range f) : σ^(2*D) • j = j := by
    have hm : z (σ^D • j) = z j := by rw [by_power (he σ _ hu)];exact close_power huo (hl j hj)
    have hq := close j
    rw [two_mul,pow_add,mul_smul] at hq ⊢
    exact twice hf _ _ hm hq
  have hcard : Fintype.card A = 8*D := by rw [ha];unfold D;ring
  obtain ⟨hne,hsize⟩ := pattern (show D = 2^(d+1) from rfl) hcard hσ hno hfour
  refine ⟨σ^(2*D),?_,?_⟩
  · by_contra! h
    apply hne
    ext j
    apply hinj
    rw [← map_pow,heq,h,one_apply]
  have hsub : (univ.filter fun j => σ^(2*D) • j ≠ j) ⊆ (π σ^(2*D)).support.image f := by
    intro j hj
    have hm := (mem_filter.mp hj).2
    obtain ⟨t,rfl⟩ := (by_contra fun h => hm (hlow _ h) : j ∈ Set.range f)
    refine mem_image.mpr ⟨t,mem_support.mpr ?_,rfl⟩
    intro h
    apply hm
    rw [← heq, map_pow,h]
  exact (card_le_card hsub).trans (card_image_le.trans (hsize.trans (by unfold D;exact le_of_eq (by ring))))
end SunSpiral
end

/- Greatest -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset MulAction SunNewton SunTower NumberField
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype A]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(2 : ℤ)})] {n d e h : ℕ}

set_option maxHeartbeats 1000000 in
lemma layer_sign (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (ha : ((n+2)*(n+2-1)).factorization 2 = h+1) (hh : 0 < h)
    (heq : Q.ramificationIdx ℤ = e) (hpos : 0 < e) (hxi : ∀ i, x i ∉ Q)
    (f : Fin (2^h) → A) (hinj : Function.Injective f)
    (hf : ∀ i, i ∈ Set.range f ↔ 2^h*ord Q (1-x i) = e)
    (π : Q.inertia Gal(L/ℚ) →* Perm (Fin (2^h))) (hπ : ∀ σ i, f (π σ i) = σ • f i) :
    ∃ σ, sign (π σ) ≠ 1 := by
  let o : Fin (2^h) := ⟨0,by positivity⟩
  let w := ord Q (1-x (f o))
  have hw : 2^h*w = e := (hf _).mp ⟨o,rfl⟩
  have hw0 : 0 < w := Nat.pos_of_mul_pos_left (hw.symm ▸ hpos)
  have hqi : 0 < 2^h := by positivity
  have hiff (i : A) : i ∈ Set.range f ↔ ord Q (1-x i) = w := by
    rw [hf,← hw,mul_right_inj' hqi.ne']
  apply odd_action (h := h) heq hpos (even_iff_two_dvd.mpr (dvd_pow_self _ hh.ne'))
    hw (fun i => x (f i)) π (fun σ i => by rw [hπ];exact he σ.val _)
  intro i
  have hi : Exact Q (1-x (f i)) w := by
    rw [← (hiff _).mp ⟨i,rfl⟩]
    exact exact_ord Q (sub_ne_zero.mpr (hu _).symm)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hlt : 2^l*w < e := by
    rw [← hw,pow_succ,mul_right_comm]
    have : 0 < 2^l*w := by positivity
    omega
  obtain ⟨B,_,hB,ht,_,_,hval⟩ := SunQuart.ball hc x hx hu hr ha
    (by omega : l < l+1+1) heq (f i) hi (hxi _) hlt
  have heB : B = univ.image f := eq_of_subset_of_card_le (fun j hj => by
    obtain ⟨t,rfl⟩ := (hiff j).mpr (hval j hj)
    exact mem_image_of_mem _ (mem_univ t))
    (by rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin,hB])
  rw [heB] at ht
  have hp : (∏ j ∈ ({i}ᶜ : Finset _), (x (f i) - x (f j))) =
      ∏ j ∈ (univ.image f).erase (f i), (x (f i)-x j) := by
    refine prod_bij (fun j _ => f j) ?_ (fun _ _ _ _ h => hinj h) ?_ (fun _ _ => rfl)
    · intro j hj
      exact mem_erase.mpr ⟨hinj.ne (by simpa using hj),mem_image_of_mem _ (mem_univ _)⟩
    intro j hj
    obtain ⟨hj',hm⟩ := mem_erase.mp hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hm
    exact ⟨k,by simpa using (show k ≠ i from fun h => hj' (congrArg f h)),rfl⟩
  rwa [hp]
end SunSpiral
end

/- Orbit -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset MulAction SunNewton SunTower NumberField
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype A]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(2 : ℤ)})] {n d e h : ℕ}

omit [IsGalois ℚ L] [Fintype A] [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})] in
lemma transport (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (o : A) (e : ℕ) (σ : Q.inertia Gal(L/ℚ)) (u : ℕ) :
    let z (i : A) := Ideal.Quotient.mk (Q^(e+1)) ((x i)^2)
    (∀ i, ∃ k : ℕ, z i = z o ^ k) → z (σ • o) = z o ^ u → ∀ i, z (σ • i) = z i ^ u := by
  intro z hz hu i
  obtain ⟨k,hk⟩ := hz i
  rw [hk,← pow_mul,mul_comm,pow_mul,← hu]
  unfold z at hk ⊢
  rw [← map_pow] at hk ⊢
  have h := SunLift.preserves σ _ (Ideal.Quotient.eq.mp hk)
  rw [smul_sub,smul_pow',smul_pow',smul_pow',← he,← he] at h
  exact Ideal.Quotient.eq.mpr h

set_option maxHeartbeats 1800000 in
theorem small (hn : n+2 = 2^(d+5)) (hc : Fintype.card A = n)
    (x : A → 𝓞 L) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {((2:ℕ):ℤ)})] :
    ∃ σ : Q.inertia Gal(L/ℚ), (∃ j : A, σ • j ≠ j) ∧
      (univ.filter fun j : A => σ • j ≠ j).card ≤ 2^(d+3) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by
    simpa using (inferInstance : Q.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}))
  let h := d+4
  have hh : 0 < h := by unfold h;omega
  let e := Q.ramificationIdx ℤ
  let I := Q.inertia Gal(L/ℚ)
  have hpos : 0 < e := (two rfl).pos.mpr (by
    simpa using (under_nat (p := 2) Q).mpr (dvd_refl _))
  have ha : ((n+2)*(n+2-1)).factorization 2 = h+1 := by
    have h2 : 2 ∣ n+2 := by rw [hn];exact dvd_pow_self _ (by omega)
    rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ n+2-1),add_zero,hn,
      Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
  obtain ⟨b,hb,hb'⟩ := SunBinary.level_orbit (p := 2) le_rfl ha hc x hx hu he hr hh
    (by omega : h < h+1) Q
  simp only [width,if_neg hh.ne',show 2-1=1 by decide,mul_one] at hb hb'
  let O := orbit I b
  let t : Fin (2^h) ≃ O := (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard O).trans hb)).symm
  let f (i : Fin (2^h)) := (t i).val
  have hinj : Function.Injective f := Subtype.val_injective.comp t.injective
  have hf (i : A) : i ∈ Set.range f ↔ 2^h*ord Q (1-x i) = e := by
    rw [← hb' i]
    constructor
    · rintro ⟨j,rfl⟩;exact (t j).prop
    intro hi
    exact ⟨t.symm ⟨i,hi⟩,congrArg Subtype.val (t.apply_symm_apply ⟨i,hi⟩)⟩
  let π := t.symm.permCongrHom.toMonoidHom.comp (toPermHom I O)
  have hπ (σ : I) (i : Fin (2^h)) : f (π σ i) = σ • f i := by
    change (t (t.symm ((toPermHom I O σ) (t i)))).val = _
    rw [t.apply_symm_apply]
    rfl
  have htr (i j : Fin (2^h)) : ∃ σ : I, σ • f i = f j := by
    change f j ∈ orbit I (f i)
    rw [orbit_eq_iff.mpr (show f i ∈ orbit I b from (t i).prop)]
    exact (t j).prop
  have hn' : n+2 = 2^(h+1) := hn
  have hy (i : A) := near (Q := Q) rfl hn' (hr i)
  have hxi (i : A) := (hy i).2.1
  have hodd := layer_sign hc x hx hu hr he ha hh rfl hpos hxi f hinj hf π hπ
  let z (i : A) := Ideal.Quotient.mk (Q^(e+1)) ((x i)^2)
  have hi (i : A) := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
  have hw (i : A) : 0 < ord Q (1-x i) := (hi i).pos.mpr (by simpa [neg_sub] using Q.neg_mem (hy i).1)
  have bounds (i : A) : ord Q (1-x i) < e ∧ e ≤ 2^h*ord Q (1-x i) := by
    obtain ⟨r,hr',hr''⟩ := SunBinary.root_order (by omega) hpos le_rfl ha rfl (hr i) (hi i) (hw i)
    by_cases hz : r = 0
    · simp [width,hz] at hr''
      omega
    simp only [width,if_neg hz,show 2-1=1 by decide,mul_one] at hr''
    exact ⟨hr'' ▸ lt_mul_of_one_lt_left (hw i) (one_lt_pow₀ (by decide) hz),
      hr'' ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have htop (i : Fin (2^h)) :=
    top (Q := Q) rfl hh ((hf _).mp ⟨i,rfl⟩) (hw _) (hi _) (hy (f i)).2.2
  let o : Fin (2^h) := ⟨0,by positivity⟩
  have hp (i : A) : ∃ k : ℕ, z i = z (f o)^k := by
    obtain ⟨k,hk⟩ := digits (Q := Q) rfl hh (hxi _) (htop o).1 (hy i).2.2
    refine ⟨k,?_⟩
    unfold z
    rw [← map_pow,← pow_mul,mul_comm, pow_mul]
    exact Ideal.Quotient.eq.mpr hk
  have hl (j : A) (hj : j ∉ Set.range f) : z j ^ (2^(d+3)) = 1 := by
    have hd := lt_of_le_of_ne (bounds j).2 (Ne.symm (mt (hf j).mpr hj))
    unfold z
    rw [← map_pow,← pow_mul,← pow_succ',← map_one (Ideal.Quotient.mk (Q^(e+1)))]
    exact Ideal.Quotient.eq.mpr (lower rfl hd (hi j))
  exact isolate (d := d) π f hinj hπ htr (Fintype.card_fin _) hodd o z
    (fun i => (htop i).2) hl
    (fun i => fiber rfl hc x hx hu hr ha i (hi i) hxi (bounds i).1)
    hp (fun σ u => transport x he (f o) e σ u hp)
end SunSpiral
end

/- Pure -/
section
namespace SunSpiral
open Polynomial OeisA217785 SunFamilies NumberField MulAction
open scoped Classical

theorem pure : SunLinear.Pure := by
  intro n a ha _ hn _ f A G hi _
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' ha
  let L := f.SplittingField
  have hs : f.Separable := hi.separable
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {((2 : ℕ) : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  obtain ⟨σ,⟨j,hj⟩,hm⟩ := small hn hc x hx hu he hr Q
  let g := toPermHom f.Gal A σ.val
  have hne : g ≠ 1 := fun h => hj (show g j = j by rw [h];rfl)
  refine ⟨g,⟨σ.val,rfl⟩,hne,?_⟩
  rw [hn, show 2^(d+5) = 4*2^(d+3) by ring]
  have hsupport : g.support = Finset.univ.filter (fun j : A => σ • j ≠ j) := by
    ext j
    rw [Equiv.Perm.mem_support,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
    rfl
  rw [hsupport]
  apply Nat.mul_le_mul_left
  convert hm using 2
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
end SunSpiral
end

/- Pairs -/
section
namespace SunPairs
open Finset MulAction Function
open scoped Classical
variable {A B I : Type} [Group I] [MulAction I A] {K d : ℕ}

structure Labels (I : Type) [Group I] [MulAction I A] (f : A → B) : Prop where
  eqv : ∀ (ρ : I) {i j}, f i = f j → f (ρ • i) = f (ρ • j)
  commute : ∀ (ρ τ : I) i, f (ρ • τ • i) = f (τ • ρ • i)
  pair : ∀ {i j k}, f j = f i → f k = f i → j ≠ i → k ≠ i → j = k
variable {f : A → B} (F : Labels I f) {σ τ : I} {i j : A}

include F
lemma backward (ρ : I) (h : f (ρ • i) = f (ρ • j)) : f i = f j := by
  simpa using F.eqv ρ⁻¹ h

lemma flip (h : f (σ • i) = f i) : σ • σ • i = i := by
  by_cases hh : σ • i = i
  · rw [hh,hh]
  by_contra hn
  exact hh (MulAction.injective σ (F.pair ((F.eqv σ h).trans h) h hn hh))

lemma same (hc : ∀ i, f (σ • i) = f i) (h : f i = f j) (hj : σ • j = j) :
    σ • i = i := by
  by_cases he : i = j
  · rwa [he]
  by_contra hn
  exact he (MulAction.injective σ ((F.pair (hc i) h.symm hn (Ne.symm he)).trans hj.symm))

lemma either_way (hc : ∀ i, f (σ • i) = f i) (hn : τ • σ • i ≠ σ • τ • i) :
    (σ • i ≠ i ∧ σ • τ • i = τ • i) ∨ (σ • τ • i ≠ τ • i ∧ σ • i = i) := by
  by_cases h : σ • i = i
  · exact Or.inr ⟨fun h' => hn (by rw [h,h']),h⟩
  exact Or.inl ⟨h,by_contra fun hh =>
    hn (F.pair (F.eqv τ (hc i)) (hc _) (fun h' => h (MulAction.injective τ h')) hh)⟩

lemma distinct (hK : K = 2^d) (hc : ∀ i, f (σ^K • i) = f i) (hi : σ^K • i ≠ i) :
    Injective (fun k : Fin K => f (σ^k.val • i)) := by
  let g := fun i : A => σ • i
  have hg (k : ℕ) : g^[k] i = σ^k • i := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply',ih,pow_succ',mul_smul]
  have hper (k : ℕ) : minimalPeriod g i ∣ k ↔ σ^k • i = i := by
    rw [← isPeriodicPt_iff_minimalPeriod_dvd]
    exact (congrArg (fun z => z = i) (hg k)).to_iff
  have hd : minimalPeriod g i ∣ 2^(d+1) := by
    rw [hper,pow_succ',← hK,two_mul,pow_add,mul_smul]
    exact flip F (hc _)
  obtain ⟨l,hl,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have he' : minimalPeriod g i = 2*K := by
    by_cases hh : l ≤ d
    · exact False.elim (hi ((hper _).mp (by rw [he,hK]; exact pow_dvd_pow _ hh)))
    rw [he, show l=d+1 by omega, pow_succ',hK]
  have small (a b : Fin K) (hab : a ≤ b)
      (h : f (σ^a.val • i) = f (σ^b.val • i)) : a = b := by
    have ht : f (σ^(b.val-a.val) • i) = f i := by
      apply backward F (σ^a.val)
      rw [← mul_smul,← pow_add,Nat.add_sub_of_le hab]
      exact h.symm
    have hdiv : minimalPeriod g i ∣ 2*(b.val-a.val) := by
      rw [hper,two_mul,pow_add,mul_smul]
      exact flip F ht
    rw [he'] at hdiv
    apply Fin.ext
    change a.val ≤ b.val at hab
    by_contra hh
    have := Nat.le_of_dvd (by omega : 0 < 2*(b.val-a.val)) hdiv
    omega
  intro a b hab
  exact (le_total a b).elim (fun h => small a b h hab) (fun h => (small b a h hab.symm).symm)

def steps (σ τ : I) (i : A) : Fin K ⊕ Fin K → A :=
  Sum.elim (fun k => σ^k.val • i) (fun k => σ^k.val • τ • i)

lemma two_runs (hK : K = 2^d) (hc : ∀ i, f (σ^K • i) = f i)
    (hi : σ^K • i ≠ i) (hj : σ^K • τ • i = τ • i) :
    Injective (f ∘ steps (K := K) σ τ i) := by
  have hd := distinct F hK hc hi
  have move (k : Fin K) (a : A) :
      σ^K • σ^k.val • a = σ^k.val • σ^K • a := by
    rw [← mul_smul,← mul_smul,← pow_add,← pow_add,add_comm]
  have hne (k l : Fin K) : f (σ^k.val • i) ≠ f (σ^l.val • τ • i) := by
    intro he
    have h' := same F hc he (by rw [move,hj])
    rw [move] at h'
    exact hi (MulAction.injective _ h')
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (hd h)
  · exact (hne a b h).elim
  · exact (hne b a h.symm).elim
  · change f (σ^a.val • τ • i) = f (σ^b.val • τ • i) at h
    rw [F.commute,F.commute (σ^b.val)] at h
    exact congrArg Sum.inr (hd (backward F τ h))
end SunPairs
end

/- Fill -/
section
namespace SunPairs
open Finset MulAction Function
open scoped Classical
variable {A B I : Type} [Group I] [MulAction I A] {K d : ℕ}
  {f : A → B} (F : Labels I f) {σ τ : I} {i j : A}

lemma on_run (k : Fin K ⊕ Fin K) : ∃ ρ : I, ∀ i : A, steps σ τ i k = ρ • i := by
  cases k with
  | inl k => exact ⟨σ^k.val,fun _ => rfl⟩
  | inr k => exact ⟨σ^k.val*τ,fun _ => (mul_smul ..).symm⟩

def Bound (I : Type) [Group I] [MulAction I A] (f : A → B) (i : A) (n : ℕ) :=
  ∃ S : Finset B, S.card ≤ n ∧ ∀ ρ : I, f (ρ • i) ∈ S

lemma Bound.move {r : ℕ} (h : Bound I f i r) (τ : I) : Bound I f (τ • i) r := by
  obtain ⟨S,hS,h'⟩ := h
  exact ⟨S,hS,fun ρ => by rw [← mul_smul];exact h' _⟩

include F in
lemma fill (hK : K = 2^d) (hc : ∀ i, f (σ^K • i) = f i)
    (hi : σ^K • i ≠ i) (hj : σ^K • τ • i = τ • i)
    {r : ℕ} (hb : Bound I f i r) :
    2*K ≤ r ∧ (r ≤ 2*K → ∀ ρ : I, ∃ k : Fin K ⊕ Fin K, f (ρ • i) = f (steps σ τ i k)) := by
  obtain ⟨S,hS,h'⟩ := hb
  let U := univ.image (f ∘ steps (K := K) σ τ i)
  have hcard : U.card = 2*K := by
    unfold U
    rw [card_image_of_injective _ (two_runs F hK hc hi hj),card_univ,
      Fintype.card_sum,Fintype.card_fin,two_mul]
  have hs : U ⊆ S := by
    intro y hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hy
    obtain ⟨ρ,hρ⟩ := on_run (σ := σ) (τ := τ) (A := A) k
    simp only [comp_apply,hρ,h']
  refine ⟨hcard ▸ (card_le_card hs).trans hS,?_⟩
  intro hr ρ
  have hmem := h' ρ
  rw [← eq_of_subset_of_card_le hs (by omega)] at hmem
  obtain ⟨k,_,hk⟩ := mem_image.mp hmem
  exact ⟨k,hk.symm⟩
variable {R T : Type} [CommRing R] [IsDomain R] [MulSemiringAction I R] [Fintype T]

noncomputable def diff (x : A → R) (a b : T → A) : R :=
  ∏ k : T, (x (a k) - x (b k))

include F in
lemma stable (x : A → R) (he : ∀ (ρ : I) i, x (ρ • i) = ρ • x i)
    {a b : T → A} (hin : Injective (f ∘ a)) (hp : ∀ k, f (b k) = f (a k))
    (hn : ∀ k, b k ≠ a k) (hs : ∀ (ρ : I) k, ∃ l, f (ρ • a k) = f (a l)) (ρ : I) :
    ρ • diff x a b = diff x a b ∨ ρ • diff x a b = -diff x a b := by
  choose p h using hs ρ
  have hpi : Injective p := by
    intro j k hj
    apply hin
    apply backward F ρ
    rw [h,h,hj]
  let e := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hpi,rfl⟩)
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  unfold diff
  rw [smul_prod',← prod_pow,← prod_pow]
  refine Fintype.prod_equiv e _ _ fun k => ?_
  rw [smul_sub,← he,← he]
  change _ = (x (a (p k)) - x (b (p k))) ^ 2
  have h1 := h k
  have h2 := (F.eqv ρ (hp k)).trans h1
  have hne := (MulAction.injective ρ).ne (hn k)
  by_cases ht : ρ • a k = a (p k)
  · rw [ht,F.pair h2 (hp _) (ht ▸ hne) (hn _)]
  have h3 := F.pair h1 (hp _) ht (hn _)
  have h4 : ρ • b k = a (p k) := by_contra fun hh =>
    hne ((F.pair h2 (hp _) hh (hn _)).trans h3.symm)
  rw [h3,h4]
  ring
end SunPairs
end

/- Turn -/
section
namespace SunPairs
open Finset MulAction Function
open scoped Classical
variable {A I B R : Type} [Group I] [MulAction I A] {K d : ℕ} {σ τ : I}
  [CommRing R] [IsDomain R] [MulSemiringAction I R]

omit [IsDomain R] in
lemma rotate {x : A → R} (he : ∀ (ρ : I) i, x (ρ • i) = ρ • x i)
    (i j : A) (hK : 0 < K) :
    σ • (∏ k : Fin K, (x (σ^k.val • i) - x (σ^k.val • j))) =
      (∏ k : Fin (K-1), (x (σ^(k.val+1) • i) - x (σ^(k.val+1) • j))) *
        (x (σ^K • i) - x (σ^K • j)) := by
  obtain ⟨K,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [smul_prod',Fin.prod_univ_castSucc]
  simp only [smul_sub,← he,← mul_smul,← pow_succ',Fin.val_castSucc,Fin.val_last]
  rfl

omit [IsDomain R] [MulSemiringAction I R] in
lemma start (x : A → R) (i j : A) (σ : I) (hK : 0 < K) :
    (∏ k : Fin K, (x (σ^k.val • i) - x (σ^k.val • j))) =
      (∏ k : Fin (K-1), (x (σ^(k.val+1) • i) - x (σ^(k.val+1) • j))) *
        (x i - x j) := by
  obtain ⟨K,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [Fin.prod_univ_succ,mul_comm]
  simp
variable {f : A → B} (F : Labels I f) {i : A}

include F
omit [IsDomain R] in
lemma change_sign {x : A → R} (he : ∀ (ρ : I) i, x (ρ • i) = ρ • x i)
    (hK : 0 < K) (hc : ∀ i, f (σ^K • i) = f i)
    (hj : σ^K • τ • i = τ • i) :
    σ • diff x (steps (K := K) σ τ i) (steps σ τ (σ^K • i)) =
      -diff x (steps (K := K) σ τ i) (steps σ τ (σ^K • i)) := by
  have h1 := flip F (hc i)
  have h2 := same F hc (F.eqv τ (hc i)) hj
  unfold diff
  rw [Fintype.prod_sum_type,smul_mul']
  simp only [steps,Sum.elim_inl,Sum.elim_inr]
  rw [rotate he _ _ hK,rotate he _ _ hK,start _ _ _ _ hK,start _ _ _ _ hK,h1,h2,hj]
  ring

lemma witness {x : A → R} (he : ∀ (ρ : I) i, x (ρ • i) = ρ • x i)
    (hK : K = 2^d) (hc : ∀ i, f (σ^K • i) = f i)
    (hi : σ^K • i ≠ i) (hj : σ^K • τ • i = τ • i) (hb : Bound I f i (2*K)) :
    ∃ a b : Fin K ⊕ Fin K → A,
      (∀ k, ∃ ρ : I, a k = ρ • i) ∧ (∀ k, f (b k) = f (a k)) ∧ (∀ k, b k ≠ a k) ∧
      (∀ ρ : I, ρ • diff x a b = diff x a b ∨ ρ • diff x a b = -diff x a b) ∧
      σ • diff x a b = -diff x a b := by
  let a := steps (K := K) σ τ i
  let b := steps (K := K) σ τ (σ^K • i)
  have hr (k : Fin K ⊕ Fin K) := on_run (σ := σ) (τ := τ) (A := A) k
  have ha (k) : ∃ ρ : I, a k = ρ • i := by
    obtain ⟨ρ,hρ⟩ := hr k
    exact ⟨ρ,hρ i⟩
  have hp (k) : f (b k) = f (a k) := by
    obtain ⟨ρ,hρ⟩ := hr k
    unfold a b
    rw [hρ,hρ]
    exact F.eqv ρ (hc _)
  have hn (k) : b k ≠ a k := by
    obtain ⟨ρ,hρ⟩ := hr k
    unfold a b
    rw [hρ,hρ]
    exact (MulAction.injective _).ne hi
  refine ⟨a,b,ha,hp,hn,stable F x he (two_runs F hK hc hi hj) hp hn ?_,
    change_sign F he (by rw [hK];positivity) hc hj⟩
  intro ρ k
  obtain ⟨γ,hγ⟩ := ha k
  rw [hγ,← mul_smul]
  exact (fill F hK hc hi hj hb).2 le_rfl _
end SunPairs
end

/- Kernel -/
section
namespace SunPairs
open SunNewton SunTower NumberField SunQuart Finset MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]

def Kernel (Q : Ideal (𝓞 L)) (σ : Q.inertia Gal(L/ℚ)) :=
  ∀ y : 𝓞 L, Eigen Q y → ∀ k, Exact Q y (k*Q.ramificationIdx ℤ) → σ.val • y = y

def Half (Q : Ideal (𝓞 L)) (y : 𝓞 L) :=
  Eigen Q y ∧ ∃ d, Exact Q y d ∧ ¬Q.ramificationIdx ℤ ∣ d

lemma distinguish {A : Type} (S : Finset A) (z : A → 𝓞 L)
    (hv : ∀ i ∈ S, ∃ k, Exact Q (z i) (k*Q.ramificationIdx ℤ)) (hz : ∀ i ∈ S, Eigen Q (z i))
    {d : ℕ} {y : 𝓞 L} (he : Exact Q y d) (hd : ¬Q.ramificationIdx ℤ ∣ d)
    (hy : Eigen Q y) :
    ∃ σ : Q.inertia Gal(L/ℚ), σ.val • y ≠ y ∧ ∀ i ∈ S, σ.val • z i = z i := by
  induction S using Finset.induction_on generalizing d y with
  | empty =>
    by_contra! h
    apply hd (fixed_dvd 2 Q _ he)
    intro σ
    by_contra hh
    simpa using h σ hh
  | @insert i S hi ih =>
    have hz' := hz i (mem_insert_self i _)
    obtain ⟨k,ht⟩ := hv i (mem_insert_self i _)
    have hv0 (j) (hj : j ∈ S) := hv j (mem_insert_of_mem hj)
    have hz0 (j) (hj : j ∈ S) := hz j (mem_insert_of_mem hj)
    obtain ⟨σ,hσ,hσ'⟩ := ih hv0 hz0 he hd hy
    by_cases hs : σ.val • z i = z i
    · exact ⟨σ,hσ,by simpa only [forall_mem_insert] using And.intro hs hσ'⟩
    have hp : Eigen Q (y*z i) := by
      intro τ
      rw [smul_mul']
      rcases hy τ with h|h <;> rcases hz' τ with h'|h' <;> simp [h,h']
    obtain ⟨τ,hτ,hτ'⟩ := ih hv0 hz0 (he.mul ht (over_ne 2 Q))
      (fun h => hd (by simpa using Nat.dvd_sub h (dvd_mul_left (Q.ramificationIdx ℤ) k))) hp
    by_cases ht' : τ.val • z i = z i
    · refine ⟨τ,fun h => hτ (by rw [smul_mul',h,ht']),?_⟩
      simpa only [forall_mem_insert] using And.intro ht' hτ'
    have hty : τ.val • y = y := (hy τ).resolve_right (fun h =>
      hτ (by rw [smul_mul',h,(hz' τ).resolve_left ht',neg_mul_neg]))
    refine ⟨σ*τ,?_,?_⟩
    · rw [Subgroup.coe_mul,mul_smul,hty];exact hσ
    rw [forall_mem_insert]
    constructor
    · rw [Subgroup.coe_mul,mul_smul,(hz' τ).resolve_left ht',smul_neg,
        (hz' σ).resolve_left hs,neg_neg]
    intro j hj
    rw [Subgroup.coe_mul,mul_smul,hτ' j hj,hσ' j hj]

lemma select {y : 𝓞 L} (hy : Half Q y) :
    ∃ σ : Q.inertia Gal(L/ℚ), Kernel Q σ ∧ σ.val • y ≠ y := by
  obtain ⟨hy',d,he,hd⟩ := hy
  by_contra! h
  let I := Q.inertia Gal(L/ℚ)
  let S := univ.filter fun σ : I => σ.val • y ≠ y
  have ht (σ : I) (hs : σ ∈ S) :
      ∃ z : 𝓞 L, Eigen Q z ∧ (∃ k, Exact Q z (k*Q.ramificationIdx ℤ)) ∧ σ.val • z ≠ z := by
    have hk : ¬ Kernel Q σ := fun hh => (mem_filter.mp hs).2 (h σ hh)
    unfold Kernel at hk
    push Not at hk
    obtain ⟨z,hz,k,hk,hne⟩ := hk
    exact ⟨z,hz,⟨k,hk⟩,hne⟩
  choose! z hz hv hn using ht
  obtain ⟨σ,hs,hσ⟩ := distinguish S z hv hz he hd hy'
  have hm : σ ∈ S := mem_filter.mpr ⟨mem_univ _,hs⟩
  exact hn σ hm (hσ σ hm)

lemma select_two {y z : 𝓞 L} (hy : Half Q y) (hz : Half Q z) :
    ∃ σ : Q.inertia Gal(L/ℚ), Kernel Q σ ∧ σ.val • y ≠ y ∧ σ.val • z ≠ z := by
  obtain ⟨σ,hσ,hsy⟩ := select hy
  obtain ⟨τ,hτ,htz⟩ := select hz
  by_cases hs : σ.val • z = z
  · by_cases ht : τ.val • y = y
    · refine ⟨τ*σ,?_,?_,?_⟩
      · intro v hv k hk
        rw [Subgroup.coe_mul,mul_smul,hσ v hv k hk,hτ v hv k hk]
      · rw [Subgroup.coe_mul,mul_smul]
        exact fun h => hsy (MulAction.injective τ.val (h.trans ht.symm))
      rw [Subgroup.coe_mul,mul_smul,hs]
      exact htz
    exact ⟨τ,hτ,ht,htz⟩
  exact ⟨σ,hσ,hsy,hs⟩
end SunPairs
end

/- Cancel -/
section
namespace SunPairs
open SunNewton SunTower NumberField SunQuart Finset MulAction
open scoped Classical
variable {L A B : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
    [MulAction Gal(L/ℚ) A] {K d : ℕ} {f : A → B} {x : A → 𝓞 L}

def Outside (Q : Ideal (𝓞 L)) (x : A → 𝓞 L) (f : A → B) (K : ℕ) (i : A) :=
  Bound (Q.inertia Gal(L/ℚ)) f i K ∨
    Bound (Q.inertia Gal(L/ℚ)) f i (2*K) ∧
    ∀ (ρ : Q.inertia Gal(L/ℚ)) j, f j = f (ρ • i) → j ≠ ρ • i →
      Exact Q (x (ρ • i) - x j) (Q.ramificationIdx ℤ)

omit [IsGalois ℚ L] [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})] in
lemma Outside.move {i : A} (h : Outside Q x f K i) (τ : Q.inertia Gal(L/ℚ)) :
    Outside Q x f K (τ • i) := by
  rcases h with h|⟨h,h'⟩
  · exact Or.inl (h.move τ)
  exact Or.inr ⟨h.move τ,fun ρ j => by rw [← mul_smul];exact h' _ j⟩

set_option maxHeartbeats 900000 in
omit [IsGalois ℚ L] in
lemma cancel (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (F : Labels (Q.inertia Gal(L/ℚ)) f)
    (hK : K = 2^d) {σ : Q.inertia Gal(L/ℚ)} (hk : Kernel Q σ)
    (hc : ∀ i, f (σ^K • i) = f i)
    (τ : Q.inertia Gal(L/ℚ)) (i : A) (hi : Outside Q x f K i) :
    τ • σ^K • i = σ^K • τ • i := by
  have same_flip (γ : Q.inertia Gal(L/ℚ)) (j : A) (h : Outside Q x f K j)
      (h1 : σ^K • j ≠ j) (h2 : σ^K • γ • j = γ • j) : False := by
    rcases h with h|⟨h,h'⟩
    · have := (fill F hK hc h1 h2 h).1
      have hk' : 0 < K := by rw [hK];positivity
      omega
    obtain ⟨a,b,ha,hf,hn,hz,hs⟩ := witness F
      (fun (ρ : Q.inertia Gal(L/ℚ)) j => he ρ.val j) hK hc h1 h2 h
    let e := Q.ramificationIdx ℤ
    have ht (k) : Exact Q (x (a k)-x (b k)) e := by
      obtain ⟨ρ,hρ⟩ := ha k
      rw [hρ]
      exact h' ρ _ (hρ ▸ hf k) (hρ ▸ hn k)
    have hd := exact_prod (over_ne 2 Q) _ (fun _ => e) ht univ
    rw [sum_const,smul_eq_mul] at hd
    have hfixed := hk (diff x a b) hz _ hd
    have hh : diff x a b = -diff x a b := hfixed.symm.trans hs
    have hz : (2 : 𝓞 L) * diff x a b = 0 := by rw [two_mul,add_eq_zero_iff_eq_neg];exact hh
    exact hd.nz ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  by_contra hn
  rcases either_way F hc hn with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact same_flip τ i hi h1 h2
  exact same_flip τ⁻¹ (τ • i) (hi.move τ) h1 (by simpa using h2)
end SunPairs
end

/- Representative -/
section
namespace SunPairs
open SunSpiral Equiv Equiv.Perm Finset Matrix MulAction SunNewton SunTower NumberField
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {Q : Ideal (𝓞 L)}
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})] {q e h w : ℕ}

set_option maxHeartbeats 800000 in
omit [IsGalois ℚ L] in
lemma representative (he : Q.ramificationIdx ℤ = e) (hpos : 0 < e)
    (hq : Even q) (hw : q*w = e)
    (r : Fin q → 𝓞 L)
    (π : Q.inertia Gal(L/ℚ) →* Perm (Fin q))
    (hπ : ∀ σ i, r (π σ i) = σ.val • r i)
    (hd : ∀ i, Exact Q (∏ j ∈ ({i}ᶜ : Finset (Fin q)), (r i - r j)) (h*e+w)) :
    ∃ y : 𝓞 L, Half Q y ∧ ∀ σ, σ.val • y ≠ y → sign (π σ) ≠ 1 := by
  let V := vandermonde r
  have transform (σ : Q.inertia Gal(L/ℚ)) :
      σ.val • V.det = ((sign (π σ) : ℤ) : 𝓞 L) * V.det := by
    let F := MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val
    have hmat : V.map F = V.submatrix (π σ) id := by
      ext i j
      simp only [V,Matrix.map_apply,vandermonde_apply,submatrix_apply,id_eq,hπ,map_pow]
      rfl
    change F V.det = _
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    rw [hmat,det_permute]
  refine ⟨V.det,⟨?_,?_⟩,?_⟩
  · intro σ
    rw [transform]
    rcases Int.units_eq_one_or (sign (π σ)) with hs|hs <;> simp [hs]
  case refine_3 =>
    intro σ hn hs
    apply hn
    rw [transform,hs]
    simp
  have h0 := over_ne 2 Q
  have hp := exact_prod h0 _ (fun _ => h*e+w) hd univ
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hp
  have hu : (-1:𝓞 L) ∉ Q := fun h' => (Ideal.IsPrime.ne_top (I := Q) inferInstance)
    ((Ideal.eq_top_iff_one _).mpr (by simpa using Q.neg_mem h'))
  have hs := ((unit hu).pow h0 (q*(q-1)/2)).mul hp h0
  rw [← square,mul_zero,zero_add] at hs
  have hn : V.det ≠ 0 := fun h' => hs.nz (by change V.det^2 = _;simp [h'])
  have hx := exact_ord Q hn
  refine ⟨_,hx,?_⟩
  intro hdiv
  rw [he] at hdiv
  obtain ⟨b,hb⟩ := hdiv
  have heq := hs.unique (hx.pow h0 2)
  rw [mul_add,hw,hb] at heq
  obtain ⟨k,hk⟩ := hq
  have heq' : (q*h+1)*e = (2*b)*e := by
    rw [add_mul,one_mul,mul_assoc,heq]
    ring
  have ht := Nat.eq_of_mul_eq_mul_right hpos heq'
  rw [hk,add_mul] at ht
  omega
variable {A : Type} [Fintype A]
    [MulAction Gal(L/ℚ) A] {n : ℕ}

set_option maxHeartbeats 1000000 in
omit [IsGalois ℚ L] in
lemma layer_rep (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (ha : ((n+2)*(n+2-1)).factorization 2 = h+1) (hh : 0 < h)
    (heq : Q.ramificationIdx ℤ = e) (hpos : 0 < e) (hxi : ∀ i, x i ∉ Q)
    (f : Fin (2^h) → A) (hinj : Function.Injective f)
    (hf : ∀ i, i ∈ Set.range f ↔ 2^h*ord Q (1-x i) = e)
    (π : Q.inertia Gal(L/ℚ) →* Perm (Fin (2^h))) (hπ : ∀ σ i, f (π σ i) = σ • f i) :
    ∃ y : 𝓞 L, Half Q y ∧ ∀ σ, σ.val • y ≠ y → sign (π σ) ≠ 1 := by
  let o : Fin (2^h) := ⟨0,by positivity⟩
  let w := ord Q (1-x (f o))
  have hw : 2^h*w = e := (hf _).mp ⟨o,rfl⟩
  have hw0 : 0 < w := Nat.pos_of_mul_pos_left (hw.symm ▸ hpos)
  have hqi : 0 < 2^h := by positivity
  have hiff (i : A) : i ∈ Set.range f ↔ ord Q (1-x i) = w := by
    rw [hf,← hw,mul_right_inj' hqi.ne']
  apply representative (h := h) heq hpos (even_iff_two_dvd.mpr (dvd_pow_self _ hh.ne'))
    hw (fun i => x (f i)) π (fun σ i => by rw [hπ];exact he σ.val _)
  intro i
  have hi : Exact Q (1-x (f i)) w := by
    rw [← (hiff _).mp ⟨i,rfl⟩]
    exact exact_ord Q (sub_ne_zero.mpr (hu _).symm)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hlt : 2^l*w < e := by
    rw [← hw,pow_succ,mul_right_comm]
    have : 0 < 2^l*w := by positivity
    omega
  obtain ⟨B,_,hB,ht,_,_,hval⟩ := SunQuart.ball hc x hx hu hr ha
    (by omega : l < l+1+1) heq (f i) hi (hxi _) hlt
  have heB : B = univ.image f := eq_of_subset_of_card_le (fun j hj => by
    obtain ⟨t,rfl⟩ := (hiff j).mpr (hval j hj)
    exact mem_image_of_mem _ (mem_univ t))
    (by rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin,hB])
  rw [heB] at ht
  have hp : (∏ j ∈ ({i}ᶜ : Finset _), (x (f i) - x (f j))) =
      ∏ j ∈ (univ.image f).erase (f i), (x (f i)-x j) := by
    refine prod_bij (fun j _ => f j) ?_ (fun _ _ _ _ h => hinj h) ?_ (fun _ _ => rfl)
    · intro j hj
      exact mem_erase.mpr ⟨hinj.ne (by simpa using hj),mem_image_of_mem _ (mem_univ _)⟩
    intro j hj
    obtain ⟨hj',hm⟩ := mem_erase.mp hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hm
    exact ⟨k,by simpa using (show k ≠ i from fun h => hj' (congrArg f h)),rfl⟩
  rwa [hp]
end SunPairs
end

/- Orders -/
section
namespace SunPairs
open SunSpiral Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {R : Type} [Monoid R] {u d : ℕ}

lemma strong_lift (hu : u % 8 = 3 ∨ u % 8 = 5) (d : ℕ) :
    ∃ t : ℕ, u^(2^(d+1)) = 1+2^(d+3)*(2*t+1) := by
  induction d with
  | zero =>
    let m := u / 8
    rcases hu with h|h
    · have hm : u = 8*m+3 := by unfold m;omega
      exact ⟨4*m^2+3*m,by rw [hm]; ring⟩
    have hm : u = 8*m+5 := by unfold m;omega
    exact ⟨4*m^2+5*m+1,by rw [hm]; ring⟩
  | succ d ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+2^(d+1)*(2*t+1)^2,?_⟩
    rw [pow_succ 2 (d+1),pow_mul,ht]
    ring

lemma half_period {x : R} (ho : orderOf x = 2^(d+3))
    (hu : u % 8 = 3 ∨ u % 8 = 5) : x^(u^(2^d)) ≠ x := by
  intro he
  have hd : 2^(d+3) ∣ u^(2^d)-1 := by
    have hp := pow_orderOf_eq_one x
    rw [ho] at hp
    have hn : 1 ≤ 2^(d+3) := Nat.succ_le_of_lt (by positivity)
    have h0 : 0 < u := by omega
    have h1 : 1 ≤ u^(2^d) := by exact Nat.succ_le_of_lt (by positivity)
    rw [← Nat.add_sub_of_le h1,pow_add,pow_one] at he
    have hl := congrArg (fun z => x^(2^(d+3)-1)*z) he
    rw [← mul_assoc,← pow_succ, Nat.sub_add_cancel hn,hp,one_mul] at hl
    rw [← ho]
    exact orderOf_dvd_of_pow_eq_one hl
  cases d with
  | zero => norm_num at hd; omega
  | succ d =>
    obtain ⟨k,hk⟩ := strong_lift hu d
    rw [hk,Nat.add_sub_cancel_left, pow_succ 2 (d+3),Nat.mul_dvd_mul_iff_left (by positivity)] at hd
    omega
variable {A : Type} [Fintype A] [DecidableEq A] {π : Perm A} {K : ℕ}

lemma uneven (hK : K = 2^d) (ha : Fintype.card A = 4*K)
    (hs : sign π ≠ 1) (hno : ∀ l, K = 2^(l+1) → ∀ i, (π^(2^l)) i ≠ i)
    (h2 : π^(2*K) = 1) : ∃ i j, (π^K) i ≠ i ∧ (π^K) j = j := by
  cases d with
  | zero =>
    rw [hK,pow_zero] at ha h2 ⊢
    rw [pow_one]
    have hm : ∃ i, π i ≠ i := by
      by_contra! h
      exact hs (by rw [show π = 1 by ext i;exact h i,map_one])
    obtain ⟨i,hi⟩ := hm
    have hj : ∃ j, π j = j := by
      by_contra! he
      have : IsEmpty (Function.fixedPoints π) := ⟨fun j => he j.val j.prop⟩
      apply hs
      rw [sign_of_pow_two_eq_one (show π^2 = 1 by simpa using h2),ha,
        Fintype.card_eq_zero]
      decide
    obtain ⟨j,hj⟩ := hj
    exact ⟨i,j,hi,hj⟩
  | succ d =>
    let D := 2^d
    have h : K = 2*D := hK.trans (pow_succ' _ _)
    obtain ⟨hne,hc⟩ := pattern (show D = 2^d by rfl) (by omega : Fintype.card A = 8*D)
      hs (hno d hK) (by rw [show 4*D = 2*K by omega];exact h2)
    rw [← h] at hne hc
    have hm : ∃ i, (π^K) i ≠ i := by
      by_contra! he
      exact hne (by ext i;exact he i)
    obtain ⟨i,hi⟩ := hm
    have hj : ∃ j, (π^K) j = j := by
      by_contra! he
      have hfull : (π^K).support = univ := eq_univ_of_forall fun i => mem_support.mpr (he i)
      rw [hfull,card_univ] at hc
      have : 0 < D := by unfold D;positivity
      omega
    obtain ⟨j,hj⟩ := hj
    exact ⟨i,j,hi,hj⟩
end SunPairs
end

/- Eighth -/
section
namespace SunPairs
open SunNewton SunTower SunSpiral NumberField SunQuart Finset MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  {ζ t y : 𝓞 L} {d : ℕ}

omit [NumberField L] in
lemma minus_one (hz : IsPrimitiveRoot ζ (2^(d+1))) : ζ^(2^d) = -1 := by
  have hs : (ζ^(2^d))^2 = 1^2 := by rw [← pow_mul,← pow_succ,hz.pow_eq_one,one_pow]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left fun h => ?_
  have hdiv := orderOf_dvd_of_pow_eq_one h
  rw [IsPrimitiveRoot.iff_orderOf.mp hz,Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)] at hdiv
  omega

lemma action (hz : IsPrimitiveRoot ζ (2^(d+1))) (ρ : Gal(L/ℚ)) :
    ∃ u : ℕ, Odd u ∧ ρ • ζ = ζ^u := by
  have h1 : (ρ • ζ)^(2^(d+1)) = 1 := by rw [← smul_pow',hz.pow_eq_one,smul_one]
  obtain ⟨u,_,hu⟩ := hz.eq_pow_of_pow_eq_one h1
  refine ⟨u,?_,hu.symm⟩
  rcases Nat.even_or_odd u with h|h
  · obtain ⟨k,hk⟩ := h
    have he : (ρ • ζ)^(2^d) = 1 := by
      rw [← hu,hk,← pow_mul,show (k+k)*2^d = 2^(d+1)*k by ring,pow_mul,hz.pow_eq_one,one_pow]
    rw [← smul_pow',minus_one hz,smul_neg,smul_one] at he
    norm_num at he
  exact h

lemma beta_half (ht : t^4 = -1) (hpos : 0 < Q.ramificationIdx ℤ) :
    Half Q (t-t^3) := by
  let b := t-t^3
  have h2 : b^2 = 2 := by
    unfold b
    linear_combination (t^2-2)*ht
  constructor
  · intro ρ
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    change (ρ.val • b)^2 = b^2
    rw [← smul_pow',h2,show (2:𝓞 L) = 1+1 by norm_num,smul_add,smul_one]
  have hb : b ≠ 0 := by intro h;rw [h] at h2;norm_num at h2
  have ho := exact_ord Q hb
  refine ⟨_,ho,?_⟩
  have hx := ho.pow (over_ne 2 Q) 2
  rw [h2] at hx
  have he := hx.unique (two rfl)
  intro hd
  have := Nat.le_of_dvd (by omega : 0 < ord Q b) hd
  omega

lemma detect (ht : t^4 = -1) (ρ : Gal(L/ℚ)) {u : ℕ}
    (hu : Odd u) (hm : ρ • t = t^u) (hn : ρ • (t-t^3) ≠ t-t^3) :
    u % 8 = 3 ∨ u % 8 = 5 := by
  have he : t^8 = 1 := by rw [show 8 = 4*2 by decide,pow_mul,ht];norm_num
  have he' : t^u = t^(u%8) := by
    conv_lhs => rw [← Nat.mod_add_div u 8,pow_add,pow_mul,he,one_pow,mul_one]
  by_contra hh
  apply hn
  rw [smul_sub,smul_pow',hm,he']
  obtain ⟨k,hk⟩ := hu
  rcases (by omega : u%8 = 1 ∨ u%8 = 7) with h|h
  · rw [h,pow_one]
  rw [h,← pow_mul,show 7*3=8*2+5 by decide,pow_add t (8*2),pow_mul,he,one_pow,one_mul]
  rw [show 7=4+3 by decide,pow_add,show 5=4+1 by decide,pow_add,ht]
  ring
end SunPairs
end

/- Choose -/
section
namespace SunPairs
open SunNewton SunTower SunSpiral NumberField SunQuart Finset MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  {ζ t y : 𝓞 L} {d : ℕ}

omit [NumberField L] [Q.LiesOver (Ideal.span {(2:ℤ)})] in
lemma root_unit (hz : IsPrimitiveRoot ζ (2^(d+1))) : ζ ∉ Q := by
  intro h
  have hp := Q.pow_mem_of_mem h (2^(d+1)) (by positivity)
  rw [hz.pow_eq_one] at hp
  exact (Ideal.IsPrime.ne_top (I := Q) inferInstance) ((Ideal.eq_top_iff_one _).mpr hp)

omit [Q.LiesOver (Ideal.span {(2:ℤ)})] in
lemma fourth (hz : IsPrimitiveRoot ζ (2^3))
    (σ : Q.inertia Gal(L/ℚ)) (hk : Kernel Q σ) : σ.val • ζ^2 = ζ^2 := by
  have ht : (ζ^2)^2 = -1 := by rw [← pow_mul]; exact minus_one hz
  apply hk _ _ 0
  · rw [zero_mul]
    exact unit (fun hh => root_unit hz (Ideal.IsPrime.mem_of_pow_mem
      (I := Q) inferInstance 2 hh))
  intro ρ
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← smul_pow',ht,smul_neg,smul_one]

lemma iterate {ρ : Gal(L/ℚ)} {u : ℕ} (hu : ρ • t = t^u) (k : ℕ) :
    ρ^k • t = t^(u^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,mul_smul,hu,smul_pow',ih,← pow_mul,pow_succ]
variable [IsGalois ℚ L]

lemma choose (hpos : 0 < Q.ramificationIdx ℤ) (hy : Half Q y)
    (hz : IsPrimitiveRoot ζ (2^(d+3))) :
    ∃ σ : Q.inertia Gal(L/ℚ), Kernel Q σ ∧ σ.val • y ≠ y ∧
      (σ^(2^d)).val • ζ^2 = ζ^2 ∧
      (∀ l : ℕ, d = l+1 → ∃ u : ℕ, σ.val • ζ^2 = (ζ^2)^u ∧
         (u % 8 = 3 ∨ u % 8 = 5)) := by
  cases d with
  | zero =>
    obtain ⟨σ,hk,hm⟩ := select hy
    refine ⟨σ,hk,hm,?_,fun l h => by omega⟩
    rw [pow_zero,pow_one]
    exact fourth hz σ hk
  | succ d =>
    let t := ζ^(2^(d+1))
    have ht : t^4 = -1 := by
      unfold t
      rw [← pow_mul,show 2^(d+1)*4 = 2^(d+1+2) by ring]
      exact minus_one hz
    obtain ⟨σ,hk,hm,ht'⟩ := select_two hy (beta_half ht hpos)
    obtain ⟨u,hu,hσ⟩ := action hz σ.val
    have hv (k : ℕ) : σ.val • ζ^k = (ζ^k)^u := by
      rw [smul_pow',hσ,← pow_mul,mul_comm,pow_mul]
    refine ⟨σ,hk,hm,?_,fun _ _ => ⟨u,hv _,detect ht σ.val hu (hv _) ht'⟩⟩
    rw [Subgroup.coe_pow,iterate (hv 2)]
    apply close_power hu
    rw [← pow_mul,← pow_succ']
    exact hz.pow_eq_one
end SunPairs
end

/- Confine -/
section
namespace SunPairs
open SunNewton SunTower NumberField Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {L A B : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
    [MulAction Gal(L/ℚ) A] [Fintype A] {d : ℕ} {f : A → B} {x : A → 𝓞 L}

set_option maxHeartbeats 1000000 in
omit [IsGalois ℚ L] in
theorem confine (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (F : Labels (Q.inertia Gal(L/ℚ)) f)
    (v : Fin (2^(d+2)) → A) (hv : Function.Injective v)
    (π : Q.inertia Gal(L/ℚ) →* Perm (Fin (2^(d+2))))
    (hπ : ∀ σ i, v (π σ i) = σ • v i)
    (htr : ∀ i j, ∃ σ : Q.inertia Gal(L/ℚ), σ • v i = v j)
    (hout : ∀ i, i ∉ Set.range v → Outside Q x f (2^d) i)
    {σ : Q.inertia Gal(L/ℚ)} (hk : Kernel Q σ)
    (hc : ∀ i, f (σ^(2^d) • i) = f i) (hs : sign (π σ) ≠ 1)
    (hno : ∀ l, d = l+1 → ∀ i, (π σ ^ (2^l)) i ≠ i) :
    ∃ ρ : Q.inertia Gal(L/ℚ), (∃ j : A, ρ • j ≠ j) ∧
      (univ.filter fun j : A => ρ • j ≠ j).card ≤ 2^(d+2) := by
  let K := 2^d
  have htwo : π σ ^ (2*K) = 1 := by
    ext i : 1
    apply hv
    rw [← map_pow,hπ,one_apply,two_mul,pow_add,mul_smul]
    exact flip F (hc _)
  have hcard : Fintype.card (Fin (2^(d+2))) = 4*K := by rw [Fintype.card_fin]; unfold K;ring
  obtain ⟨i,j,hi,hj⟩ := uneven (show K = 2^d from rfl) hcard hs
    (fun l h => hno l ((Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))) h)) htwo
  obtain ⟨τ,hτ⟩ := htr i j
  let ρ := (τ*σ^K)⁻¹ * (σ^K*τ)
  have heq (a : A) : ρ • a = a ↔ τ • σ^K • a = σ^K • τ • a := by
    unfold ρ
    rw [mul_smul,inv_smul_eq_iff,mul_smul,mul_smul,eq_comm]
  refine ⟨ρ,⟨v i,?_⟩,?_⟩
  · intro hm
    have ht := (heq _).mp hm
    rw [hτ,← hπ (σ^K),← hπ (σ^K),map_pow,hj,← hτ] at ht
    exact hi (hv (MulAction.injective τ ht))
  have hsub : (univ.filter fun j : A => ρ • j ≠ j) ⊆ univ.image v := by
    intro j hj
    have hm := (mem_filter.mp hj).2
    by_contra hh
    apply hm
    apply (heq _).mpr
    apply cancel he F rfl hk hc τ j
    apply hout
    rintro ⟨k,rfl⟩
    exact hh (mem_image_of_mem _ (mem_univ _))
  exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_univ,Fintype.card_fin]))
end SunPairs
end

/- Coordinates -/
section
namespace SunPairs
open SunNewton SunTower SunSpiral NumberField Finset MulAction
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  {m n h w e : ℕ} {x y : 𝓞 L}

noncomputable def tag (Q : Ideal (𝓞 L)) (e m : ℕ) (x : A → 𝓞 L) (i : A) :=
  (Ideal.Quotient.mk Q (x i),Ideal.Quotient.mk (Q^(e+1)) ((x i ^ m)^2))

lemma odd_power (hm : ¬2 ∣ m) (hx : x ∉ Q) (hy : x-y ∈ Q)
    (h : Exact Q (x-y) w) : Exact Q (x^m-y^m) w := by
  have hp := (unit (SunLayer.slope hm hx hy)).mul h (over_ne 2 Q)
  rwa [zero_add,geom_sum₂_mul] at hp

lemma apart (he : Q.ramificationIdx ℤ = e) (hm : ¬2 ∣ m) (hx : x ∉ Q) (hy : y ∉ Q)
    (h : x-y ∈ Q) (hxy : Exact Q (x-y) w) (hw : 2*w ≤ e)
    (hs : (x^m)^2 - (y^m)^2 ∈ Q^(e+1)) : False := by
  have hw' : 0 < w := hxy.pos.mpr h
  have ht := odd_power hm hx h hxy
  have hz := (two he).mul (unit (show y^m ∉ Q from
    fun hh => hy (Ideal.IsPrime.mem_of_pow_mem (I := Q) inferInstance m hh))) (over_ne 2 Q)
  have hh := ht.add_hi (hz.lower (by omega))
  rw [show x^m-y^m+2*y^m = x^m+y^m by ring] at hh
  have hsq := hh.mul ht (over_ne 2 Q)
  rw [← sq_sub_sq] at hsq
  exact hsq.2 (Ideal.pow_le_pow_right (by omega : w+w+1 ≤ e+1) hs)
variable [Fintype A]

lemma unique_mate (he : Q.ramificationIdx ℤ = e) (hm : ¬2 ∣ m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = h+1)
    (hxi : ∀ i, x i ∉ Q) (i : A) (hi : Exact Q (1-x i) w)
    (hl : w < e) :
    ∃ j, Exact Q (x i-x j) (e+w) ∧
      ∀ k, tag Q e m x k = tag Q e m x i → k ≠ i → k = j := by
  obtain ⟨B,hB,hc',ht,_,hout,_⟩ := SunQuart.ball hc x hx hu hr ha
    (by omega : 0 < h+1) he i hi (hxi i) (by simpa using hl)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (B.erase i).card = 1 by rw [card_erase_of_mem hB,hc']; decide)
  rw [hj,prod_singleton] at ht
  refine ⟨j,by simpa using ht,?_⟩
  intro k hk hki
  have hmem : k ∈ B := by
    by_contra hh
    have h1 := hout k hh
    norm_num at h1
    have hz := Prod.mk.inj (show _ = _ from (show tag Q e m x i = tag Q e m x k from hk.symm))
    exact apart he hm (hxi i) (hxi k) (Ideal.Quotient.eq.mp hz.1)
      (exact_ord Q (sub_ne_zero.mpr (hx.ne hki.symm))) h1 (Ideal.Quotient.eq.mp hz.2)
  have hmem' := mem_erase.mpr ⟨hki,hmem⟩
  rwa [hj,mem_singleton] at hmem'
end SunPairs
end

/- Weak -/
section
namespace SunPairs
open SunSpiral  SunNewton SunTower NumberField
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
  [Q.LiesOver (Ideal.span {(2:ℤ)})] {e w h : ℕ} {x y z : 𝓞 L}

lemma split_weak (he : Q.ramificationIdx ℤ = e) (hy : y ∉ Q)
    (ht : x^2-y^2 ∈ Q^(e+w)) :
    x-y ∈ Q^(w) ∨ x+y ∈ Q^(w) := by
  by_contra! ht'
  obtain ⟨h1,h2⟩ := ht'
  have hx := exact_ord Q (show x-y ≠ 0 by intro hz;rw [hz] at h1;simp at h1)
  have hz := exact_ord Q (show x+y ≠ 0 by intro hz;rw [hz] at h2;simp at h2)
  have h0 := over_ne 2 Q
  have hs := hx.mul hz h0
  rw [mul_comm,← sq_sub_sq] at hs
  have hm : e+w ≤ ord Q (x-y)+ord Q (x+y) := by
    by_contra! h
    exact hs.2 (Ideal.pow_le_pow_right h ht)
  have hi : ord Q (x-y) < w := lt_of_not_ge fun h => h1 (hx.lower h)
  have hj : ord Q (x+y) < w := lt_of_not_ge fun h => h2 (hz.lower h)
  have hu := (Q^(e+1)).sub_mem (hz.lower (by omega)) (hx.lower (by omega))
  rw [show x+y-(x-y)=2*y by ring] at hu
  exact ((two he).mul (unit hy) h0).2 hu

lemma weak_digits (he : Q.ramificationIdx ℤ = e) (hpos : 0 < h)
    (hx : x ∉ Q) (hx' : x^(2^h)+1 ∈ Q^(h*e))
    (hy' : y^(2^(h+1))-1 ∈ Q^((h+1)*e)) :
    ∃ k : ℕ, y^2-(x^k)^2 ∈ Q^e := by
  have aux (j : ℕ) (hj : j ≤ h) (hj0 : 0 < j) :
      ∃ k : ℕ, y^(2^j)-(x^k)^(2^j) ∈ Q^(j*e) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [pow_succ 2 h,pow_mul y,add_mul,one_mul,add_comm (h*e)] at hy'
      rcases split_weak he (show (1:𝓞 L) ∉ Q from
        fun hs => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hs))
        (by simpa using hy' : (y^(2^h))^2 - 1^2 ∈ _) with g|g
      · exact ⟨0,by simpa using g⟩
      refine ⟨1,?_⟩
      rw [pow_one]
      convert (Q^(h*e)).sub_mem g hx' using 1
      ring
    | of_succ j hj ih =>
      obtain ⟨k,hk⟩ := ih (by omega)
      rw [pow_succ 2 j,pow_mul y,pow_mul (x^k),add_mul,one_mul,add_comm (j*e)] at hk
      have hk0 : (x^k)^(2^j) ∉ Q := fun hs =>
        hx (hQ.isPrime.mem_of_pow_mem _ (hQ.isPrime.mem_of_pow_mem _ hs))
      rcases split_weak he hk0 hk with g|g
      · exact ⟨k,g⟩
      refine ⟨k+2^(h-j),?_⟩
      rw [pow_add x,mul_pow,← pow_mul x (2^(h-j)),← pow_add 2,Nat.sub_add_cancel (by omega : j ≤ h)]
      have hu : x^(2^h)+1 ∈ Q^(j*e) :=
        Ideal.pow_le_pow_right (Nat.mul_le_mul_right e (by omega)) hx'
      convert (Q^(j*e)).sub_mem g (Ideal.mul_mem_left _ ((x^k)^(2^j)) hu) using 1
      ring
  simpa using aux 1 hpos (by decide)
end SunPairs
end

/- Formula -/
section
namespace SunPairs
open SunSpiral SunNewton SunTower NumberField Finset MulAction
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  [MulAction Gal(L/ℚ) A] {m n e d : ℕ} {ζ : 𝓞 L}
  {x : A → 𝓞 L}

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] in
lemma accuracy (hn : n+2 = 2^(d+3)*m) (he : Q.ramificationIdx ℤ = e)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) (i : A) :
    x i ∉ Q ∧ (x i^m)^(2^(d+3))-1 ∈ Q^((d+3)*e) ∧
      (1-x i ∈ Q → (x i^m)^(2^(d+3))-1 ∈ Q^((d+3)*e+1)) := by
  have H : (x i^m)^(2^(d+3))-1 = (2:𝓞 L)^(d+3)*(m:𝓞 L)*(x i-1) := by
    have hcast : (((n+2:ℕ):𝓞 L)) = (2:𝓞 L)^(d+3)*m := by exact_mod_cast hn
    rw [← pow_mul,mul_comm m,← hn,hr,← hcast]
    push_cast
    ring
  have hp := (two he).pow (over_ne 2 Q) (d+3)
  have ht := Ideal.mul_mem_right (m : 𝓞 L) _ hp.1
  have hq : (x i^m)^(2^(d+3))-1 ∈ Q^((d+3)*e) := by
    rw [H]
    exact Ideal.mul_mem_right _ _ ht
  refine ⟨?_,hq,?_⟩
  · intro hi
    have h0 : 0 < m := by by_contra! h;rw [show m = 0 by omega,mul_zero] at hn;omega
    have hpos : 0 < e := (two he).pos.mpr (by
      simpa using (under_nat (p := 2) Q).mpr (dvd_refl _))
    have h1 := Q.sub_mem (Q.pow_mem_of_mem (Q.pow_mem_of_mem hi _ h0) (2^(d+3)) (by positivity))
      (Ideal.pow_le_self (by positivity : (d+3)*e ≠ 0) hq)
    rw [sub_sub_cancel] at h1
    exact (Ideal.IsPrime.ne_top (I := Q) inferInstance) ((Ideal.eq_top_iff_one _).mpr h1)
  intro hi
  rw [H,pow_succ Q]
  exact Ideal.mul_mem_mul ht (by simpa using Q.neg_mem hi)

omit [IsGalois ℚ L] [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})] in
lemma eqv (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (ρ : Q.inertia Gal(L/ℚ)) {i j : A} (h : tag Q e m x i = tag Q e m x j) :
    tag Q e m x (ρ • i) = tag Q e m x (ρ • j) := by
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  have ht := SunLift.preserves ρ _ (Ideal.Quotient.eq.mp h2)
  rw [smul_sub,smul_pow',smul_pow',smul_pow',smul_pow',← he,← he] at ht
  have hf (i : A) : Ideal.Quotient.mk Q (x (ρ • i)) = Ideal.Quotient.mk Q (x i) := by
    rw [show ρ • i = ρ.val • i from rfl,he]
    exact Ideal.Quotient.eq.mpr (ρ.prop _)
  exact Prod.ext ((hf i).trans (h1.trans (hf j).symm)) (Ideal.Quotient.eq.mpr ht)

omit [IsGalois ℚ L] in
lemma formula (hz : IsPrimitiveRoot ζ (2^(d+3)))
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (hn : n+2 = 2^(d+3)*m) (hq : Q.ramificationIdx ℤ = e) (i : A) :
    ∃ (c : 𝓞 L ⧸ Q^(e+1)) (k : ℕ), ∀ ρ : Q.inertia Gal(L/ℚ),
      tag Q e m x (ρ • i) = (Ideal.Quotient.mk Q (x i),
        c + Ideal.Quotient.mk (Q^(e+1)) ((ρ.val • ζ^2)^k)) := by
  have hp := (accuracy hn hq hr i).2.1
  obtain ⟨k,hk⟩ := weak_digits hq (by omega : 0 < d+2) (root_unit hz)
    (by rw [minus_one hz,neg_add_cancel]; exact Ideal.zero_mem _) hp
  rw [← pow_mul ζ,mul_comm k,pow_mul ζ] at hk
  let F := Ideal.Quotient.mk (Q^(e+1))
  refine ⟨F ((x i^m)^2-(ζ^2)^k),k,?_⟩
  intro ρ
  have h := SunQuart.deeper hq hk ρ
  rw [smul_sub,smul_pow',smul_pow',smul_pow',← he] at h
  have h' := Ideal.Quotient.eq.mpr h
  rw [map_sub] at h'
  apply Prod.ext
  · change Ideal.Quotient.mk Q (x (ρ.val • i)) = _
    rw [he]
    exact Ideal.Quotient.eq.mpr (ρ.prop _)
  exact sub_eq_iff_eq_add.mp h'
end SunPairs
end

/- Ranges -/
section
namespace SunPairs
open SunSpiral SunNewton SunTower NumberField Finset MulAction
open scoped Classical
variable {A : Type}

lemma bounded {B R I : Type} [Group I] [MulAction I A] [Monoid R] {i : A}
    {f : A → B} (g : R → B) {w : R} {K : ℕ} (hk : 0 < K) (hw : w^(2*K) = 1)
    (h : ∀ ρ : I, ∃ u : ℕ, Odd u ∧ f (ρ • i) = g (w^u)) : Bound I f i K := by
  refine ⟨(range K).image (fun k => g (w^(2*k+1))),card_image_le.trans (card_range K).le,?_⟩
  intro ρ
  obtain ⟨u,⟨k,rfl⟩,hu⟩ := h ρ
  refine mem_image.mpr ⟨k%K,mem_range.mpr (Nat.mod_lt k hk),?_⟩
  rw [hu]
  conv_rhs =>
    rw [← Nat.mod_add_div k K,mul_add,← mul_assoc,add_right_comm,pow_add,pow_mul w (2*K),
      hw,one_pow,mul_one]
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  [MulAction Gal(L/ℚ) A] {m n e d : ℕ} {ζ : 𝓞 L}
  {x : A → 𝓞 L}

omit [IsGalois ℚ L] in
lemma rules (hz : IsPrimitiveRoot ζ (2^(d+3)))
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (hn : n+2 = 2^(d+3)*m) (hq : Q.ramificationIdx ℤ = e) (i : A) :
    (∀ ρ τ : Q.inertia Gal(L/ℚ), tag Q e m x (ρ • τ • i) = tag Q e m x (τ • ρ • i)) ∧
    (∀ ρ : Q.inertia Gal(L/ℚ), ρ.val • ζ^2 = ζ^2 → tag Q e m x (ρ • i) = tag Q e m x i) ∧
    Bound (Q.inertia Gal(L/ℚ)) (tag Q e m x) i (2*2^d) := by
  obtain ⟨c,k,hk⟩ := formula hz hr he hn hq i
  constructor
  · intro ρ τ
    obtain ⟨u,_,hu⟩ := action hz ρ.val
    obtain ⟨v,_,hv⟩ := action hz τ.val
    rw [← mul_smul,← mul_smul,hk,hk,Subgroup.coe_mul,Subgroup.coe_mul,mul_smul,mul_smul]
    simp only [smul_pow',hu,hv,← pow_mul]
    rw [mul_left_comm u v]
  constructor
  · intro ρ hρ
    have h := hk 1
    rw [one_smul,Subgroup.coe_one,one_smul] at h
    rw [hk,hρ,h]
  let F := Ideal.Quotient.mk (Q^(e+1))
  have hZ : F (ζ^2)^(2*(2*2^d)) = 1 := by
    rw [← map_pow,← pow_mul,show 2*(2*(2*2^d))=2^(d+3) by ring,hz.pow_eq_one,map_one]
  apply bounded (fun t => (Ideal.Quotient.mk Q (x i), c+t^k)) (by positivity) hZ
  intro ρ
  obtain ⟨u,hu,hρ⟩ := action hz ρ.val
  refine ⟨u,hu,?_⟩
  rw [hk,smul_pow',hρ,← pow_mul ζ u,mul_comm u,pow_mul ζ 2]
  simp only [F,map_pow]

omit [IsGalois ℚ L] in
lemma central (hz : IsPrimitiveRoot ζ (2^(d+3)))
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (hn : n+2 = 2^(d+3)*m) (hq : Q.ramificationIdx ℤ = e)
    {i : A} (hi : 1-x i ∈ Q) {ρ : Q.inertia Gal(L/ℚ)} {u : ℕ} (hu : ρ.val • ζ^2 = (ζ^2)^u) :
    tag Q e m x (ρ • i) = ((tag Q e m x i).1,(tag Q e m x i).2^u) := by
  obtain ⟨k,hk⟩ := digits hq (by omega : 0 < d+2) (root_unit hz)
    (by rw [minus_one hz,neg_add_cancel]; exact Ideal.zero_mem _) ((accuracy hn hq hr i).2.2 hi)
  rw [← pow_mul ζ,mul_comm k,pow_mul ζ] at hk
  have ht := SunLift.preserves ρ _ hk
  rw [smul_sub,smul_pow',smul_pow',smul_pow',hu,← he,← pow_mul (ζ^2),mul_comm u,pow_mul (ζ^2)] at ht
  unfold tag
  apply Prod.ext
  · change Ideal.Quotient.mk Q (x (ρ.val • i)) = _
    rw [he]
    exact Ideal.Quotient.eq.mpr (ρ.prop _)
  change Ideal.Quotient.mk (Q^(e+1)) ((x (ρ.val • i)^m)^2) = Ideal.Quotient.mk (Q^(e+1)) ((x i^m)^2)^u
  rw [Ideal.Quotient.eq.mpr ht,map_pow _ _ u,← Ideal.Quotient.eq.mpr hk]
end SunPairs
end

/- Strata -/
section
namespace SunPairs
open SunSpiral SunNewton SunTower NumberField Finset MulAction
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  [MulAction Gal(L/ℚ) A] {m n e d : ℕ} {ζ : 𝓞 L}
  {x : A → 𝓞 L}

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] in
lemma levels (hm : ¬2 ∣ m) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hn : n+2 = 2^(d+3)*m) (hq : Q.ramificationIdx ℤ = e) (hpos : 0 < e)
    (ha : ((n+2)*(n+2-1)).factorization 2 = d+3) (i : A) :
    ord Q (1-x i) < e ∧
    (2^(d+2)*ord Q (1-x i) = e → 1-x i ∈ Q ∧ orderOf (tag Q e m x i).2 = 2^(d+2)) ∧
    (2^(d+2)*ord Q (1-x i) ≠ e → 1-x i ∈ Q → (tag Q e m x i).2^(2*2^d) = 1) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hi := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
  by_cases hx : 1-x i ∈ Q
  · have hw := hi.pos.mpr hx
    obtain ⟨r,hr',hr''⟩ := SunBinary.root_order (by omega) hpos le_rfl ha hq (hr i) hi hw
    have hz : r ≠ 0 := by
      rintro rfl
      simp [width] at hr''
      omega
    simp only [width,if_neg hz,show 2-1=1 by decide,mul_one] at hr''
    have hb : e ≤ 2^(d+2)*ord Q (1-x i) :=
      hr'' ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    have hpow : Exact Q (1-x i^m) (ord Q (1-x i)) := by
      have h := odd_power hm (accuracy hn hq hr i).1 (by simpa using Q.neg_mem hx) (SunTower.flip hi)
      rw [one_pow] at h
      rw [← neg_sub]
      simp only [Exact,neg_mem_iff]
      exact h
    refine ⟨hr'' ▸ lt_mul_of_one_lt_left hw (one_lt_pow₀ (by decide) hz),?_,?_⟩
    · intro h
      exact ⟨hx,(top hq (by omega : 0 < d+2) h hw hpow ((accuracy hn hq hr i).2.2 hx)).2⟩
    intro h _
    change Ideal.Quotient.mk (Q^(e+1)) ((x i^m)^2) ^ (2*2^d) = 1
    rw [← map_pow,← pow_mul,show 2*(2*2^d)=2^(d+2) by ring,
      ← map_one (Ideal.Quotient.mk (Q^(e+1)))]
    exact Ideal.Quotient.eq.mpr (lower hq (lt_of_le_of_ne hb (Ne.symm h)) hpow)
  have h0 := hi.unique (unit hx)
  rw [h0,mul_zero]
  exact ⟨hpos,fun h => (hpos.ne h).elim,fun _ h => (hx h).elim⟩
variable [Fintype A]

set_option maxHeartbeats 1000000 in
omit [IsGalois ℚ L] in
lemma partition (hz : IsPrimitiveRoot ζ (2^(d+3)))
    (hm : ¬2 ∣ m) (hc : Fintype.card A = n)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (hn : n+2 = 2^(d+3)*m) (hq : Q.ramificationIdx ℤ = e) (hpos : 0 < e)
    (ha : ((n+2)*(n+2-1)).factorization 2 = d+3) :
    Labels (Q.inertia Gal(L/ℚ)) (tag Q e m x) ∧
    ∀ i, 2^(d+2)*ord Q (1-x i) ≠ e → Outside Q x (tag Q e m x) (2^d) i := by
  have hxi (i) := (accuracy hn hq hr i).1
  have hm' (i) := unique_mate hq hm hc x hx hu hr ha hxi i
    (exact_ord Q (sub_ne_zero.mpr (hu i).symm)) (levels hm hu hr hn hq hpos ha i).1
  constructor
  · refine ⟨fun ρ _ _ h => eqv he ρ h,fun ρ τ i => (rules hz hr he hn hq i).1 ρ τ,?_⟩
    intro i j k hj hk hj' hk'
    obtain ⟨t,_,ht⟩ := hm' i
    exact (ht j hj hj').trans (ht k hk hk').symm
  intro i hi
  by_cases h : 1-x i ∈ Q
  · left
    apply bounded (fun y => ((tag Q e m x i).1,y)) (by positivity)
      ((levels hm hu hr hn hq hpos ha i).2.2 hi h)
    intro ρ
    obtain ⟨u,hu,hρ⟩ := action hz ρ.val
    refine ⟨u,hu,central hz hr he hn hq h ?_⟩
    rw [smul_pow',hρ,← pow_mul,mul_comm u,pow_mul]
  right
  refine ⟨(rules hz hr he hn hq i).2.2,?_⟩
  intro ρ j hj hj'
  have hne : 1-x (ρ • i) ∉ Q := by
    intro h'
    apply h
    have hh : x (ρ • i)-x i ∈ Q := by
      rw [show ρ • i = ρ.val • i from rfl,he]
      exact ρ.prop _
    simpa using Q.add_mem h' hh
  obtain ⟨k,hk,hunique⟩ := hm' (ρ • i)
  have h0 := (exact_ord Q (sub_ne_zero.mpr (hu (ρ • i)).symm)).unique (unit hne)
  rw [h0,add_zero] at hk
  rw [hunique j hj hj',hq]
  exact hk
end SunPairs
end

/- Local -/
section
namespace SunPairs
open SunSpiral Equiv Equiv.Perm Finset MulAction SunNewton SunTower NumberField
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype A]
    [MulAction Gal(L/ℚ) A] {n d m : ℕ} {ζ : 𝓞 L}

set_option maxHeartbeats 1800000 in
theorem small (hn : n+2 = 2^(d+3)*m) (hm : ¬2 ∣ m)
    (hz : IsPrimitiveRoot ζ (2^(d+3))) (hc : Fintype.card A = n)
    (x : A → 𝓞 L) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {((2:ℕ):ℤ)})] :
    ∃ σ : Q.inertia Gal(L/ℚ), (∃ j : A, σ • j ≠ j) ∧
      (univ.filter fun j : A => σ • j ≠ j).card ≤ 2^(d+2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by
    simpa using (inferInstance : Q.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}))
  let h := d+2
  have hh : 0 < h := by unfold h;omega
  let e := Q.ramificationIdx ℤ
  let I := Q.inertia Gal(L/ℚ)
  have hpos : 0 < e := (two rfl).pos.mpr (by
    simpa using (under_nat (p := 2) Q).mpr (dvd_refl _))
  have ha : ((n+2)*(n+2-1)).factorization 2 = h+1 := by
    have h2 : 2 ∣ n+2 := by rw [hn];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ n+2-1),add_zero,hn,
      Nat.factorization_mul (by positivity) (by intro h;exact hm (h ▸ dvd_zero 2)),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hm,add_zero,
      Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
  obtain ⟨b,hb,hb'⟩ := SunBinary.level_orbit (p := 2) le_rfl ha hc x hx hu he hr hh
    (by omega : h < h+1) Q
  simp only [width,if_neg hh.ne',show 2-1=1 by decide,mul_one] at hb hb'
  let O := orbit I b
  let t : Fin (2^h) ≃ O := (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard O).trans hb)).symm
  let f (i : Fin (2^h)) := (t i).val
  have hinj : Function.Injective f := Subtype.val_injective.comp t.injective
  have hf (i : A) : i ∈ Set.range f ↔ 2^h*ord Q (1-x i) = e := by
    rw [← hb' i]
    constructor
    · rintro ⟨j,rfl⟩;exact (t j).prop
    intro hi
    exact ⟨t.symm ⟨i,hi⟩,congrArg Subtype.val (t.apply_symm_apply ⟨i,hi⟩)⟩
  let π := t.symm.permCongrHom.toMonoidHom.comp (toPermHom I O)
  have hπ (σ : I) (i : Fin (2^h)) : f (π σ i) = σ • f i := by
    change (t (t.symm ((toPermHom I O σ) (t i)))).val = _
    rw [t.apply_symm_apply]
    rfl
  have htr (i j : Fin (2^h)) : ∃ σ : I, σ • f i = f j := by
    change f j ∈ orbit I (f i)
    rw [orbit_eq_iff.mpr (show f i ∈ orbit I b from (t i).prop)]
    exact (t j).prop
  have hxi (i : A) := (accuracy hn (Q := Q) rfl hr i).1
  obtain ⟨y,hy,hs⟩ := layer_rep hc x hx hu hr he ha hh rfl hpos hxi f hinj hf π hπ
  obtain ⟨σ,hk,hsy,hclose,hmax⟩ := SunPairs.choose hpos hy hz
  obtain ⟨F,ho⟩ := partition hz hm hc hx hu hr he hn rfl hpos ha
  refine confine he F f hinj π hπ htr
    (fun i hi => ho i (mt (hf i).mpr hi)) hk
    (fun i => (rules hz hr he hn rfl i).2.1 _ hclose) (hs σ hsy) ?_
  intro l hl i hi
  obtain ⟨u,hσu,hu'⟩ := hmax l hl
  obtain ⟨hc',ht⟩ := (levels hm hu hr hn rfl hpos ha (f i)).2.1 ((hf _).mp ⟨i,rfl⟩)
  have hπi := congrArg f hi
  rw [← map_pow,hπ] at hπi
  have hm' : (σ^(2^l)).val • ζ^2 = (ζ^2)^(u^(2^l)) := by
    rw [Subgroup.coe_pow,SunPairs.iterate hσu]
  have ht' := central hz hr he hn rfl hc' hm'
  rw [hπi] at ht'
  have horder : orderOf (tag Q e m x (f i)).2 = 2^(l+3) := by rw [ht,hl]
  exact half_period horder hu' (congrArg Prod.snd ht'.symm)
end SunPairs
end

/- Descend -/
section
namespace SunPairs
open NumberField Polynomial MulAction Finset
open scoped Classical
variable {K L A : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [IsGalois ℚ K] [IsGalois ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
  [Fintype A] [MulAction Gal(K/ℚ) A] {m n d : ℕ}

set_option maxHeartbeats 1300000 in
lemma descend (hn : n+2 = 2^(d+3)*m) (hm : ¬2 ∣ m)
    {ζ : 𝓞 L} (hz : IsPrimitiveRoot ζ (2^(d+3))) (hc : Fintype.card A = n)
    (x : A → 𝓞 K) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(K/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 K)+1)*x i - ((n+1 : ℕ) : 𝓞 K)) :
    ∃ σ : Gal(K/ℚ), (∃ j : A, σ • j ≠ j) ∧
      (univ.filter fun j : A => σ • j ≠ j).card ≤ 2^(d+2) := by
  let R : Gal(L/ℚ) →* Gal(K/ℚ) := AlgEquiv.restrictNormalHom K
  let : MulAction Gal(L/ℚ) A := MulAction.compHom A R
  let F := algebraMap (𝓞 K) (𝓞 L)
  let y := F ∘ x
  have hf : Function.Injective F := by
    intro i j h
    apply RingOfIntegers.coe_injective
    apply (algebraMap K L).injective
    exact congrArg (algebraMap (𝓞 L) L) h
  have hy (i : A) : y i ≠ 1 := by
    intro h
    exact hu i (hf (h.trans (map_one F).symm))
  have ye (σ : Gal(L/ℚ)) (i : A) : y (σ • i) = σ • y i := by
    change F (x (R σ • i)) = σ • F (x i)
    rw [he]
    apply RingOfIntegers.coe_injective
    exact σ.restrictNormal_commutes K (x i)
  have yr (i) : y i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y i - ((n+1 : ℕ) : 𝓞 L) := by
    simpa only [y,Function.comp_apply,map_pow,map_sub,map_mul,map_add,map_natCast,map_one] using congrArg F (hr i)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P := Ideal.span {((2 : ℕ) : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨σ,hσ,hσ'⟩ := small hn hm hz hc y (hf.comp hx) hy ye yr Q
  exact ⟨R σ.val,hσ,hσ'⟩

omit [NumberField K] [IsGalois ℚ K] [IsGalois ℚ L] [Algebra K L] [IsScalarTower ℚ K L] in
lemma primitive {q : ℕ} (hq : 0 < q) (hs : (cyclotomic q L).Splits) :
    ∃ ζ : 𝓞 L, IsPrimitiveRoot ζ q := by
  have hd : 0 < (cyclotomic q L).natDegree := by rw [natDegree_cyclotomic];exact Nat.totient_pos.mpr hq
  obtain ⟨z,hz⟩ := hs.exists_eval_eq_zero ((natDegree_pos_iff_degree_pos.mp hd).ne')
  let : NeZero q := ⟨hq.ne'⟩
  have hp : IsPrimitiveRoot z q := isRoot_cyclotomic_iff.mp hz
  let ζ : 𝓞 L := ⟨z,hp.isIntegral hq⟩
  exact ⟨ζ,IsPrimitiveRoot.of_map_of_injective (ζ := ζ) hp RingOfIntegers.coe_injective⟩
end SunPairs
end

/- Mixed -/
section
namespace SunPairs
open Polynomial OeisA217785 SunFamilies NumberField MulAction
open scoped Classical

set_option maxHeartbeats 2000000 in
theorem mixed : SunLinear.Mixed := by
  intro n a b ha hb _ hn _ f A G hi _
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' ha
  let K := f.SplittingField
  have hs : f.Separable := hi.separable
  let : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ K :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 K) * ((n+2 : ℕ) : 𝓞 K) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm

  let q := 2^(d+3)
  let g := f * cyclotomic q ℚ
  let L := g.SplittingField
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : Normal ℚ L := Polynomial.SplittingField.instNormal g
  let : IsGalois ℚ L := IsGalois.mk
  have hsplit : (g.map (algebraMap ℚ L)).Splits := SplittingField.splits g
  have hg : g.map (algebraMap ℚ L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr (mul_ne_zero hi.ne_zero (cyclotomic_ne_zero q ℚ))
  unfold g at hsplit hg
  rw [Polynomial.map_mul,map_cyclotomic] at hsplit hg
  have hf := hsplit.of_dvd hg (dvd_mul_right _ _)
  have hcy := hsplit.of_dvd hg (dvd_mul_left _ _)
  obtain ⟨ζ,hζ⟩ := primitive (by unfold q;positivity : 0 < q) hcy
  let φ := SplittingField.lift f hf
  let : Algebra K L := φ.toAlgebra
  let : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have hm : ¬2 ∣ 3^b := fun h => (show ¬2 ∣ 3 by decide) (Nat.prime_two.dvd_of_dvd_pow h)
  obtain ⟨σ,⟨j,hj⟩,hsup⟩ := descend hn hm hζ hc x hx hu he hr
  let g := toPermHom f.Gal A σ
  have hne : g ≠ 1 := fun h => hj (show g j = j by rw [h];rfl)
  refine ⟨g,⟨σ,rfl⟩,hne,?_⟩
  have hsupport : g.support = Finset.univ.filter (fun j : A => σ • j ≠ j) := by
    ext j
    rw [Equiv.Perm.mem_support,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
    rfl

  rw [hsupport,hn]
  have hsize : 3 ≤ 3^b := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 3) hb)
  calc
    4*(Finset.univ.filter (fun j : A => σ • j ≠ j)).card ≤ 4*2^(d+2) := by
      apply Nat.mul_le_mul_left
      convert hsup using 2
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    _ = 2^(d+3)*2 := by ring
    _ < 2^(d+3)*3^b := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

theorem all_support : SunLinear.Support := ⟨SunSpiral.pure,mixed⟩

theorem cycles (n a b : ℕ) (ha : 3 ≤ a) (he : n+2 = 2^a*3^b)
    (hp : (n+1).Prime) (hc : (b = 0 ∧ a.Prime) ∨ (0 < b ∧ a.Coprime b)) :
    Cycle n := SunLinear.last all_support n a b ha he hp hc
end SunPairs
end

/- SunSolved -/
section
namespace SunSolved
open OeisA217785 Polynomial

theorem conjecture_four (n : ℕ) (hn : 1 ≤ n) :
    (∀ p : ℕ, p.Prime → ¬ Irreducible ((polyS n).map (Int.castRingHom (ZMod p)))) ↔
      ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) :=
  SunLinear.conjecture_four SunPairs.all_support n hn

theorem infinite_iff (n : ℕ) (hn : 1 ≤ n) :
    {p : ℕ | p.Prime ∧ Irreducible ((polyS n).map (Int.castRingHom (ZMod p)))}.Infinite ↔
      ¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) := by
  refine ⟨?_,SunMirror.reduce_cycles SunPairs.cycles n hn⟩
  intro h he
  obtain ⟨p,hp,hi⟩ := h.nonempty
  exact (conjecture_four n hn).mpr he p hp hi
end SunSolved
end

theorem OMA.solution : type_of% @OeisA217785.conjecture_4 :=
  SunSolved.conjecture_four
