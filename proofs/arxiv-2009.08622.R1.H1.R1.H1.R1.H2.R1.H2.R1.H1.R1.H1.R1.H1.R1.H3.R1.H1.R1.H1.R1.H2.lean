import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Cubic constant field case (`L = k(T)`, `k` a cubic number field, `O` = integral closure of `ℤ`
in `L`) of the ramification step.  We take `N₂ = 1`.
H1: `O` is a Dedekind domain (it is the ring of integers of `k`).
H2: Gauss valuation: each prime of `O` over `p` extends to a valuation of `L` that is at most
one on elements integral over `ℤ[T]`, one on integer polynomials nonzero mod `p`, and equal to
the adic valuation on `O`.
Proof here: `c = e v²` with `e` a Gauss `p`-unit gives `w(e) = 1`, so `z = y² c` has an even
count at every prime over `p`; the Dedekind factorization then gives `a` (half of the
`p`-part) and an integer `d` prime to `p` in the prime-to-`p` part.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

open Polynomial UniqueFactorizationMonoid
open OMA.S_arxiv_2009_08622

/-- Dedekind: in the cubic constant field case the integral closure of `ℤ` in `L` (the ring of
integers of the constant field `k`) is a Dedekind domain. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    g.roots = 0 →
    ¬ (∀ c : AdjoinRoot g, IsIntegral ℚ c → ∃ q : ℚ, c = algebraMap ℚ (AdjoinRoot g) q) →
    IsDedekindDomain (integralClosure ℤ (AdjoinRoot g))

/-- Gauss valuation: each prime `𝔭` of `O` over `p` extends to a valuation `w` of `L = k(T)`
that is at most one on elements integral over `ℤ[T]`, equal to one on integer polynomials
that are nonzero mod `p`, and equal to the `𝔭`-adic valuation on `O`. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    g.roots = 0 →
    ¬ (∀ c : AdjoinRoot g, IsIntegral ℚ c → ∃ q : ℚ, c = algebraMap ℚ (AdjoinRoot g) q) →
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∀ [IsDedekindDomain (integralClosure ℤ (AdjoinRoot g))] (p : ℕ), p.Prime →
      ∀ v : IsDedekindDomain.HeightOneSpectrum (integralClosure ℤ (AdjoinRoot g)),
        ((p : integralClosure ℤ (AdjoinRoot g)) ∈ v.asIdeal) →
        ∃ w : Valuation (AdjoinRoot g) (WithZero (Multiplicative ℤ)),
          (∀ x : AdjoinRoot g, φ.IsIntegralElem x → w x ≤ 1) ∧
          (∀ b : ℤ[X], b.map (Int.castRingHom (ZMod p)) ≠ 0 → w (φ b) = 1) ∧
          ∀ x : integralClosure ℤ (AdjoinRoot g), w (x : AdjoinRoot g) = v.intValuation x



lemma halve {α : Type*} [DecidableEq α] (s : Multiset α) (h : ∀ x ∈ s, Even (s.count x)) :
    ∃ H : Multiset α, s = H + H := by
  refine ⟨∑ x ∈ s.toFinset, (s.count x / 2) • ({x} : Multiset α), ?_⟩
  ext y
  rw [Multiset.count_add, Multiset.count_sum']
  simp only [Multiset.count_nsmul, Multiset.count_singleton]
  by_cases hy : y ∈ s
  · rw [Finset.sum_eq_single y]
    · simp only [if_true, mul_one]
      have := Nat.two_mul_div_two_of_even (h y hy); omega
    · intro b _ hb; simp [Ne.symm hb]
    · intro hy'; exact absurd (Multiset.mem_toFinset.mpr hy) hy'
  · rw [Multiset.count_eq_zero.mpr hy]
    have h0 : ∑ x ∈ s.toFinset, Multiset.count x s / 2 * (if y = x then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      have : b ≠ y := fun e => hy (e ▸ Multiset.mem_toFinset.mp hb)
      simp [Ne.symm this]
    rw [h0]

lemma assembly {O : Type*} [CommRing O] [IsDedekindDomain O] {_ : Algebra ℤ O}
    (p : ℕ) (hp1 : p ≠ 1) (z : O) (hz : z ≠ 0) (hzi : IsIntegral ℤ z)
    (hev : ∀ P ∈ normalizedFactors (Ideal.span {z}), (p : O) ∈ P →
      Even ((normalizedFactors (Ideal.span {z})).count P)) :
    ∃ (a : Ideal O) (d : ℕ), ¬ p ∣ d ∧
      Ideal.span {(d : O)} * Ideal.span {z} ≤ a ^ 2 ∧
      Ideal.span {(d : O)} * a ^ 2 ≤ Ideal.span {z} := by
  classical
  set I : Ideal O := Ideal.span {z} with hI
  have hI0 : I ≠ ⊥ := by rw [hI, Ne, Ideal.span_singleton_eq_bot]; exact hz
  set F := normalizedFactors I with hF
  set Fp := F.filter (fun P => (p : O) ∈ P) with hFp
  set Fq := F.filter (fun P => (p : O) ∉ P) with hFq
  obtain ⟨H, hH⟩ := halve Fp (by
    intro x hx
    rw [Multiset.mem_filter] at hx
    rw [hFp, Multiset.count_filter_of_pos (p := fun P => (p : O) ∈ P) hx.2]
    exact hev x hx.1 hx.2)
  have hprod : I = H.prod ^ 2 * Fq.prod := by
    rw [sq, ← Multiset.prod_add, ← hH, ← Multiset.prod_add, hFp, hFq, Multiset.filter_add_not,
      hF, Ideal.prod_normalizedFactors_eq_self hI0]
  have hcop : Fq.prod ⊔ Ideal.span {(p : O)} = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have h1 : Fq.prod ≤ m := le_trans le_sup_left hle
    have h2 : (p : O) ∈ m := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    obtain ⟨Q, hQ, hQm⟩ := (Ideal.IsPrime.multiset_prod_le hm.isPrime).mp h1
    rw [hFq, Multiset.mem_filter] at hQ
    have hQp : Prime Q := prime_of_normalized_factor Q hQ.1
    have hQ0 : Q ≠ ⊥ := hQp.ne_zero
    have : Q.IsPrime := Ideal.isPrime_of_prime hQp
    have hQmax : Q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hQ0
    have : Q = m := hQmax.eq_of_le hm.ne_top hQm
    exact hQ.2 (this ▸ h2)
  have hcomap : I.comap (algebraMap ℤ O) ≠ ⊥ :=
    Ideal.comap_ne_bot_of_integral_mem hz (Ideal.mem_span_singleton_self z)
      hzi
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcomap
  rw [Ideal.mem_comap, eq_intCast] at hn
  have hna : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn0
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hna p hp1
  have hnq : (n : O) ∈ Fq.prod := by
    have h' : (n : O) ∈ H.prod ^ 2 * Fq.prod := hprod ▸ hn
    exact le_trans Ideal.mul_le_inf inf_le_right h'
  have hpm : ((p ^ k * m : ℕ) : O) ∈ Fq.prod := by
    rw [← hkm]
    obtain ⟨r, hr⟩ : (n : ℤ) ∣ (n.natAbs : ℤ) := Int.dvd_natAbs.mpr dvd_rfl
    have : ((n.natAbs : ℕ) : O) = (n : O) * (r : O) := by
      have := congrArg (Int.cast : ℤ → O) hr
      rw [Int.cast_mul, Int.cast_natCast] at this
      exact this
    rw [this]
    exact Ideal.mul_mem_right _ _ hnq
  have hcop' : IsCoprime Fq.prod (Ideal.span {(p : O)} ^ k) :=
    IsCoprime.pow_right ((Ideal.isCoprime_iff_sup_eq).mpr hcop)
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.span_singleton_pow] at hcop'
  have h1 : (1 : O) ∈ Fq.prod ⊔ Ideal.span {(p : O) ^ k} := by
    rw [hcop']; exact Submodule.mem_top
  obtain ⟨j, hj, t, ht, hjt⟩ := Submodule.mem_sup.mp h1
  obtain ⟨o, rfl⟩ := Ideal.mem_span_singleton'.mp ht
  have hmem : (m : O) ∈ Fq.prod := by
    have e : (m : O) = m * j + o * ((p ^ k * m : ℕ) : O) := by
      push_cast
      linear_combination (-(m : O)) * hjt
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hj) (Ideal.mul_mem_left _ _ hpm)
  refine ⟨H.prod, m, hm, ?_, ?_⟩
  · calc Ideal.span {(m : O)} * I ≤ I := le_trans Ideal.mul_le_inf inf_le_right
      _ ≤ H.prod ^ 2 := by rw [hprod]; exact le_trans Ideal.mul_le_inf inf_le_left
  · rw [hprod, mul_comm]
    exact Ideal.mul_mono_right ((Ideal.span_singleton_le_iff_mem _).mpr hmem)


lemma val_one {L : Type*} [CommRing L] (w : Valuation L (WithZero (Multiplicative ℤ)))
    (e e' t : L) (hee : e * e' = 1) (ht : w t = 1) (h1 : w (t * e) ≤ 1) (h2 : w (t * e') ≤ 1) :
    w e = 1 := by
  rw [map_mul, ht, one_mul] at h1 h2
  have h3 : w e * w e' = 1 := by rw [← map_mul, hee, map_one]
  by_contra hne
  have hlt : w e < 1 := lt_of_le_of_ne h1 hne
  have : w e * w e' ≤ w e := mul_le_of_le_one_right' h2
  rw [h3] at this
  exact absurd (lt_of_le_of_lt this hlt) (lt_irrefl _)

lemma even_of_exp (n : ℕ) (s : WithZero (Multiplicative ℤ))
    (h : WithZero.exp (-(n : ℤ)) = s ^ 2) : Even n := by
  have hs : s ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at h
    exact WithZero.coe_ne_zero h
  rw [← WithZero.exp_log hs, ← WithZero.exp_nsmul] at h
  have := WithZero.exp_injective h
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at this
  refine ⟨(-(WithZero.log s)).toNat, ?_⟩
  omega

theorem main : H1 → H2 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 P hP g h0 hk φ
  have hD : IsDedekindDomain (integralClosure ℤ (AdjoinRoot g)) := h1 P hP h0 hk
  refine ⟨1, one_pos, ?_⟩
  intro c hc hcu p hp _ e e' v b hee hb hi hi' hcv
  have hdeg : g.degree = 3 := by
    show (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]).degree = 3
    compute_degree!
  have : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g (by rw [hdeg]; norm_num)
  have : @IsScalarTower ℤ ℚ (AdjoinRoot g) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      rw [eq_intCast (algebraMap ℤ ℚ), map_intCast, eq_intCast])
  obtain ⟨⟨y, hy⟩, hyc⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) c hc
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyc' : IsIntegral ℤ ((y : AdjoinRoot g) * c) := by
    have : IsIntegral ℤ (algebraMap ℤ (AdjoinRoot g) y * c) := by
      convert hyc using 1
      exact (Algebra.smul_def _ _).symm
    rwa [eq_intCast] at this
  have hyL : (y : AdjoinRoot g) = algebraMap ℚ (AdjoinRoot g) (y : ℚ) := (map_intCast _ _).symm
  have hzI : IsIntegral ℤ ((y : AdjoinRoot g) * ((y : AdjoinRoot g) * c)) := by
    refine IsIntegral.mul ?_ hyc'
    simpa using (isIntegral_algebraMap (R := ℤ) (A := AdjoinRoot g) (x := y))
  have hz : (y : AdjoinRoot g) * ((y : AdjoinRoot g) * c) ∈ integralClosure ℤ (AdjoinRoot g) := hzI
  have hcz : c = (y : AdjoinRoot g) * ((y : AdjoinRoot g) * c) * algebraMap ℚ (AdjoinRoot g) (1 / (y : ℚ)) ^ 2 := by
    have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hy0
    rw [hyL]
    calc c = algebraMap ℚ (AdjoinRoot g) ((y : ℚ) * y * (1 / y) ^ 2) * c := by
          rw [show (y : ℚ) * y * (1 / y) ^ 2 = 1 by field_simp, map_one, one_mul]
      _ = _ := by simp only [map_mul, map_pow]; ring
  set z := (y : AdjoinRoot g) * ((y : AdjoinRoot g) * c) with hzdef
  have hz0 : z ≠ 0 := by
    intro h0'
    rw [h0', zero_mul] at hcz
    rw [hcz] at hcu
    exact not_isUnit_zero hcu
  have hzO : (⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g)) ≠ 0 := by
    intro h'
    exact hz0 (congrArg Subtype.val h')
  have hspan : Ideal.span {(⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g))} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hzO
  obtain ⟨a, d, hd, hd1, hd2⟩ := assembly p hp.ne_one _ hzO (integralClosure.isIntegral _) (by
    intro Q hQ hpQ
    have hQp : Prime Q := prime_of_normalized_factor Q hQ
    let vv : IsDedekindDomain.HeightOneSpectrum (integralClosure ℤ (AdjoinRoot g)) :=
      ⟨Q, Ideal.isPrime_of_prime hQp, hQp.ne_zero⟩
    obtain ⟨w, hw1, hw2, hw3⟩ := h2 P hP h0 hk p hp vv hpQ
    have he : w e = 1 := val_one w e e' (φ b) hee (hw2 b hb) (hw1 _ hi) (hw1 _ hi')
    have hwz : w z = (w (y : AdjoinRoot g) * w v) ^ 2 := by
      rw [hzdef, hcv]
      simp only [map_mul, map_pow, he, one_mul]
      rw [mul_pow, ← mul_assoc, ← sq]
    have hval := hw3 ⟨z, hz⟩
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg vv hzO,
      Ideal.count_associates_factors_eq hspan (Ideal.isPrime_of_prime hQp) hQp.ne_zero] at hval
    have hval' : WithZero.exp (-((normalizedFactors
        (Ideal.span {(⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g))})).count Q : ℤ)) =
        (w (y : AdjoinRoot g) * w v) ^ 2 := by
      rw [← hwz, ← hval]
    exact even_of_exp _ _ hval')
  exact ⟨z, algebraMap ℚ (AdjoinRoot g) (1 / (y : ℚ)), hcz, hz, a, d, hd, hd1, hd2⟩
end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

namespace Child0

-- Credit: @bigdegenenergy

-- Proof: the integral closure of Z in L = K[θ]/(g) lies in the relative algebraic closure k of Q
-- in L. The image of T in L is transcendental over k, so Q-independent elements of k stay
-- independent over K = Q(T); hence [k : Q] <= [L : K] = 3. So k is a number field and the
-- integral closure of Z in L is the ring of integers of k, a Dedekind domain.

open Polynomial IntermediateField

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1


theorem aeval_eq {L : Type} [Field L] [Algebra ℚ L] [Algebra (RatFunc ℚ) L] (p : ℚ[X]) :
    algebraMap (RatFunc ℚ) L (algebraMap ℚ[X] (RatFunc ℚ) p) =
      aeval (algebraMap (RatFunc ℚ) L RatFunc.X) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial n a =>
    rw [aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
      RatFunc.algebraMap_X]
    congr 1
    exact RingHom.congr_fun (Subsingleton.elim
      (((algebraMap (RatFunc ℚ) L).comp (algebraMap ℚ[X] (RatFunc ℚ))).comp C) (algebraMap ℚ L)) a

theorem trans_t {L : Type} [Field L] [Algebra ℚ L] [Algebra (RatFunc ℚ) L] :
    Transcendental ℚ (algebraMap (RatFunc ℚ) L RatFunc.X) := by
  rintro ⟨p, hp, h⟩
  rw [← aeval_eq] at h
  have := (algebraMap (RatFunc ℚ) L).injective (h.trans (map_zero _).symm)
  exact hp (RatFunc.algebraMap_injective ℚ (this.trans (map_zero _).symm))

theorem alg_k {L : Type} [Field L] [Algebra ℚ L] :
    Algebra.IsAlgebraic ℚ (algebraicClosure ℚ L) := by
  convert algebraicClosure.isAlgebraic ℚ L
  all_goals first
    | rfl
    | exact Algebra.algebra_ext _ _ (fun r => RingHom.congr_fun (Subsingleton.elim (α := ℚ →+* (algebraicClosure ℚ L)) _ _) r)

theorem trans_k {L : Type} [Field L] [Algebra ℚ L] (t : L) (h : Transcendental ℚ t) :
    Transcendental (algebraicClosure ℚ L) t := by
  have := alg_k (L := L)
  have : IsScalarTower ℚ (algebraicClosure ℚ L) L :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact (Algebra.IsAlgebraic.transcendental_iff ℚ (algebraicClosure ℚ L)).mp h

theorem fd_alg {L : Type} [Field L] [Algebra ℚ L] [Algebra (RatFunc ℚ) L]
    [FiniteDimensional (RatFunc ℚ) L] : FiniteDimensional ℚ (algebraicClosure ℚ L) := by
  set t := algebraMap (RatFunc ℚ) L RatFunc.X with ht
  have h2 : Transcendental (algebraicClosure ℚ L) t := trans_k t trans_t
  letI : Algebra ℚ[X] L := ((algebraMap (RatFunc ℚ) L).comp (algebraMap ℚ[X] (RatFunc ℚ))).toAlgebra
  have : IsScalarTower ℚ[X] (RatFunc ℚ) L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hli : ∀ s : Finset (algebraicClosure ℚ L),
      (LinearIndependent ℚ fun i : s => (i : algebraicClosure ℚ L)) →
      s.card ≤ Module.finrank (RatFunc ℚ) L := by
    intro s hs
    have hK : LinearIndependent (RatFunc ℚ) fun i : s => ((i : algebraicClosure ℚ L) : L) := by
      rw [← LinearIndependent.iff_fractionRing ℚ[X] (RatFunc ℚ)]
      rw [Fintype.linearIndependent_iff] at hs ⊢
      intro g hg
      have hg' : ∑ i, aeval t (g i) * ((i : algebraicClosure ℚ L) : L) = 0 := by
        rw [← hg]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Algebra.smul_def]
        exact congrArg (· * _) (aeval_eq (g i)).symm
      set Q : (algebraicClosure ℚ L)[X] :=
        ∑ i, (g i).map (algebraMap ℚ (algebraicClosure ℚ L)) * C (i : algebraicClosure ℚ L)
        with hQ
      have hQ0 : Q = 0 := by
        by_contra hne
        apply h2
        refine ⟨Q, hne, ?_⟩
        rw [hQ, map_sum]
        rw [← hg']
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_mul, aeval_C, Polynomial.aeval_map_algebraMap]
        rfl
      intro i
      ext j
      have hc := congrArg (fun q => q.coeff j) hQ0
      simp only [hQ, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_map,
        Polynomial.coeff_zero] at hc
      have := hs (fun i => (g i).coeff j) (by
        rw [← hc]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        first
        | rfl
        | (apply Subtype.ext; simp [Algebra.smul_def, eq_ratCast])
        | (apply Subtype.ext; simp [Algebra.smul_def]; rfl))
      simpa using this i
    have := hK.fintype_card_le_finrank
    simpa using this
  have hr := rank_le hli
  rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
  exact lt_of_le_of_lt hr Cardinal.natCast_lt_aleph0

theorem dedekind_of_fd {L : Type} [Field L] [Algebra ℤ L] [Algebra ℚ L]
    [FiniteDimensional ℚ (algebraicClosure ℚ L)] : IsDedekindDomain (integralClosure ℤ L) := by
  have : @IsScalarTower ℤ ℚ L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  set k := algebraicClosure ℚ L
  have : @IsScalarTower ℤ k L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let f : integralClosure ℤ L →+* k :=
    { toFun := fun x => ⟨x.1, mem_algebraicClosure_iff'.mpr (x.2.tower_top)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (integralClosure ℤ L) k := f.toAlgebra
  have : @IsScalarTower ℤ (integralClosure ℤ L) k Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : IsIntegralClosure (integralClosure ℤ L) ℤ k :=
    { algebraMap_injective := by
        intro x y hxy
        exact Subtype.ext (congrArg (fun z : k => (z : L)) hxy)
      isIntegral_iff := by
        intro x
        constructor
        · intro hx
          have hx' : IsIntegral ℤ (x : L) :=
            (isIntegral_algebraMap_iff (algebraMap k L).injective).mpr hx
          exact ⟨⟨(x : L), hx'⟩, rfl⟩
        · rintro ⟨y, rfl⟩
          have hy : IsIntegral ℤ (y : L) := y.2
          exact (isIntegral_algebraMap_iff (algebraMap k L).injective).mp hy }
  have : @IsScalarTower ℤ ℚ k Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hfd : @Module.Finite ℚ k _ _ (@Algebra.toModule ℚ k _ _ DivisionRing.toRatAlgebra) := by
    convert ‹FiniteDimensional ℚ k›
    all_goals first
      | rfl
      | exact Subsingleton.elim _ _
      | (ext q x; exact (Rat.smul_def _ _).trans (Rat.smul_def _ _).symm)
  exact IsIntegralClosure.isDedekindDomain ℤ ℚ k (integralClosure ℤ L)

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1

theorem result : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro P hP g h0 hk
  have hdeg : g.natDegree = 3 := by
    show (X ^ 3 + C (OMA.S_arxiv_2009_08622.genericCurve P).a₄ * X +
      C (OMA.S_arxiv_2009_08622.genericCurve P).a₆ : (RatFunc ℚ)[X]).natDegree = 3
    compute_degree!
  have hirr : Irreducible g :=
    (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr h0
  have : Fact (Irreducible g) := ⟨hirr⟩
  have hg0 : g ≠ 0 := hirr.ne_zero
  have : FiniteDimensional (RatFunc ℚ) (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
  have := OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1.fd_alg (L := AdjoinRoot g)
  exact OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1.dedekind_of_fd

end Child0

namespace Child1

-- Credit: @bigdegenenergy

open Polynomial IntermediateField IsDedekindDomain WithZeroMulInt NNReal

-- Proof: L = K[θ]/(g) with K = Q(T) and a constant c of L not in Q. Then K(c) = L by degree
-- (3 is prime and c is not in K, since T is transcendental over the constants). So L is the
-- fraction field of O[T], O = integral closure of Z in L. The Gauss valuation of O[X] at the
-- prime v (max of the v-adic values of the coefficients, multiplicative by the Gauss lemma
-- Polynomial.gaussNorm_mul) extends to L. It is at most one on elements integral over Z[T],
-- one on integer polynomials that are nonzero mod p, and equal to v on O.

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2

namespace GaussKit

variable {O : Type*} [CommRing O] [IsDedekindDomain O] (v : HeightOneSpectrum O)

noncomputable def gv (f : O[X]) : WithZero (Multiplicative ℤ) :=
  f.support.sup (fun i => v.intValuation (f.coeff i))

theorem le_gv (f : O[X]) (i : ℕ) : v.intValuation (f.coeff i) ≤ gv v f := by
  by_cases hi : i ∈ f.support
  · exact Finset.le_sup (f := fun i => v.intValuation (f.coeff i)) hi
  · rw [Polynomial.notMem_support_iff.mp hi, map_zero]; exact zero_le

theorem gv_le_one (f : O[X]) : gv v f ≤ 1 :=
  Finset.sup_le (fun i _ => v.intValuation_le_one _)

theorem gv_C (x : O) : gv v (C x) = v.intValuation x := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    rw [Polynomial.coeff_C]
    split_ifs with h
    · exact le_rfl
    · rw [map_zero]; exact zero_le
  · have := le_gv v (C x) 0
    rwa [Polynomial.coeff_C_zero] at this

theorem hb2 : (1 : ℝ≥0) < 2 := by norm_num

theorem bridge (f : O[X]) :
    ((toNNReal (ne_zero_of_lt hb2) (gv v f) : ℝ≥0) : ℝ) =
      f.gaussNorm (v.intAdicAbv hb2) 1 := by
  have hmono : Monotone (fun m : WithZero (Multiplicative ℤ) =>
      ((toNNReal (ne_zero_of_lt hb2) m : ℝ≥0) : ℝ)) :=
    fun a b h => NNReal.coe_le_coe.mpr ((toNNReal_strictMono hb2).monotone h)
  unfold gaussNorm
  by_cases h : f.support.Nonempty
  · rw [dif_pos h, gv, ← Finset.sup'_eq_sup h]
    rw [Finset.apply_sup'_eq_sup'_comp h (fun m : WithZero (Multiplicative ℤ) =>
      ((toNNReal (ne_zero_of_lt hb2) m : ℝ≥0) : ℝ)) (fun x y => hmono.map_sup x y)]
    simp only [one_pow, mul_one]
    rfl
  · rw [dif_neg h]
    have hf : f = 0 := Polynomial.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    subst hf
    simp [gv]

theorem inj : Function.Injective (fun m : WithZero (Multiplicative ℤ) =>
      ((toNNReal (ne_zero_of_lt hb2) m : ℝ≥0) : ℝ)) :=
  NNReal.coe_injective.comp (toNNReal_strictMono hb2).injective

noncomputable def gval : Valuation O[X] (WithZero (Multiplicative ℤ)) where
  toFun := gv v
  map_zero' := by simp [gv]
  map_one' := by
    apply inj
    simp only
    rw [bridge, map_one, NNReal.coe_one, ← Polynomial.C_1, Polynomial.gaussNorm_C, map_one]
  map_mul' f g := by
    apply inj
    simp only
    rw [bridge, map_mul, NNReal.coe_mul, bridge, bridge,
      Polynomial.gaussNorm_mul (c := 1) (v.isNonarchimedean_intAdicAbv hb2) one_pos]
  map_add_le_max' f g := by
    apply Finset.sup_le
    intro i _
    rw [Polynomial.coeff_add]
    exact le_trans (v.intValuation.map_add _ _) (max_le_max (le_gv v f i) (le_gv v g i))

theorem gval_apply (f : O[X]) : gval v f = gv v f := rfl

theorem gv_ne_zero (f : O[X]) (hf : f ≠ 0) : gv v f ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, f.coeff i ≠ 0 := by
    by_contra h; push_neg at h; exact hf (Polynomial.ext h)
  intro h0
  have := le_gv v f i
  rw [h0] at this
  exact v.intValuation_ne_zero _ hi (le_antisymm this zero_le)

theorem gauss_ext (L : Type*) [CommRing L] [Algebra O[X] L] [IsFractionRing O[X] L] :
    ∃ w : Valuation L (WithZero (Multiplicative ℤ)),
      ∀ f : O[X], w (algebraMap O[X] L f) = gv v f := by
  have hS : nonZeroDivisors O[X] ≤ (gval v).supp.primeCompl := by
    intro f hf
    exact gv_ne_zero v f (nonZeroDivisors.ne_zero hf)
  exact ⟨(gval v).extendToLocalization hS L, fun f =>
    (Valuation.extendToLocalization_apply_map_apply _ hS L f).trans rfl⟩

end GaussKit

namespace KitB

theorem aeval_eq {L : Type} [Field L] [Algebra ℚ L] [Algebra (RatFunc ℚ) L] (p : ℚ[X]) :
    algebraMap (RatFunc ℚ) L (algebraMap ℚ[X] (RatFunc ℚ) p) =
      aeval (algebraMap (RatFunc ℚ) L RatFunc.X) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial n a =>
    rw [aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
      RatFunc.algebraMap_X]
    congr 1
    exact RingHom.congr_fun (Subsingleton.elim
      (((algebraMap (RatFunc ℚ) L).comp (algebraMap ℚ[X] (RatFunc ℚ))).comp C) (algebraMap ℚ L)) a

theorem trans_t {L : Type} [Field L] [Algebra ℚ L] [Algebra (RatFunc ℚ) L] :
    Transcendental ℚ (algebraMap (RatFunc ℚ) L RatFunc.X) := by
  rintro ⟨p, hp, h⟩
  rw [← aeval_eq] at h
  have := (algebraMap (RatFunc ℚ) L).injective (h.trans (map_zero _).symm)
  exact hp (RatFunc.algebraMap_injective ℚ (this.trans (map_zero _).symm))

theorem alg_k {L : Type} [Field L] [Algebra ℚ L] :
    Algebra.IsAlgebraic ℚ (algebraicClosure ℚ L) := by
  convert algebraicClosure.isAlgebraic ℚ L
  all_goals first
    | rfl
    | exact Algebra.algebra_ext _ _ (fun r => RingHom.congr_fun (Subsingleton.elim (α := ℚ →+* (algebraicClosure ℚ L)) _ _) r)

theorem trans_k {L : Type} [Field L] [Algebra ℚ L] (t : L) (h : Transcendental ℚ t) :
    Transcendental (algebraicClosure ℚ L) t := by
  have := alg_k (L := L)
  have : IsScalarTower ℚ (algebraicClosure ℚ L) L :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact (Algebra.IsAlgebraic.transcendental_iff ℚ (algebraicClosure ℚ L)).mp h

/-- a non-rational constant is not in `K = ℚ(T)`. -/
theorem not_mem_bot {L : Type} [Field L] [Algebra ℚ L] [Algebra (RatFunc ℚ) L]
    (c : L) (hc : IsIntegral ℚ c) (hcq : ∀ q : ℚ, c ≠ algebraMap ℚ L q) :
    c ∉ (⊥ : IntermediateField (RatFunc ℚ) L) := by
  rw [IntermediateField.mem_bot]
  rintro ⟨r, hr⟩
  set t := algebraMap (RatFunc ℚ) L RatFunc.X
  have hk := trans_k t trans_t
  set k := algebraicClosure ℚ L
  have : IsScalarTower ℚ k L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hck : c ∈ k := mem_algebraicClosure_iff'.mpr hc
  set ck : k := ⟨c, hck⟩
  have hrel : aeval t (RatFunc.num r) = c * aeval t (RatFunc.denom r) := by
    have hd0 : algebraMap ℚ[X] (RatFunc ℚ) (RatFunc.denom r) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)]
      exact RatFunc.denom_ne_zero r
    have e : algebraMap ℚ[X] (RatFunc ℚ) (RatFunc.num r) =
        r * algebraMap ℚ[X] (RatFunc ℚ) (RatFunc.denom r) := by
      rw [eq_comm, ← eq_div_iff hd0, RatFunc.num_div_denom]
    rw [← aeval_eq, ← aeval_eq, ← hr, ← map_mul, e]
  set Q : k[X] := (RatFunc.num r).map (algebraMap ℚ k) - C ck * (RatFunc.denom r).map (algebraMap ℚ k)
  have hQ : aeval t Q = 0 := by
    simp only [Q, map_sub, map_mul, aeval_C, Polynomial.aeval_map_algebraMap]
    rw [hrel]
    simp [ck]
  have hQ0 : Q ≠ 0 := by
    intro h0
    have hcoef := congrArg (fun q => q.coeff (RatFunc.denom r).natDegree) h0
    simp only [Q, coeff_sub, coeff_C_mul, coeff_map, coeff_zero] at hcoef
    rw [(RatFunc.monic_denom r).coeff_natDegree, map_one, mul_one, sub_eq_zero] at hcoef
    apply hcq ((RatFunc.num r).coeff (RatFunc.denom r).natDegree)
    have := congrArg (fun z : k => (z : L)) hcoef
    simp only [ck] at this
    rw [← this]
    exact (RingHom.congr_fun (Subsingleton.elim ((algebraMap k L).comp (algebraMap ℚ k)) (algebraMap ℚ L)) _)
  exact hk ⟨Q, hQ0, hQ⟩

/-- degree: `K⟮c⟯ = ⊤` -/
theorem adjoin_top {L : Type} [Field L] [Algebra ℚ L] [Algebra (RatFunc ℚ) L]
    [FiniteDimensional (RatFunc ℚ) L] (h3 : Module.finrank (RatFunc ℚ) L = 3)
    (c : L) (hc : IsIntegral ℚ c) (hcq : ∀ q : ℚ, c ≠ algebraMap ℚ L q) :
    (RatFunc ℚ)⟮c⟯ = ⊤ := by
  have hm := Module.finrank_mul_finrank (RatFunc ℚ) (RatFunc ℚ)⟮c⟯ L
  rw [h3] at hm
  have hd : Module.finrank (RatFunc ℚ) (RatFunc ℚ)⟮c⟯ ∣ 3 := ⟨_, hm.symm⟩
  rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hd) with h1 | h1
  · exfalso
    rw [IntermediateField.finrank_eq_one_iff, adjoin_simple_eq_bot_iff] at h1
    exact not_mem_bot c hc hcq h1
  · apply IntermediateField.eq_of_le_of_finrank_eq le_top
    rw [h1, IntermediateField.finrank_top', h3]


section frac
variable {L : Type} [Field L] [Algebra ℤ L] [Algebra ℚ L] [Algebra (RatFunc ℚ) L]

noncomputable def ev : (integralClosure ℤ L)[X] →+* L :=
  eval₂RingHom (algebraMap (integralClosure ℤ L) L) (algebraMap (RatFunc ℚ) L RatFunc.X)

theorem ev_inj : Function.Injective (ev (L := L)) := by
  have : @IsScalarTower ℤ ℚ L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  set k := algebraicClosure ℚ L
  have : IsScalarTower ℚ k L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ι : integralClosure ℤ L →+* k :=
    { toFun := fun x => ⟨x.1, mem_algebraicClosure_iff'.mpr (x.2.tower_top)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hι : Function.Injective ι := fun x y h => Subtype.ext (congrArg (fun z : k => (z : L)) h)
  refine (injective_iff_map_eq_zero (ev (L := L))).mpr ?_
  intro f hf
  by_contra hne
  apply trans_k (algebraMap (RatFunc ℚ) L RatFunc.X) trans_t
  refine ⟨f.map ι, (Polynomial.map_ne_zero_iff hι).mpr hne, ?_⟩
  rw [aeval_def, eval₂_map]
  exact hf

def Fr : Subfield L where
  carrier := {x | ∃ a s : (integralClosure ℤ L)[X], s ≠ 0 ∧ x * ev s = ev a}
  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
  one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨a, s, hs, hx⟩ ⟨a', s', hs', hy⟩
    refine ⟨a * s' + a' * s, s * s', mul_ne_zero hs hs', ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← hx, ← hy]; ring
  mul_mem' := by
    rintro x y ⟨a, s, hs, hx⟩ ⟨a', s', hs', hy⟩
    refine ⟨a * a', s * s', mul_ne_zero hs hs', ?_⟩
    rw [map_mul, map_mul, ← hx, ← hy]; ring
  neg_mem' := by
    rintro x ⟨a, s, hs, hx⟩
    exact ⟨-a, s, hs, by rw [map_neg, ← hx]; ring⟩
  inv_mem' := by
    rintro x ⟨a, s, hs, hx⟩
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨0, 1, one_ne_zero, by simp⟩
    have hes : ev s ≠ 0 := fun h => hs (ev_inj (h.trans (map_zero _).symm))
    have ha : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact (mul_ne_zero hx0 hes) hx
    refine ⟨s, a, ha, ?_⟩
    rw [← hx, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]

theorem rat_mem (q : ℚ) : algebraMap ℚ L q ∈ (Fr (L := L)) := by
  refine ⟨C (q.num : integralClosure ℤ L), C (q.den : integralClosure ℤ L), ?_, ?_⟩
  · rw [ne_eq, C_eq_zero]
    intro h
    have h' : ((q.den : integralClosure ℤ L) : L) = 0 := by rw [h]; rfl
    rw [show ((q.den : integralClosure ℤ L) : L) = algebraMap ℚ L (q.den : ℚ) by
      rw [map_natCast]; rfl] at h'
    have := (algebraMap ℚ L).injective (h'.trans (map_zero _).symm)
    exact q.den_nz (by exact_mod_cast this)
  · simp only [ev, coe_eval₂RingHom, eval₂_C, map_natCast, map_intCast]
    have := congrArg (algebraMap ℚ L) (Rat.mul_den_eq_num q)
    rwa [map_mul, map_natCast, map_intCast] at this

theorem t_mem : algebraMap (RatFunc ℚ) L RatFunc.X ∈ (Fr (L := L)) :=
  ⟨X, 1, one_ne_zero, by simp [ev]⟩

theorem K_mem (r : RatFunc ℚ) : algebraMap (RatFunc ℚ) L r ∈ (Fr (L := L)) := by
  have hpoly : ∀ p : ℚ[X], aeval (algebraMap (RatFunc ℚ) L RatFunc.X) p ∈ (Fr (L := L)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [aeval_monomial]
      exact mul_mem (rat_mem a) (pow_mem t_mem n)
  rw [← RatFunc.num_div_denom r, map_div₀, aeval_eq, aeval_eq]
  exact div_mem (hpoly _) (hpoly _)


theorem c_mem (c : L) (hc : IsIntegral ℚ c) : c ∈ (Fr (L := L)) := by
  have : @IsScalarTower ℤ ℚ L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  obtain ⟨⟨y, hy⟩, hyc⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) c hc
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyc' : IsIntegral ℤ ((y : L) * c) := by
    have key := @Algebra.smul_def ℤ L _ _ ‹Algebra ℤ L› y c
    rw [eq_intCast] at key
    rw [← key]
    exact hyc
  have hyc'' : (y : L) * c ∈ integralClosure ℤ L := hyc'
  refine ⟨C ⟨(y : L) * c, hyc''⟩, C (y : integralClosure ℤ L), ?_, ?_⟩
  · rw [ne_eq, C_eq_zero]
    intro h
    have h' : ((y : integralClosure ℤ L) : L) = 0 := by rw [h]; rfl
    rw [show ((y : integralClosure ℤ L) : L) = algebraMap ℚ L (y : ℚ) by
      rw [map_intCast]; rfl] at h'
    have := (algebraMap ℚ L).injective (h'.trans (map_zero _).symm)
    exact hy0 (by exact_mod_cast this)
  · simp only [ev, coe_eval₂RingHom, eval₂_C, map_intCast]
    show c * (y : L) = (y : L) * c
    ring

theorem frac_all [FiniteDimensional (RatFunc ℚ) L] (h3 : Module.finrank (RatFunc ℚ) L = 3)
    (c : L) (hc : IsIntegral ℚ c) (hcq : ∀ q : ℚ, c ≠ algebraMap ℚ L q) (x : L) :
    x ∈ (Fr (L := L)) := by
  let F : IntermediateField (RatFunc ℚ) L := (Fr (L := L)).toIntermediateField (fun r => K_mem r)
  have hle : (RatFunc ℚ)⟮c⟯ ≤ F := adjoin_simple_le_iff.mpr (c_mem c hc)
  rw [adjoin_top h3 c hc hcq] at hle
  exact hle (IntermediateField.mem_top (x := x))

theorem isFrac [FiniteDimensional (RatFunc ℚ) L] (h3 : Module.finrank (RatFunc ℚ) L = 3)
    (c : L) (hc : IsIntegral ℚ c) (hcq : ∀ q : ℚ, c ≠ algebraMap ℚ L q) :
    @IsFractionRing (integralClosure ℤ L)[X] _ L _ (ev (L := L)).toAlgebra := by
  letI : Algebra (integralClosure ℤ L)[X] L := (ev (L := L)).toAlgebra
  exact
  { map_units := fun y => IsUnit.mk0 _ (fun h =>
      nonZeroDivisors.ne_zero y.2 (ev_inj (h.trans (map_zero _).symm)))
    surj := fun z => by
      obtain ⟨a, s, hs, h⟩ := frac_all h3 c hc hcq z
      exact ⟨(a, ⟨s, mem_nonZeroDivisors_of_ne_zero hs⟩), h⟩
    exists_of_eq := fun {x y} h => ⟨1, by rw [ev_inj h]⟩ }

end frac

end KitB

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2

open OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2 in
theorem result : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro P hP g h0 hk φ _ p hp v hv
  have hdeg : g.natDegree = 3 := by
    show (X ^ 3 + C (OMA.S_arxiv_2009_08622.genericCurve P).a₄ * X +
      C (OMA.S_arxiv_2009_08622.genericCurve P).a₆ : (RatFunc ℚ)[X]).natDegree = 3
    compute_degree!
  have hirr : Irreducible g :=
    (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr h0
  haveI : Fact (Irreducible g) := ⟨hirr⟩
  have hg0 : g ≠ 0 := hirr.ne_zero
  haveI : FiniteDimensional (RatFunc ℚ) (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
  have h3 : Module.finrank (RatFunc ℚ) (AdjoinRoot g) = 3 := by
    rw [(AdjoinRoot.powerBasis hg0).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  push_neg at hk
  obtain ⟨c, hc, hcq⟩ := hk
  letI : Algebra (integralClosure ℤ (AdjoinRoot g))[X] (AdjoinRoot g) :=
    (KitB.ev (L := AdjoinRoot g)).toAlgebra
  haveI := KitB.isFrac h3 c hc (fun q h => hcq q h)
  obtain ⟨w, hw⟩ := GaussKit.gauss_ext v (AdjoinRoot g)
  have hφ : ∀ b : ℤ[X], φ b = algebraMap (integralClosure ℤ (AdjoinRoot g))[X] (AdjoinRoot g) (b.map (Int.castRingHom (integralClosure ℤ (AdjoinRoot g)))) := by
    have e : φ = (KitB.ev (L := AdjoinRoot g)).comp (Polynomial.mapRingHom (Int.castRingHom (integralClosure ℤ (AdjoinRoot g)))) := by
      apply Polynomial.ringHom_ext
      · intro a
        exact RingHom.congr_fun (RingHom.ext_int (φ.comp C)
          (((KitB.ev (L := AdjoinRoot g)).comp (Polynomial.mapRingHom
            (Int.castRingHom (integralClosure ℤ (AdjoinRoot g))))).comp C)) a
      · simp [φ, KitB.ev, AdjoinRoot.algebraMap_eq]
    intro b
    rw [e]
    rfl
  refine ⟨w, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, hq, hqx⟩ := hx
    have hle : ∀ b : ℤ[X], φ b ∈ w.integer := fun b => by
      rw [Valuation.mem_integer_iff, hφ, hw]
      exact GaussKit.gv_le_one _ _
    let ψ : ℤ[X] →+* w.integer := φ.codRestrict w.integer hle
    have hint : IsIntegral w.integer x := ⟨q.map ψ, hq.map ψ, by rw [eval₂_map]; exact hqx⟩
    exact (Valuation.integer.integers w).mem_of_integral hint
  · intro b hb
    rw [hφ, hw]
    apply le_antisymm (GaussKit.gv_le_one _ _)
    haveI : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨i, hi⟩ : ∃ i, ¬ (p : ℤ) ∣ b.coeff i := by
      by_contra hall
      push_neg at hall
      apply hb
      ext i
      rw [coeff_map, coeff_zero, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hall i
    have hcop : IsCoprime (p : ℤ) (b.coeff i) :=
      (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hi
    obtain ⟨u, t, hut⟩ := hcop
    have hnot : ((b.coeff i : ℤ) : integralClosure ℤ (AdjoinRoot g)) ∉ v.asIdeal := by
      intro hin
      have h1 : (u : integralClosure ℤ (AdjoinRoot g)) * (p : integralClosure ℤ (AdjoinRoot g)) + (t : integralClosure ℤ (AdjoinRoot g)) * ((b.coeff i : ℤ) : integralClosure ℤ (AdjoinRoot g)) = 1 := by
        have := congrArg (Int.cast : ℤ → integralClosure ℤ (AdjoinRoot g)) hut
        push_cast at this
        exact this
      apply v.isPrime.ne_top
      rw [Ideal.eq_top_iff_one, ← h1]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hv) (Ideal.mul_mem_left _ _ hin)
    have h1 : v.intValuation ((b.coeff i : ℤ) : integralClosure ℤ (AdjoinRoot g)) = 1 :=
      (v.intValuation_eq_one_iff_mem_primeCompl _).mpr hnot
    have := GaussKit.le_gv v (b.map (Int.castRingHom (integralClosure ℤ (AdjoinRoot g)))) i
    rw [coeff_map, eq_intCast, h1] at this
    exact this
  · intro x
    have e : (x : AdjoinRoot g) = algebraMap (integralClosure ℤ (AdjoinRoot g))[X] (AdjoinRoot g) (C x) := by
      show _ = KitB.ev (L := AdjoinRoot g) (C x)
      simp [KitB.ev]
    rw [e, hw, GaussKit.gv_C]

end Child1

theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 :=
  OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.main Child0.result Child1.result
