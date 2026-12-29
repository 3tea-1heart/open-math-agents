import OMAReductions.R_mo_49937_R1

-- Reduction mo-49937.R1.H1.R3 of step mo-49937.R1.H1
-- Credit: @dchaplinsky

namespace OMA.R_mo_49937_R1_H1_R3

/- Mike Bennett's question https://mathoverflow.net/questions/49937.
Credit: @chenyangsu for the definitions, @qtyan0721 for the degree-24
witness formulation and the suggestion to work over the Gaussian rationals.

We use only the translates of a binary class function. The finite
arithmetic input below has no upper bound on the field degree. The
group-theoretic part proves a quotient bound AND a lower bound of 1/8
on the proportion of nonzero values. We use Galois descent to transfer
an entire Frobenius class to the smaller field.
-/
open OMA.S_mo_49937
open scoped Classical NumberField Pointwise

-- Credit: @qtyan0721, support and discriminant lemmas from the merged sibling.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ba95e30d5bf092fcb3b6fdc7500e4c3d26a17222/reductions/mo-49937.R1.H1.R2.lean#L48-L371
section
open Finset WeierstrassCurve IsDedekindDomain.HeightOneSpectrum IsDiscreteValuationRing

lemma minimal_good {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [WeierstrassCurve.IsIntegral R W]
    (h : valuation K (maximalIdeal R) W.Δ = 1) : (W.minimal R).HasGoodReduction R := by
  let C := (W.exists_isMinimal R).choose
  have hi : WeierstrassCurve.IsIntegral R (C⁻¹ • W.minimal R) := by
    rw [show W.minimal R = C • W from rfl,inv_smul_smul]
    infer_instance
  have hmax := (IsMinimal.val_Δ_maximal (R:=R) (W:=W.minimal R)).2 hi
  have h0 : C⁻¹ • W.minimal R = W := inv_smul_smul C W
  simp only [h0,one_smul] at hmax
  have hu : (valuation_Δ_aux R W).val = 1 := (valuation_Δ_aux_eq_of_isIntegral R W).trans h
  have ht : valuation_Δ_aux R (W.minimal R) ≤ valuation_Δ_aux R W := by
    apply Subtype.coe_le_coe.mp
    rw [hu]
    exact (valuation_Δ_aux R (W.minimal R)).property
  refine (hasGoodReduction_iff _ _).mpr ⟨inferInstance,?_⟩
  rw [← valuation_Δ_aux_eq_of_isIntegral R (W.minimal R),le_antisymm ht (hmax ht),hu]

variable (E : WeierstrassCurve ℚ)


lemma lift_rat {p : ℕ} [Fact p.Prime] (q : ℚ) (h : q.den < p) :
    ∃ r : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] r = algebraMap ℚ ℚ_[p] q := by
  refine ⟨⟨(q:ℚ_[p]),Padic.norm_rat_le_one (Nat.not_dvd_of_pos_of_lt q.den_pos h)⟩,?_⟩
  change (q:ℚ_[p]) = algebraMap ℚ ℚ_[p] q
  simp

lemma unit_val {p : ℕ} [Fact p.Prime] (q : ℚ) (hq : q ≠ 0)
    (hd : q.den < p) (hn : (q⁻¹).den < p) :
    valuation ℚ_[p] (maximalIdeal ℤ_[p]) (algebraMap ℚ ℚ_[p] q) = 1 := by
  obtain ⟨r,hr⟩ := lift_rat q hd
  obtain ⟨u,hu⟩ := lift_rat q⁻¹ hn
  have h1 : r*u=1 := by
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    rw [map_mul,hr,hu,← map_mul,mul_inv_cancel₀ hq,map_one,map_one]
  rw [← hr,valuation_eq_one_iff_notMem]
  exact IsLocalRing.notMem_maximalIdeal.mpr (isUnit_iff_exists_inv.mpr ⟨u,h1⟩)

lemma good [E.IsElliptic] (p : ℕ) [Fact p.Prime] (h : (E.a₁.den + E.a₂.den + E.a₃.den + E.a₄.den + E.a₆.den + E.Δ.den + (E.Δ⁻¹).den) < p) :
    ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p] := by
  have hi : WeierstrassCurve.IsIntegral ℤ_[p] (E.baseChange ℚ_[p]) :=
    isIntegral_of_exists_lift _ (lift_rat E.a₁ (by omega)) (lift_rat E.a₂ (by omega))
      (lift_rat E.a₃ (by omega)) (lift_rat E.a₄ (by omega)) (lift_rat E.a₆ (by omega))
  refine minimal_good (R:=ℤ_[p]) _ ?_
  rw [baseChange,map_Δ]
  exact unit_val E.Δ E.isUnit_Δ.ne_zero (by omega) (by omega)

lemma support [E.IsElliptic] :
    ∃ S : Finset ℕ, ∀ p : ℕ, p ∈ S ↔ ∃ hp : p.Prime, 0 < @localConductorExponent E p ⟨hp⟩ := by
  let n := E.a₁.den + E.a₂.den + E.a₃.den + E.a₄.den + E.a₆.den + E.Δ.den + (E.Δ⁻¹).den
  refine ⟨(range (n+1)).filter (fun p => ∃ hp : p.Prime, 0 < @localConductorExponent E p ⟨hp⟩),?_⟩
  intro p
  rw [mem_filter,mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨hp,h⟩ := h
  let _ : Fact p.Prime := ⟨hp⟩
  by_contra! hh
  have he := good E p (show n < p by omega)
  exact h.ne' (by simp [localConductorExponent,he])
end

section
open Filter Finset Ideal
open scoped Topology nonZeroDivisors
variable (L : Type) [Field L] [NumberField L]

lemma place_iff {p : ℕ} (hp : p.Prime) (P : Ideal (𝓞 L)) :
    P ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L)) ↔ P.IsPrime ∧ (p : 𝓞 L) ∈ P := by
  have hi : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have : (Ideal.span {(p:ℤ)}).IsMaximal := hi.isMaximal_span_singleton
  have hn : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hi.ne_zero
  rw [IsDedekindDomain.mem_primesOverFinset_iff hn]
  constructor
  · rintro ⟨hP,hA⟩
    refine ⟨hP, ?_⟩
    have hu : (p : ℤ) ∈ P.under ℤ := hA.over ▸ Ideal.subset_span (Set.mem_singleton (p:ℤ))
    change algebraMap ℤ (𝓞 L) (p:ℤ) ∈ P at hu
    simpa using hu
  · rintro ⟨hP,hm⟩
    refine ⟨hP,⟨?_⟩⟩
    apply hi.isMaximal_span_singleton.eq_of_le Ideal.IsPrime.ne_top'
    rw [Ideal.span_singleton_le_iff_mem]
    change algebraMap ℤ (𝓞 L) (p : ℤ) ∈ P
    simpa using hm

lemma places_nonempty {p : ℕ} (hp : p.Prime) : ((IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L))).Nonempty := by
  have hi : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have : (Ideal.span {(p:ℤ)}).IsMaximal := hi.isMaximal_span_singleton
  obtain ⟨P,hP,hA⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 L) (Ideal.span {(p : ℤ)})
  refine ⟨P,(place_iff L hp P).mpr ⟨hP.isPrime,?_⟩⟩
  have hu : (p : ℤ) ∈ P.under ℤ := hA.over ▸ Ideal.subset_span (Set.mem_singleton (p:ℤ))
  change algebraMap ℤ (𝓞 L) (p:ℤ) ∈ P at hu
  simpa using hu

lemma place_prime {p : Nat.Primes} {P : Ideal (𝓞 L)} (hP : P ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p.val : ℤ)}) (𝓞 L))) :
    Prime P := by
  obtain ⟨hpr,hm⟩ := (place_iff L p.property P).mp hP
  apply Ideal.prime_of_isPrime _ hpr
  intro he
  rw [he,Ideal.mem_bot] at hm
  exact (Nat.cast_ne_zero.mpr p.property.ne_zero) hm

lemma has_prime {I : Ideal (𝓞 L)} (hI : I ≠ 1) :
    ∃ p : Nat.Primes, ∃ P ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p.val : ℤ)}) (𝓞 L)), P ∣ I := by
  have hn : absNorm I ≠ 1 := fun h => hI ((absNorm_eq_one_iff.mp h).trans Ideal.one_eq_top.symm)
  obtain ⟨p,hp,hpi⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨P,hP,hu,hd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I hpi
  have hm : (p:ℤ) ∈ P.under ℤ := by rw [hu]; exact Ideal.subset_span (by simp)
  change algebraMap ℤ (𝓞 L) (p:ℤ) ∈ P at hm
  exact ⟨⟨p,hp⟩,P,(place_iff L hp P).mpr ⟨hP.isPrime,by simpa using hm⟩,hd⟩

lemma base_max {p : ℕ} (hp : p.Prime) : (Ideal.span {(p:ℤ)}).IsMaximal :=
  (Int.prime_iff_natAbs_prime.mpr (show (p:ℤ).natAbs.Prime by simpa using hp)).isMaximal_span_singleton

lemma base_ne {p : ℕ} (hp : p.Prime) : Ideal.span {(p:ℤ)} ≠ ⊥ := by
  rw [ne_eq,Ideal.span_singleton_eq_bot]
  exact_mod_cast hp.ne_zero

variable [IsGalois ℚ L]
omit [IsGalois ℚ L] in
lemma above {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)} (hP : P ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L))) :
    P.IsPrime ∧ P.LiesOver (Ideal.span {(p:ℤ)}) := by
  have := base_max hp
  exact (IsDedekindDomain.mem_primesOverFinset_iff (base_ne hp) (𝓞 L)).mp hP

lemma deg_eq {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)} (hP : P ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L))) :
    (Ideal.span {(p:ℤ)}).inertiaDegIn (𝓞 L) = P.inertiaDeg ℤ := by
  obtain ⟨hpr,ho⟩ := above L hp hP
  exact Ideal.inertiaDegIn_eq_inertiaDeg _ P (L ≃ₐ[ℚ] L)

lemma deg_pos {p : ℕ} (hp : p.Prime) : 0 < (Ideal.span {(p:ℤ)}).inertiaDegIn (𝓞 L) := by
  obtain ⟨P,hP⟩ := places_nonempty L hp
  have := (above L hp hP).1
  rw [deg_eq L hp hP]
  exact Ideal.inertiaDeg_pos _ _

lemma norm_eq {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)} (hP : P ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L))) :
    Ideal.absNorm P = p ^ (Ideal.span {(p:ℤ)}).inertiaDegIn (𝓞 L) := by
  obtain ⟨hpr,ho⟩ := above L hp hP
  have := base_max hp
  have := Ideal.IsMaximal.of_liesOver_isMaximal P (Ideal.span {(p:ℤ)})
  rw [deg_eq L hp hP,← Ideal.inertiaDeg'_eq_inertiaDeg (Ideal.span {(p:ℤ)}) P]
  have : P.LiesOver (Ideal.span {(p:ℤ)}) := ho
  exact Ideal.absNorm_eq_pow_inertiaDeg' P hp

end

section
open Finset Ideal
open scoped nonZeroDivisors
variable (L : Type) [Field L] [NumberField L]

lemma ring_stable (g : (L ≃ₐ[ℚ] L)) {x : L} (hx : x ∈ (1:Submodule (𝓞 L) L)) :
    g x ∈ (1:Submodule (𝓞 L) L) := by
  obtain ⟨r,rfl⟩ := Submodule.mem_one.mp hx
  exact Submodule.mem_one.mpr ⟨g • r,rfl⟩

lemma dual_stable (g : (L ≃ₐ[ℚ] L)) {x : L} (hx : x ∈ Submodule.traceDual ℤ ℚ (1:Submodule (𝓞 L) L)) :
    g x ∈ Submodule.traceDual ℤ ℚ (1:Submodule (𝓞 L) L) := by
  refine Submodule.mem_traceDual.mpr fun y hy => ?_
  have ht := Submodule.mem_traceDual.mp hx (g.symm y) (ring_stable L g.symm hy)
  rw [Algebra.traceForm_apply,← Algebra.trace_eq_of_algEquiv g,map_mul,AlgEquiv.apply_symm_apply] at ht
  exact ht

lemma different_mem (x : (𝓞 L)) :
    x ∈ (differentIdeal ℤ (𝓞 L)) ↔ (x:L) ∈ (1:Submodule (𝓞 L) L) / Submodule.traceDual ℤ ℚ 1 := by
  rw [← coeSubmodule_differentIdeal ℤ ℚ (𝓞 L),IsLocalization.mem_coeSubmodule]
  refine ⟨fun h => ⟨x,h,rfl⟩,?_⟩
  rintro ⟨a,ha,h⟩
  have he : a = x := IsFractionRing.injective (𝓞 L) L h
  exact he ▸ ha

lemma stable (g : (L ≃ₐ[ℚ] L)) {x : (𝓞 L)} (hx : x ∈ (differentIdeal ℤ (𝓞 L))) : g • x ∈ (differentIdeal ℤ (𝓞 L)) := by
  rw [different_mem L,Submodule.mem_div_iff_forall_mul_mem] at hx ⊢
  intro y hy
  have h := ring_stable L g (hx _ (dual_stable L g.symm hy))
  rw [map_mul,AlgEquiv.apply_symm_apply] at h
  exact h

lemma scalar_dvd {m : ℕ} (hm : m ≠ 0) (h : (differentIdeal ℤ (𝓞 L)) ≤ Ideal.span {(m:(𝓞 L))}) : m ∣ (Module.finrank ℚ L) := by
  have h0 : Ideal.span {(m:(𝓞 L))} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot]
  have hi : (Ideal.span {(m:(𝓞 L))} : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr h0
  have he : (algebraMap ℚ L (m:ℚ)⁻¹) ∈ (Ideal.span {(m:(𝓞 L))} : FractionalIdeal (𝓞 L)⁰ L)⁻¹ := by
    refine (FractionalIdeal.mem_inv_iff hi).mpr ?_
    intro y hy
    obtain ⟨r,hr,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hr
    refine (FractionalIdeal.mem_one_iff _).mpr ⟨a,?_⟩
    rw [map_mul,map_inv₀,map_natCast,map_natCast,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm)]
  have ht : Algebra.trace ℚ L (algebraMap ℚ L (m:ℚ)⁻¹) ∈ (1:Submodule ℤ ℚ) :=
    (differentialIdeal_le_iff (K:=ℚ) (L:=L) h0).mp h
      (Submodule.mem_map.mpr ⟨_,he,rfl⟩)
  obtain ⟨r,hr⟩ := Submodule.mem_one.mp ht
  rw [Algebra.trace_algebraMap,nsmul_eq_mul,← div_eq_mul_inv,
    eq_div_iff (Nat.cast_ne_zero.mpr hm)] at hr
  change (r:ℚ) * (m:ℚ) = ((Module.finrank ℚ L):ℚ) at hr
  have hv : r * (m:ℤ) = ((Module.finrank ℚ L):ℤ) := by exact_mod_cast hr
  exact Int.natCast_dvd_natCast.mp ⟨r,by rw [mul_comm,hv]⟩

lemma conjugates {P : Ideal (𝓞 L)} {k : ℕ} (h : P ^ k ∣ (differentIdeal ℤ (𝓞 L))) (g : (L ≃ₐ[ℚ] L)) :
    (g • P) ^ k ∣ (differentIdeal ℤ (𝓞 L)) := by
  have he : g • P ^ k = (g • P) ^ k := Ideal.map_pow (MulSemiringAction.toRingHom _ _ g) _ _
  rw [← he,Ideal.dvd_iff_le]
  intro x hx
  exact mem_pointwise_smul_iff_inv_smul_mem.mpr ((Ideal.dvd_iff_le.mp h) (stable L g⁻¹ hx))

omit [NumberField L] in
lemma span_p (p : ℕ) : Ideal.map (algebraMap ℤ (𝓞 L)) (Ideal.span {(p:ℤ)}) = Ideal.span {(p:(𝓞 L))} := by
  rw [Ideal.map_span,Set.image_singleton]
  simp

variable [IsGalois ℚ L]
lemma exponent_dvd {p m : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)} (hP : P ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L)))
    (h : P ^ (P.ramificationIdx ℤ * m) ∣ (differentIdeal ℤ (𝓞 L))) : p ^ m ∣ (Module.finrank ℚ L) := by
  obtain ⟨h1,h2⟩ := above L hp hP
  have := base_max hp
  have hpr : Ideal.span {(p:ℤ)} ≠ 0 := base_ne hp
  have hmax {Q : Ideal (𝓞 L)} (hQ : Q ∈ ((Ideal.span {(p:ℤ)}).primesOver (𝓞 L)).toFinset) : Q.IsMaximal := by
    rw [Set.mem_toFinset] at hQ
    have := hQ.1
    have := hQ.2
    exact Ideal.IsMaximal.of_liesOver_isMaximal Q (Ideal.span {(p:ℤ)})
  apply scalar_dvd L (pow_ne_zero m hp.ne_zero)
  rw [← Ideal.dvd_iff_le,Nat.cast_pow,← Ideal.span_singleton_pow,← span_p,
    Ideal.map_algebraMap_eq_finsetProd_pow hpr,← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro I hI Q hQ hn
    have := hmax hI
    have := hmax hQ
    exact (Ideal.isCoprime_of_isMaximal hn).pow.pow
  · intro Q hQ
    rw [Set.mem_toFinset] at hQ
    have := hQ.1
    have := hQ.2
    have he := (Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p:ℤ)}) Q ((L ≃ₐ[ℚ] L))).symm.trans
      (Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p:ℤ)}) P ((L ≃ₐ[ℚ] L)))
    rw [← pow_mul,he]
    obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p:ℤ)}) P Q ((L ≃ₐ[ℚ] L))
    rw [← hg]
    exact conjugates L h g

lemma local_bound {p k : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)} (hP : P ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L)))
    (h : P ^ k ∣ (differentIdeal ℤ (𝓞 L))) : k < P.ramificationIdx ℤ * (((Module.finrank ℚ L)).factorization p + 1) := by
  by_contra! hn
  exact Nat.pow_succ_factorization_not_dvd (Module.finrank_pos (R:=ℚ) (M:=L)).ne' hp
    (exponent_dvd L hp hP ((pow_dvd_pow P hn).trans h))

omit [IsGalois ℚ L] in
lemma below {P : Ideal (𝓞 L)} (hP : Prime P) :
    ∃ p : Nat.Primes, P ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p.val : ℤ)}) (𝓞 L)) := by
  obtain ⟨p,Q,hQ,h⟩ := has_prime L (I:=P) (fun he => hP.not_isUnit (he ▸ isUnit_one))
  have hr := place_prime L (p:=p) hQ
  have he := associated_iff_eq.mp ((hr.dvd_prime_iff_associated hP).mp h)
  exact ⟨p,he ▸ hQ⟩

lemma rational_dvd {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)} (hP : P ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L)))
    (h : P ∣ (differentIdeal ℤ (𝓞 L))) : p ∣ (NumberField.discr L).natAbs := by
  have ha := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp h)
  rw [norm_eq L hp hP,NumberField.absNorm_differentIdeal L] at ha
  exact (dvd_pow_self p (deg_pos L hp).ne').trans ha

lemma per_prime {p k b : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)} (hP : P ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L)))
    (h : P ^ k ∣ (differentIdeal ℤ (𝓞 L))) (hb : p ∣ b) :
    P ^ k ∣ Ideal.span {(((Module.finrank ℚ L)*b:ℕ):(𝓞 L))} := by
  obtain ⟨h1,h2⟩ := above L hp hP
  have ha : P ^ P.ramificationIdx ℤ ∣ Ideal.span {(p:(𝓞 L))} := by
    rw [← span_p,Ideal.dvd_iff_le,← Ideal.ramificationIdx'_eq_ramificationIdx
      (Ideal.span {(p:ℤ)}) P (base_ne hp)]
    exact Ideal.le_pow_ramificationIdx'
  have hd : p ^ (((Module.finrank ℚ L)).factorization p + 1) ∣ (Module.finrank ℚ L)*b := by
    rw [pow_succ]
    exact mul_dvd_mul (Nat.ordProj_dvd _ _) hb
  apply (pow_dvd_pow P (local_bound L hp hP h).le).trans
  rw [pow_mul]
  apply (pow_dvd_pow_of_dvd ha _).trans
  rw [Ideal.span_singleton_pow,Ideal.dvd_span_singleton,Ideal.mem_span_singleton]
  exact_mod_cast (map_dvd (Nat.castRingHom (𝓞 L)) hd)

lemma different_dvd (b : ℕ) (hb : ∀ p : ℕ, p.Prime → p ∣ (NumberField.discr L).natAbs → p ∣ b) :
    (differentIdeal ℤ (𝓞 L)) ∣ Ideal.span {(((Module.finrank ℚ L)*b:ℕ):(𝓞 L))} := by
  have hn : (differentIdeal ℤ (𝓞 L)) ≠ 0 := differentIdeal_ne_bot
  refine (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hn).mpr fun P hP =>
    emultiplicity_le_emultiplicity_iff.mpr fun k hk => ?_
  by_cases ht : k = 0
  · simp [ht]
  obtain ⟨p,hp⟩ := below L hP
  have hd := rational_dvd L p.property hp ((dvd_pow_self P ht).trans hk)
  exact per_prime L p.property hp hk (hb _ p.property hd)

lemma discr_dvd (b : ℕ) (hb : ∀ p : ℕ, p.Prime → p ∣ (NumberField.discr L).natAbs → p ∣ b) :
    (NumberField.discr L).natAbs ∣ ((Module.finrank ℚ L)*b)^(Module.finrank ℚ L) := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp (different_dvd L b hb))
  rwa [NumberField.absNorm_differentIdeal L,Ideal.absNorm_span_natCast,
    NumberField.RingOfIntegers.rank] at hd

lemma discr_bound (S : Finset ℕ) (hs : ∀ p ∈ S, 1 ≤ p)
    (hn : (Module.finrank ℚ L) ≤ 24)
    (hu : ∀ p : ℕ, p.Prime → 2 < p → p ∉ S → ¬ p ∣ (NumberField.discr L).natAbs) :
    (NumberField.discr L).natAbs ≤ (48 * ∏ p ∈ S, p)^24 := by
  let R := ∏ p ∈ S, p
  have h0 : 0 < (Module.finrank ℚ L) := Module.finrank_pos
  have hr : 0 < R := Finset.prod_pos (fun p hp => hs p hp)
  have hb : ∀ p : ℕ, p.Prime → p ∣ (NumberField.discr L).natAbs → p ∣ 2*R := by
    intro p hp hd
    by_cases h2 : p = 2
    · rw [h2]; exact dvd_mul_right _ _
    have hm : p ∈ S := by
      by_contra h
      exact hu p hp (lt_of_le_of_ne hp.two_le (Ne.symm h2)) h hd
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hm) _
  refine (Nat.le_of_dvd (show 0 < ((Module.finrank ℚ L)*(2*R))^(Module.finrank ℚ L) by positivity)
    (discr_dvd L (2*R) hb)).trans ?_
  calc
    _ ≤ (24*(2*R))^(Module.finrank ℚ L) := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hn) _
    _ = (48*R)^(Module.finrank ℚ L) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by positivity : 0 < 48*R) hn
end

theorem size138 (G : Type) [Group G] [Finite G] (sm : Nat.card G ≤ 15)
    (six : ∀ g : G, g^6 = 1) : Nat.card G ≤ 12 := by
  have avoid (p : ℕ) (hp : p.Prime) (bad : ¬ p ∣ 6) : ¬ p ∣ Nat.card G := by
    intro hd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p (hp := ⟨hp⟩) hd
    exact bad (hx ▸ orderOf_dvd_of_pow_eq_one (six x))
  have h13 := avoid 13 (by decide) (by decide)
  have h7 := avoid 7 (by decide) (by decide)
  have h5 := avoid 5 (by decide) (by decide)
  omega

theorem orbitBound138 {G : Type} [Group G] [Finite G] (f : G → ZMod 2)
    (ne : ∃ g, f g ≠ 0) (H : Subgroup G)
    (dim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        (Set.range fun x : H => fun g : G => f (x.val*g))) ≤ 4) :
    Nat.card (Set.range fun x : H => fun g : G => f (x.val*g)) ≤ 15 := by
  let S := Set.range fun x : H => fun g : G => f (x.val*g)
  let V := Submodule.span (ZMod 2) S
  have sub : S ⊂ (V : Set (G → ZMod 2)) := by
    refine ⟨Submodule.subset_span, ?_⟩
    intro hs
    obtain ⟨x, hx⟩ := hs V.zero_mem
    obtain ⟨g, hg⟩ := ne
    apply hg
    simpa using congrFun hx (x.val⁻¹ * g)
  have small : Nat.card S < Nat.card V := Set.ncard_lt_ncard sub
  have bound : Nat.card V ≤ 2^4 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]
    exact Nat.pow_le_pow_right (by decide) dim
  change Nat.card S ≤ 15
  omega

theorem three138 {G : Type} [Group G] (H : Subgroup G) (f : G → ZMod 2)
    (rec : ∀ x ∈ H, ∃ t : ZMod 2, ∀ g, f (x^2*g) + f g = t * f (x*g))
    (x : G) (hx : x ∈ H) :
    (∀ g, f (x^2*g) = f g) ∨ (∀ g, f (x^3*g) = f g) := by
  obtain ⟨t,eq⟩ := rec x hx
  have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases two t with rfl|rfl
  · left
    intro g
    have h := eq g
    rw [zero_mul] at h
    exact (eq_neg_of_add_eq_zero_left h).trans (ZMod.neg_eq_self_mod_two _)
  · right
    intro g
    have h := eq g
    have step := eq (x*g)
    rw [one_mul] at h
    rw [one_mul,← mul_assoc,← pow_succ,← mul_assoc x x,← sq,← h,
      add_left_comm,add_eq_left] at step
    exact (eq_neg_of_add_eq_zero_left step).trans (ZMod.neg_eq_self_mod_two _)

theorem period138 {G : Type} [Group G] (H : Subgroup G) (f : G → ZMod 2)
    (rec : ∀ x ∈ H, ∃ t : ZMod 2, ∀ g, f (x^2*g) + f g = t * f (x*g)) :
    ∀ x ∈ H, ∀ g, f (x^6*g) = f g := by
  intro x hx g
  rcases three138 H f rec x hx with h|h
  · rw [show 6 = 2+2+2 by decide,pow_add,pow_add]
    simp only [mul_assoc,h]
  · rw [show 6 = 3+3 by decide,pow_add,mul_assoc,h,h]

theorem mass138 {G : Type} [Group G] [Finite G] (H : Subgroup G) (f : G → ZMod 2)
    (ne : ∃ g, f g ≠ 0)
    (dim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range fun x : H => fun g : G => f (x.val*g))) ≤ 4)
    (ix : H.index = 2) : Nat.card G ≤ 8 * Nat.card {g : G // f g ≠ 0} := by
  obtain ⟨a,ha⟩ := ne
  let row (x : H) (g : G) := f (x.val*g)
  obtain ⟨ι,i,inj,sp,li⟩ := exists_linearIndependent' (ZMod 2) row
  have : Finite ι := Finite.of_injective i inj
  let := Fintype.ofFinite ι
  have size : Nat.card ι ≤ 4 := by
    rw [Nat.card_eq_fintype_card,← finrank_span_eq_card li,sp]
    exact dim
  have hit (b : H) : ∃ j : ι, f ((i j).val * (b.val*a)) ≠ 0 := by
    by_contra! h
    have mem : row b⁻¹ ∈ Submodule.span (ZMod 2) (Set.range (row ∘ i)) := by
      rw [sp]
      exact Submodule.subset_span ⟨_,rfl⟩
    have zero : row b⁻¹ (b.val*a) = 0 := by
      refine Submodule.span_induction (p := fun r _ => r (b.val*a) = 0) ?_ rfl ?_ ?_ mem
      · rintro _ ⟨j,rfl⟩
        exact h j
      · intro r s _ _ hr hs
        simp only [Pi.add_apply,hr,hs,add_zero]
      · intro c r _ hr
        simp only [Pi.smul_apply,hr,smul_zero]
    exact ha (by simpa [row] using zero)
  choose j hj using hit
  let enc (b : H) : ι × {g : G // f g ≠ 0} :=
    (j b,⟨(i (j b)).val * (b.val*a),hj b⟩)
  have unique : Function.Injective enc := by
    intro b c eq
    have first : j b = j c := congrArg Prod.fst eq
    have second : (i (j b)).val * (b.val*a) = (i (j c)).val * (c.val*a) :=
      congrArg (fun t => t.2.val) eq
    rw [first] at second
    exact Subtype.ext (mul_right_cancel (mul_left_cancel second))
  have card := Nat.card_le_card_of_injective enc unique
  rw [Nat.card_prod] at card
  rw [← H.index_mul_card,ix]
  exact (Nat.mul_le_mul_left 2 (card.trans (Nat.mul_le_mul_right _ size))).trans
    (by rw [← Nat.mul_assoc])

/-- The kernel can be taken to be the left stabilizer of the trace bit,
intersected with the subgroup of index two. -/
theorem quot138 {G : Type} [Group G] [Finite G] (H : Subgroup G) (f : G → ZMod 2)
    (ne : ∃ g, f g ≠ 0) (ix : H.index = 2)
    (cl : ∀ a g, f (a*g*a⁻¹) = f g)
    (rec : ∀ x ∈ H, ∃ t : ZMod 2, ∀ g, f (x^2*g) + f g = t * f (x*g))
    (dim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range fun x : H => fun g : G => f (x.val*g))) ≤ 4) :
    ∃ N : Subgroup G, N.Normal ∧ N ≤ H ∧ N.index ≤ 24 ∧
      ∀ x ∈ N, ∀ g, f (x*g) = f g := by
  let N : Subgroup G :=
    { carrier := {x | x ∈ H ∧ ∀ g, f (x*g) = f g}
      one_mem' := ⟨H.one_mem,fun g => by rw [one_mul]⟩
      mul_mem' := by
        intro x y hx hy
        exact ⟨H.mul_mem hx.1 hy.1,fun g => by rw [mul_assoc,hx.2,hy.2]⟩
      inv_mem' := by
        intro x hx
        refine ⟨H.inv_mem hx.1,fun g => ?_⟩
        exact (hx.2 (x⁻¹*g)).symm.trans (by rw [mul_inv_cancel_left]) }
  have normal : N.Normal := by
    constructor
    intro x hx a
    refine ⟨(Subgroup.normal_of_index_eq_two ix).conj_mem _ hx.1 _,fun g => ?_⟩
    calc
      _ = f (a*(x*(a⁻¹*g*a))*a⁻¹) := by congr 1; group
      _ = f g := by rw [cl,hx.2]; simpa only [inv_inv] using cl a⁻¹ g
  have sub : N ≤ H := fun _ h => h.1
  refine ⟨N,normal,sub,?_,fun _ h => h.2⟩
  let R := N.subgroupOf H
  let row : H → G → ZMod 2 := fun x g => f (x.val*g)
  let proj : Set.range row → H ⧸ R :=
    fun r => QuotientGroup.mk (Classical.choose r.property)
  have sur : Function.Surjective proj := by
    intro q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    let r : Set.range row := ⟨row x,x,rfl⟩
    let y := Classical.choose r.property
    have same : row y = row x := Classical.choose_spec r.property
    refine ⟨r,QuotientGroup.eq.mpr ?_⟩
    refine ⟨(y⁻¹*x).property,fun g => ?_⟩
    change f (y.val⁻¹*x.val*g) = _
    have e : f (y.val*(g*y.val⁻¹)) = f (x.val*(g*y.val⁻¹)) :=
      congrFun same _
    calc
      _ = f (y.val*(y.val⁻¹*x.val*g)*y.val⁻¹) := (cl _ _).symm
      _ = f (x.val*(g*y.val⁻¹)) := by congr 1; group
      _ = f g := by rw [← e,← mul_assoc,cl]
  have : R.Normal := normal.subgroupOf H
  have six : ∀ q : H ⧸ R, q^6 = 1 := by
    intro q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    change (QuotientGroup.mk' R x)^6 = 1
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨(x^6).property,period138 H f rec _ x.property⟩
  have bd : N.relIndex H ≤ 12 := size138 (H ⧸ R)
    ((Nat.card_le_card_of_surjective proj sur).trans (orbitBound138 f ne H dim)) six
  rw [← Subgroup.relIndex_mul_index sub,ix]
  omega

theorem fixed138 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (N : Subgroup (L ≃ₐ[ℚ] L)) (normal : N.Normal) (bound : N.index ≤ 24)
    (f : (L ≃ₐ[ℚ] L) → ZMod 2) (fix : ∀ x ∈ N, ∀ g, f (x*g) = f g)
    (nonzero : ∃ g, f g ≠ 0) :
    ∃ (K : IntermediateField ℚ L) (_ : NumberField K) (_ : IsGalois ℚ K),
      Module.finrank ℚ K ≤ 24 ∧ (NumberField.discr K).natAbs ∣ (NumberField.discr L).natAbs ∧
      ∃ s : K ≃ₐ[ℚ] K, ∀ g : L ≃ₐ[ℚ] L, AlgEquiv.restrictNormalHom K g = s → f g ≠ 0 := by
  let K := IntermediateField.fixedField N
  have gal : IsGalois ℚ K := IsGalois.of_fixedField_normal_subgroup N
  have fixed : K.fixingSubgroup = N := IntermediateField.fixingSubgroup_fixedField N
  obtain ⟨a,ha⟩ := nonzero
  refine ⟨K,inferInstance,gal,?_,?_,AlgEquiv.restrictNormalHom K a,?_⟩
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index,fixed]
    exact bound
  · exact Int.natAbs_dvd_natAbs.mpr (NumberField.discr_dvd_discr K L)
  · intro g h
    have mem : g*a⁻¹ ∈ N := by
      rw [← fixed,← K.restrictNormalHom_ker,MonoidHom.mem_ker,map_mul,map_inv]
      exact mul_inv_eq_one.mpr h
    have eq := fix _ mem a
    rw [inv_mul_cancel_right] at eq
    exact eq.symm ▸ ha

theorem ringCard138 {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime)
    (Q : Ideal R) (pr : Q.IsPrime) (mem : (p : R) ∈ Q) :
    Nat.card (ℤ ⧸ Q.under ℤ) = p := by
  have pi : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have ho : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff pr.ne_top pi).mpr (by simpa using mem)
  rw [← ho.over, Int.card_ideal_quot]

open scoped NumberField in
theorem unique138 (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    {p : ℕ} (hp : p.Prime) (hu : ¬ p ∣ (NumberField.discr F).natAbs)
    (P : Ideal (𝓞 F)) (pr : P.IsPrime) (mem : (p : 𝓞 F) ∈ P)
    (s t : F ≃ₐ[ℚ] F) (fr : ∀ z : 𝓞 F, s • z - z^p ∈ P)
    (fr' : ∀ z : 𝓞 F, t • z - z^p ∈ P) : s = t := by
  have pi : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have nd : ¬ (p : ℤ) ∣ NumberField.discr F := by
    rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  have un : Algebra.IsUnramifiedAt ℤ P :=
    (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F) pi).mp nd P pr (by simpa using mem)
  have fs : IsArithFrobAt ℤ s P := by
    intro z
    rw [ringCard138 hp P pr mem]
    exact fr z
  have ft : IsArithFrobAt ℤ t P := by
    intro z
    rw [ringCard138 hp P pr mem]
    exact fr' z
  have he := fs.eq_of_isUnramifiedAt ft P.primeCompl_le_nonZeroDivisors
  have gal := IsGaloisGroup.of_isFractionRing (F ≃ₐ[ℚ] F) ℤ (𝓞 F) ℚ F
  have := gal.faithful
  exact eq_of_smul_eq_smul fun (z : 𝓞 F) => DFunLike.congr_fun he z

open scoped NumberField in
theorem lift138 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (K : IntermediateField ℚ L) [NumberField K] [IsGalois ℚ K] {p : ℕ}
    (hp : p.Prime) (hu : ¬ p ∣ (NumberField.discr K).natAbs) (s : K ≃ₐ[ℚ] K)
    (P : Ideal (𝓞 K)) (pr : P.IsPrime) (mem : (p : 𝓞 K) ∈ P)
    (fr : ∀ z : 𝓞 K, s • z - z^p ∈ P) :
    ∃ (g : L ≃ₐ[ℚ] L) (Q : Ideal (𝓞 L)), AlgEquiv.restrictNormalHom K g = s ∧
      Q.IsPrime ∧ (p : 𝓞 L) ∈ Q ∧ ∀ z : 𝓞 L, g • z - z^p ∈ Q := by
  obtain ⟨Q, hQ, hP⟩ :=
    P.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 L)
      (by rw [NumberField.RingOfIntegers.ker_algebraMap_eq_bot]; exact bot_le)
  have memQ : (p : 𝓞 L) ∈ Q := by
    rw [← hP, Ideal.mem_comap, map_natCast] at mem
    exact mem
  have hne : Q ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at memQ
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) memQ
  have fin : Finite (𝓞 L ⧸ Q) := Q.finiteQuotientOfFreeOfNeBot hne
  have gal := IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ (𝓞 L) ℚ L
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) Q
  have gf : ∀ z : 𝓞 L, g • z - z^p ∈ Q := by
    intro z
    have hz := hg z
    rw [ringCard138 hp Q hQ memQ] at hz
    exact hz
  refine ⟨g, Q, ?_, hQ, memQ, gf⟩
  refine unique138 K hp hu P pr mem _ s ?_ fr
  intro z
  have compat : algebraMap (𝓞 K) (𝓞 L) (AlgEquiv.restrictNormalHom K g • z) =
      g • algebraMap (𝓞 K) (𝓞 L) z := by
    apply NumberField.RingOfIntegers.coe_injective
    exact AlgEquiv.restrictNormal_commutes g K (z : K)
  rw [← hP, Ideal.mem_comap, map_sub, map_pow, compat]
  exact gf _

theorem min138 {Γ : Type} (P : Γ → Prop) (T : Γ → ℤ_[2])
    (ne : ∃ g, P g ∧ T g ≠ 0) :
    ∃ (d : ℕ) (t : Γ → ℤ_[2]), (∀ g, P g → T g = 2^d*t g) ∧
      (∀ g, ¬ P g → t g = 0) ∧ (∃ g, PadicInt.toZMod (t g) ≠ 0) := by
  classical
  have dvd (z : ℤ_[2]) (hz : z ≠ 0) (k : ℕ) : 2^k ∣ z ↔ k ≤ z.valuation := by
    simpa only [Ideal.mem_span_singleton,Nat.cast_ofNat] using
      PadicInt.mem_span_pow_iff_le_valuation z hz k
  have ex : ∃ d : ℕ, ∃ g, P g ∧ T g ≠ 0 ∧ (T g).valuation = d := by
    obtain ⟨g,hg,hz⟩ := ne
    exact ⟨_,g,hg,hz,rfl⟩
  let d := Nat.find ex
  have divide (g : Γ) : ∃ u : ℤ_[2], (P g → T g = 2^d*u) ∧ (¬ P g → u = 0) := by
    by_cases h : P g
    · have hdiv : 2^d ∣ T g := by
        by_cases z : T g = 0
        · rw [z]
          exact dvd_zero _
        · exact (dvd _ z _).mpr (Nat.find_min' ex ⟨g,h,z,rfl⟩)
      obtain ⟨u,hu⟩ := hdiv
      exact ⟨u,fun _ => hu,fun nh => (nh h).elim⟩
    · exact ⟨0,fun hg => (h hg).elim,fun _ => rfl⟩
  choose t ht hz using divide
  obtain ⟨g,hg,nz,val⟩ := Nat.find_spec ex
  refine ⟨d,t,ht,hz,g,?_⟩
  intro zero
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton,Nat.cast_ofNat] at zero
  have higher : 2^(d+1) ∣ T g := by
    rw [ht g hg,pow_succ]
    exact mul_dvd_mul_left _ zero
  have le := (dvd _ nz _).mp higher
  rw [val] at le
  exact Nat.not_succ_le_self d le

theorem equal138 {d : ℕ} {a b : ℤ_[2]}
    (eq : (2:ℤ_[2])^(d+1) ∣ 2^d*a - 2^d*b) :
    PadicInt.toZMod a = PadicInt.toZMod b := by
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton,Nat.cast_ofNat]
  rw [pow_succ,← mul_sub] at eq
  exact (mul_dvd_mul_iff_left (pow_ne_zero d (by norm_num : (2:ℤ_[2]) ≠ 0))).mp eq

/-- For the nonvanishing implication only one scalar perturbation is needed. -/
theorem open138 {Γ : Type} [Group Γ] (J : Subgroup Γ) (ix : J.index = 2)
    (ρ : Γ →* Matrix (Fin 2) (Fin 2) ℤ_[2])
    (opn : ∃ d : ℕ, ∀ A : Matrix (Fin 2) (Fin 2) ℤ_[2],
      ∃ g ∈ J, ρ g = 1 + ((2:ℤ_[2])^d) • A) :
    ∃ g, g ∉ J ∧ Matrix.trace (ρ g) ≠ 0 := by
  obtain ⟨x,hx⟩ : ∃ x, x ∉ J := by
    by_contra! h
    have e : J = ⊤ := top_unique fun g _ => h g
    simp [e] at ix
  by_cases ne : Matrix.trace (ρ x) ≠ 0
  · exact ⟨x,hx,ne⟩
  obtain ⟨d,hd⟩ := opn
  obtain ⟨g,hg,e⟩ := hd (ρ (x⁻¹))
  refine ⟨x*g,fun h => hx ((J.mul_mem_cancel_right hg).mp h),?_⟩
  rw [map_mul,e,mul_add,mul_one,mul_smul_comm,← map_mul,mul_inv_cancel,map_one,
    Matrix.trace_add,not_ne_iff.mp ne,zero_add,Matrix.trace_smul,Matrix.trace_one]
  simp [smul_eq_mul]

theorem class138 {Γ G : Type} [Group Γ] [Group G] (π : Γ →* G)
    (onto : Function.Surjective π) (H : Subgroup G) (ix : H.index = 2)
    (ρ : Γ →* Matrix (Fin 2) (Fin 2) ℤ_[2]) (c : ℤ_[2]) (nz : c ≠ 0)
    (t : Γ → ℤ_[2]) (tr : ∀ g, π g ∉ H → Matrix.trace (ρ g) = c*t g)
    (zero : ∀ g, π g ∈ H → t g = 0)
    (f : G → ZMod 2) (bit : ∀ g, PadicInt.toZMod (t g) = f (π g)) :
    ∀ a g, f (a*g*a⁻¹) = f g := by
  have hn := Subgroup.normal_of_index_eq_two ix
  intro a g
  obtain ⟨x,rfl⟩ := onto a
  obtain ⟨y,rfl⟩ := onto g
  rw [← map_inv,← map_mul,← map_mul,← bit,← bit]
  have equiv : π (x*y*x⁻¹) ∈ H ↔ π y ∈ H := by
    rw [map_mul,map_mul,map_inv]
    refine ⟨fun h => ?_,fun h => hn.conj_mem _ h _⟩
    simpa [← mul_assoc] using hn.conj_mem _ h (π x)⁻¹
  congr 1
  by_cases h : π y ∈ H
  · rw [zero _ (equiv.mpr h),zero _ h]
  apply mul_left_cancel₀ nz
  rw [← tr _ (mt equiv.mp h),← tr _ h,map_mul,Matrix.trace_mul_comm,← map_mul,
      inv_mul_cancel_left]

theorem ch138 {Γ G : Type} [Group Γ] [Group G] (π : Γ →* G)
    (onto : Function.Surjective π) (H : Subgroup G)
    (ρ : Γ →* Matrix (Fin 2) (Fin 2) ℤ_[2]) (c : ℤ_[2]) (nz : c ≠ 0)
    (t : Γ → ℤ_[2]) (tr : ∀ g, π g ∉ H → Matrix.trace (ρ g) = c*t g)
    (zero : ∀ g, π g ∈ H → t g = 0) (f : G → ZMod 2)
    (bit : ∀ g, PadicInt.toZMod (t g) = f (π g)) :
    ∀ x ∈ H, ∃ a : ZMod 2, ∀ g, f (x^2*g) + f g = a * f (x*g) := by
  intro x hx
  obtain ⟨y, rfl⟩ := onto x
  have det : PadicInt.toZMod (ρ y).det = 1 := by
    have unit : ∀ a b : ZMod 2, a * b = 1 → a = 1 := by decide
    apply unit _ (PadicInt.toZMod (ρ y⁻¹).det)
    rw [← map_mul, ← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one,
      Matrix.det_one, map_one]
  refine ⟨PadicInt.toZMod (ρ y).trace, ?_⟩
  intro g
  obtain ⟨z, rfl⟩ := onto g
  have h₁ : π (y*z) ∈ H ↔ π z ∈ H := by
    rw [map_mul, H.mul_mem_cancel_left hx]
  have h₂ : π (y^2*z) ∈ H ↔ π z ∈ H := by
    rw [map_mul, map_pow, H.mul_mem_cancel_left (H.pow_mem hx 2)]
  have he : t (y^2*z) + (ρ y).det * t z = (ρ y).trace * t (y*z) := by
    by_cases hz : π z ∈ H
    · rw [zero _ (h₂.mpr hz), zero _ hz, zero _ (h₁.mpr hz), mul_zero, mul_zero, add_zero]
    · have ch : (ρ (y^2*z)).trace + (ρ y).det * (ρ z).trace =
          (ρ y).trace * (ρ (y*z)).trace := by
        simp only [map_mul, pow_two, Matrix.trace_fin_two, Matrix.det_fin_two,
          Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [tr _ (h₂.not.mpr hz), tr _ hz, tr _ (h₁.not.mpr hz)] at ch
      apply mul_left_cancel₀ nz
      calc
        _ = c*t (y^2*z) + (ρ y).det * (c*t z) := by ring
        _ = (ρ y).trace * (c*t (y*z)) := ch
        _ = _ := by ring
  have red := congrArg PadicInt.toZMod he
  simpa only [map_add, map_mul, det, one_mul, bit, map_pow] using red

theorem span138 {G : Type} [Group G] [Finite G] (H : Subgroup G) (f : G → ZMod 2)
    (v : Fin 4 → G → ZMod 2)
    (rep : ∀ h : H, ∃ c : Fin 4 → ZMod 2, ∀ g, f (h.val*g) = ∑ i, c i * v i g) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range fun x : H => fun g : G => f (x.val*g))) ≤ 4 := by
  let V := Submodule.span (ZMod 2) (Set.range v)
  have size : Module.finrank (ZMod 2) V ≤ 4 :=
    (finrank_range_le_card (R := ZMod 2) v).trans_eq (Fintype.card_fin 4)
  refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans size
  rintro _ ⟨h,rfl⟩
  obtain ⟨c,hc⟩ := rep h
  have eq : (fun g : G => f (h.val*g)) = ∑ i, c i • v i := by
    funext g
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hc]
  change (fun g : G => f (h.val*g)) ∈ V
  rw [eq]
  exact V.sum_mem fun i _ => V.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))

-- Independent residue rows have a right inverse. Lift that inverse entrywise.
-- The resulting square product has determinant 1 modulo 2, hence full rank over ℚ₂.
private theorem liftRank138 {ι J : Type} [Fintype ι] [Fintype J]
    (P : Matrix ι J ℤ_[2]) (ind : LinearIndependent (ZMod 2) (P.map PadicInt.toZMod).row) :
    Fintype.card ι ≤ (P.map PadicInt.Coe.ringHom).rank := by
  classical
  let A := P.map PadicInt.toZMod
  have full : A.rank = Fintype.card ι := ind.rank_matrix
  have sur : Function.Surjective A.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact full
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (show Function.Surjective A.mulVec from sur)
  choose c hc using fun j i => ZMod.ringHom_surjective PadicInt.toZMod (B j i)
  let C : Matrix J ι ℤ_[2] := Matrix.of c
  have red : C.map PadicInt.toZMod = B := Matrix.ext hc
  have one : PadicInt.toZMod (P*C).det = 1 := by
    rw [RingHom.map_det]
    change ((P*C).map PadicInt.toZMod).det = 1
    rw [Matrix.map_mul,red,hB,Matrix.det_one]
  have nz : (P*C).det ≠ 0 := by
    intro eq
    rw [eq,map_zero] at one
    exact zero_ne_one one
  have det : ((P*C).map PadicInt.Coe.ringHom).det ≠ 0 := by
    change (PadicInt.Coe.ringHom.mapMatrix (P*C)).det ≠ 0
    rw [← RingHom.map_det]
    exact PadicInt.coe_ne_zero.mpr nz
  rw [← Matrix.rank_of_det_ne_zero det,Matrix.map_mul]
  exact Matrix.rank_mul_le_left _ _

-- Taking a maximal independent subfamily gives a comparison of the two dimensions.
theorem rankReduction138 {ι J : Type} [Finite ι] [Finite J] (P : ι → J → ℤ_[2]) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range fun i j => PadicInt.toZMod (P i j))) ≤
    Module.finrank ℚ_[2] (Submodule.span ℚ_[2] (Set.range fun i j => (P i j : ℚ_[2]))) := by
  let v := fun i j => PadicInt.toZMod (P i j)
  obtain ⟨κ,a,inj,span,ind⟩ := exists_linearIndependent' (ZMod 2) v
  let : Finite κ := Finite.of_injective a inj
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite J
  let M : Matrix κ J ℤ_[2] := Matrix.of fun i j => P (a i) j
  have le := liftRank138 M ind
  rw [Matrix.rank_eq_finrank_span_row] at le
  rw [← span,finrank_span_eq_card ind]
  refine le.trans (Submodule.finrank_mono (Submodule.span_mono ?_))
  rintro _ ⟨i,rfl⟩
  exact ⟨a i,rfl⟩

theorem modspan138 {G : Type} [Group G] [Finite G] (H : Subgroup G) (f : G → ZMod 2)
    (P : H → G → ℤ_[2]) (red : ∀ h : H, ∀ g, PadicInt.toZMod (P h g) = f (h.val*g))
    (small : Module.finrank ℚ_[2] (Submodule.span ℚ_[2]
      (Set.range fun h g => (P h g : ℚ_[2]))) ≤ 4) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range fun x : H => fun g : G => f (x.val*g))) ≤ 4 := by
  have eq : (fun h g => PadicInt.toZMod (P h g)) = (fun h : H => fun g => f (h.val*g)) :=
    funext fun h => funext (red h)
  rw [← eq]
  exact (rankReduction138 P).trans small

theorem rank138 {Γ G : Type} [Group Γ] [Group G] [Finite G]
    (π : Γ →* G) (onto : Function.Surjective π) (H : Subgroup G)
    (ρ : Γ →* Matrix (Fin 2) (Fin 2) ℤ_[2]) (c : ℤ_[2]) (nz : c ≠ 0)
    (t : Γ → ℤ_[2]) (tr : ∀ g, π g ∉ H → Matrix.trace (ρ g) = c*t g)
    (zero : ∀ g, π g ∈ H → t g = 0)
    (f : G → ZMod 2) (bit : ∀ g, PadicInt.toZMod (t g) = f (π g)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range fun x : H => fun g : G => f (x.val*g))) ≤ 4 := by
  classical
  choose lift hl using onto
  let P := fun (x : H) (g : G) => t (lift x.val * lift g)
  apply modspan138 H f P
  · intro x g
    unfold P
    rw [bit,map_mul,hl,hl]
  -- Left translation by H preserves membership in H, so every row uses the same mask.
  let v := fun (ij : Fin 2 × Fin 2) (g : G) =>
    if g ∈ H then (0 : ℚ_[2]) else (ρ (lift g) ij.2 ij.1 : ℚ_[2])
  let V := Submodule.span ℚ_[2] (Set.range v)
  have size : Module.finrank ℚ_[2] V ≤ 4 :=
    (finrank_range_le_card (R := ℚ_[2]) v).trans_eq (by simp)
  refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans size
  rintro _ ⟨x,rfl⟩
  let a := fun ij : Fin 2 × Fin 2 => (ρ (lift x.val) ij.1 ij.2 : ℚ_[2])
  have eq : (c : ℚ_[2]) • (fun g => (P x g : ℚ_[2])) = ∑ ij, a ij • v ij := by
    funext g
    have mem : π (lift x.val * lift g) ∈ H ↔ g ∈ H := by
      rw [map_mul,hl,hl,H.mul_mem_cancel_left x.property]
    by_cases h : g ∈ H
    · simp [P,zero _ (mem.mpr h),v,h,Finset.sum_apply]
    have trace := (tr _ (mt mem.mp h)).symm
    rw [map_mul] at trace
    simp only [Pi.smul_apply,smul_eq_mul,P,← PadicInt.coe_mul,trace,Matrix.trace,
      Matrix.diag_apply,Matrix.mul_apply,PadicInt.coe_sum,
      Finset.sum_apply,Fintype.sum_prod_type,a,v,if_neg h]
  have scaled : (c : ℚ_[2]) • (fun g => (P x g : ℚ_[2])) ∈ V := by
    rw [eq]
    exact V.sum_mem fun ij _ => V.smul_mem _ (Submodule.subset_span (Set.mem_range_self ij))
  have undo := V.smul_mem (c : ℚ_[2])⁻¹ scaled
  rw [inv_smul_smul₀ (PadicInt.coe_ne_zero.mpr nz)] at undo
  exact undo

/-- A trace detector of index at most 24, nonzero on at least 1/8
of the elements. The input group need not be finite or profinite. -/
def H1 : Prop :=
  ∀ (Γ : Type) [Group Γ] (J : Subgroup Γ), J.index = 2 →
    ∀ ρ : Γ →* Matrix (Fin 2) (Fin 2) ℤ_[2],
    (∃ d : ℕ, ∀ A : Matrix (Fin 2) (Fin 2) ℤ_[2],
      ∃ g ∈ J, ρ g = 1 + ((2:ℤ_[2])^d) • A) →
    ∃ m : ℕ, 0 < m ∧ ∀ (G : Type) [Group G] [Finite G] (π : Γ →* G),
      Function.Surjective π →
      (∀ a b, π a = π b → (a ∈ J ↔ b ∈ J) ∧
        (2:ℤ_[2])^m ∣ Matrix.trace (ρ a) - Matrix.trace (ρ b)) →
      ∃ (N : Subgroup G) (f : G → ZMod 2),
        N.Normal ∧ N.index ≤ 24 ∧ (∀ x ∈ N, ∀ g, f (x*g) = f g) ∧
        (∀ a g, f (a*g*a⁻¹) = f g) ∧ (∃ g, f g ≠ 0) ∧
        Nat.card G ≤ 8 * Nat.card {g : G // f g ≠ 0} ∧
        ∀ g, f (π g) ≠ 0 → g ∉ J ∧ Matrix.trace (ρ g) ≠ 0

/-- Arithmetic input only. Use the 2-adic representation, with J the
subgroup fixing i. At each precision use the field generated by i
and the corresponding torsion. There is no degree or size bound. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ HasCM E →
    ∃ (Γ : Type) (_ : Group Γ) (J : Subgroup Γ)
      (ρ : Γ →* Matrix (Fin 2) (Fin 2) ℤ_[2]),
      J.index = 2 ∧
      (∃ d : ℕ, ∀ A : Matrix (Fin 2) (Fin 2) ℤ_[2],
        ∃ g ∈ J, ρ g = 1 + ((2:ℤ_[2])^d) • A) ∧
      ∀ m : ℕ, 0 < m →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
        (π : Γ →* (L ≃ₐ[ℚ] L)),
        Function.Surjective π ∧
        (∀ a b, π a = π b → (a ∈ J ↔ b ∈ J) ∧
          (2:ℤ_[2])^m ∣ Matrix.trace (ρ a) - Matrix.trace (ρ b)) ∧
        ∀ (p : ℕ) (hp : p.Prime), 2 < p → @localConductorExponent E p ⟨hp⟩ = 0 →
          (¬ p ∣ (NumberField.discr L).natAbs) ∧
          ∀ (g : L ≃ₐ[ℚ] L) (Q : Ideal (𝓞 L)), Q.IsPrime → (p : 𝓞 L) ∈ Q →
            (∀ z : 𝓞 L, g • z - z^p ∈ Q) →
            ∃ a : Γ, π a = g ∧ (a ∉ J ↔ p % 4 = 3) ∧
              Matrix.trace (ρ a) = (E.LFunction p : ℤ_[2])


theorem done138 : H1 := by
  intro Γ _ J ix ρ opn
  obtain ⟨d,t,tr,off,u,hu⟩ :=
    min138 (fun g => g ∉ J) (fun g => Matrix.trace (ρ g)) (open138 J ix ρ opn)
  refine ⟨d+1,Nat.succ_pos d,?_⟩
  intro G _ _ π onto level
  let H := J.map π
  have hj (g : Γ) : π g ∈ H ↔ g ∈ J := by
    refine ⟨?_,fun h => Subgroup.mem_map.mpr ⟨g,h,rfl⟩⟩
    intro h
    obtain ⟨a,ha,e⟩ := Subgroup.mem_map.mp h
    exact (level a g e).1.mp ha
  have jx : H.index = 2 := by
    have ker : π.ker ≤ J := by
      intro g h
      have e : π g = 1 := h
      exact (level g 1 (e.trans (map_one π).symm)).1.mpr J.one_mem
    exact (J.index_map_eq onto ker).trans ix
  have zero (g : Γ) (h : π g ∈ H) : t g = 0 := off g (not_not.mpr ((hj g).mp h))
  have te (g : Γ) (h : π g ∉ H) : Matrix.trace (ρ g) = 2^d*t g :=
    tr g (mt (hj g).mpr h)
  let f (g : G) := PadicInt.toZMod (t (Classical.choose (onto g)))
  have bit (g : Γ) : PadicInt.toZMod (t g) = f (π g) := by
    let a := Classical.choose (onto (π g))
    have ea : π a = π g := Classical.choose_spec (onto (π g))
    change _ = PadicInt.toZMod (t a)
    by_cases h : π g ∈ H
    · rw [zero g h,zero a (ea.symm ▸ h)]
    have div := (level _ _ ea.symm).2
    rw [te g h,te a (by rwa [ea])] at div
    exact equal138 div
  have nz : (2:ℤ_[2])^d ≠ 0 := pow_ne_zero _ (by norm_num)
  have ne : ∃ g, f g ≠ 0 := ⟨π u,by rwa [← bit]⟩
  have cl := class138 π onto H jx ρ _ nz t te zero f bit
  have recurrence := ch138 π onto H ρ _ nz t te zero f bit
  have dim := rank138 π onto H ρ _ nz t te zero f bit
  obtain ⟨N,normal,_,bound,fix⟩ := quot138 H f ne jx cl recurrence dim
  refine ⟨N,f,normal,bound,fix,cl,ne,mass138 H f ne dim jx,?_⟩
  intro g h
  have nn : t g ≠ 0 := by
    intro e
    exact h (by rw [← bit,e,map_zero])
  have out : g ∉ J := fun m => nn (zero g ((hj g).mpr m))
  exact ⟨out,by rw [tr g out]; exact mul_ne_zero nz nn⟩

theorem main : H1 → H2 → OMA.R_mo_49937_R1.H1 := by
  intro small arith E _ hn
  obtain ⟨Γ,hΓ,J,ρ,ix,opn,level⟩ := arith E hn
  obtain ⟨m,hm,detect⟩ := small Γ J ix ρ opn
  obtain ⟨L,hL,nL,gl,π,onto,compat,good⟩ := level m hm
  obtain ⟨N,f,normal,bound,fix,_,nonzero,_,trace⟩ := detect _ π onto compat
  obtain ⟨K,nK,gK,deg,dvd,s,all⟩ := fixed138 L N normal bound f fix nonzero
  obtain ⟨S,hs⟩ := support E
  have pos (p : ℕ) (h : p ∈ S) : 1 ≤ p := by
    obtain ⟨hp,_⟩ := (hs p).mp h
    exact hp.pos
  have clean (p : ℕ) (hp : p.Prime) (hb : p ∉ S) :
      @localConductorExponent E p ⟨hp⟩ = 0 := by
    by_contra e
    exact hb ((hs p).mpr ⟨hp,Nat.pos_of_ne_zero e⟩)
  have disc (p : ℕ) (hp : p.Prime) (h2 : 2 < p) (hb : p ∉ S) :
      ¬ p ∣ (NumberField.discr K).natAbs :=
    fun h => (good p hp h2 (clean p hp hb)).1 (h.trans dvd)
  refine ⟨S,hs,K,inferInstance,nK,gK,deg,discr_bound K S pos deg disc,s,?_⟩
  rintro p hp h2 hb ⟨P,pr,mem,fr⟩
  have fr' (z : 𝓞 K) : s • z - z^p ∈ P := by
    obtain ⟨w,hw,e⟩ := fr z
    exact (show w = s • z - z^p from Subtype.ext e) ▸ hw
  obtain ⟨g,Q,gs,q,qp,frob⟩ := lift138 L K hp (disc p hp h2 hb) s P pr mem fr'
  obtain ⟨a,ga,sign,atp⟩ := (good p hp h2 (clean p hp hb)).2 g Q q qp frob
  have h := trace a (ga.symm ▸ all g gs)
  refine ⟨sign.mp h.1,fun e => h.2 ?_⟩
  rw [atp,e,Int.cast_zero]

end OMA.R_mo_49937_R1_H1_R3
