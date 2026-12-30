import OMAReductions.R_mo_49937_R1

-- Reduction mo-49937.R1.H1.R2 of step mo-49937.R1.H1
-- Credit: @qtyan0721
-- Developed with OpenAI Codex (GPT-6).
-- The statement and conductor conventions are those of @chenyangsu.
-- H1 only involves good reduction on geometric points. H2 concerns a
-- finite quotient of a group acting on 2-power torsion. Neither assumes
-- a discriminant bound, a prime in an interval, or a trace formula.

namespace OMA.R_mo_49937_R1_H1_R2

open OMA.S_mo_49937
open scoped Classical NumberField Pointwise

/-- Local reduction. Only the zero coefficient case needs Frobenius squared. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ HasCM E →
    ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p] →
      ∃ Q : Ideal (𝓞 (AlgebraicClosure ℚ)), Q.IsPrime ∧ (p : 𝓞 (AlgebraicClosure ℚ)) ∈ Q ∧
        (∀ g ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), ∀ n : ℕ,
          ∀ P : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point, (2^n:ℕ) • P = 0 →
            WeierstrassCurve.Affine.Point.map (W':=E.toAffine) g.toAlgHom P = P) ∧
        (p%4 = 3 → E.LFunction p = 0 → ∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          (∀ z : 𝓞 (AlgebraicClosure ℚ), g • z - z^p ∈ Q) →
          ∀ n : ℕ, ∀ P : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point, (2^n:ℕ) • P = 0 →
            WeierstrassCurve.Affine.Point.map (W':=E.toAffine) (g*g).toAlgHom P = -(p • P))

/-- A small quotient detecting nonscalar squares on geometric torsion.
The last condition applies to every lift of the conjugacy class. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ HasCM E →
    ∃ (i : AlgebraicClosure ℚ) (L : IntermediateField ℚ (AlgebraicClosure ℚ))
        (_ : NumberField L) (_ : IsGalois ℚ L),
      i^2 = -1 ∧ Module.finrank ℚ L ≤ 24 ∧
      (∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, g i = i →
        (∀ n : ℕ, ∀ P : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point, (2^n:ℕ) • P = 0 →
          WeierstrassCurve.Affine.Point.map (W':=E.toAffine) g.toAlgHom P = P) →
        AlgEquiv.restrictNormalHom L g = 1) ∧
      ∃ (j : 𝓞 L) (σ : L ≃ₐ[ℚ] L), j^2 = -1 ∧ σ • j = -j ∧
        ∀ g a : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
          AlgEquiv.restrictNormalHom L (a⁻¹*g*a) = σ →
          ∀ m : ℕ, ¬ ∀ n : ℕ, ∀ P : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point,
            (2^n:ℕ) • P = 0 →
            WeierstrassCurve.Affine.Point.map (W':=E.toAffine) (g*g).toAlgHom P = -(m • P)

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

lemma unramified {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 L)} [P.IsPrime] (hP : P ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L)))
    (h : ∀ g ∈ P.inertia ((L ≃ₐ[ℚ] L)), g = 1) : Algebra.IsUnramifiedAt ℤ P := by
  obtain ⟨h1,h2⟩ := above L hp hP
  have := base_max hp
  have ht : P.inertia ((L ≃ₐ[ℚ] L)) = ⊥ := (Subgroup.eq_bot_iff_forall _).mpr h
  apply Ideal.ramificationIdx_eq_one_iff.mp
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p:ℤ)}) P ((L ≃ₐ[ℚ] L)),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G:=(L ≃ₐ[ℚ] L)) (Ideal.span {(p:ℤ)}) P,ht]
  simp

lemma of_inertia (S : Finset ℕ) (hs : ∀ p ∈ S, 1 ≤ p) (hn : (Module.finrank ℚ L) ≤ 24)
    (hu : ∀ p : ℕ, p.Prime → 2 < p → p ∉ S → ∀ P ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L)), ∀ g ∈ P.inertia ((L ≃ₐ[ℚ] L)), g = 1) :
    (NumberField.discr L).natAbs ≤ (48 * ∏ p ∈ S, p)^24 := by
  refine discr_bound L S hs hn fun p hp h2 hS => ?_
  have hi : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  rw [← Int.natCast_dvd]
  apply (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) hi).mpr
  intro P pr hm
  have hP := (place_iff L hp P).mpr ⟨pr,by simpa using hm⟩
  exact unramified L hp hP (hu p hp h2 hS P hP)
end

lemma minus_i {A : Type*} [CommRing A] (P : Ideal A) [hP : P.IsPrime]
    (i : A) (hi : i^2 = -1)
    {p j : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hmem : (p : A) ∈ P)
    (hm : -i - i^(p^j) ∈ P) :
    p^j % 4 = 3 := by
  have hodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h2)
  have hodd' := Nat.odd_iff.mp (hodd.pow (n := j))
  by_contra h
  have he : p^j = 4 * (p^j / 4) + 1 := by omega
  have h4 : i ^ 4 = 1 := by rw [show 4 = 2*2 by rfl,pow_mul,hi]; norm_num
  rw [he,pow_add,pow_mul,h4,one_pow,one_mul,pow_one] at hm
  have ht : (2:A) ∈ P := by
    have hz : i*(-i-i) = (2:A) := by
      calc
        _ = -2 * i^2 := by ring
        _ = _ := by rw [hi]; ring
    rw [← hz]
    exact P.mul_mem_left _ hm
  obtain ⟨k,hk⟩ := hodd
  rw [hk] at hmem
  push_cast at hmem
  have ho : (1:A) ∈ P := by
    have ht' : (2:A)*k ∈ P := P.mul_mem_right _ ht
    simpa only [add_sub_cancel_left] using P.sub_mem hmem ht'
  exact hP.ne_top (P.eq_top_iff_one.mpr ho)

section
open Filter Finset Polynomial
open scoped Topology
variable {A B G : Type} [CommRing A] [CommRing B] [IsDomain B] [Group G]
variable [TopologicalSpace G] [CompactSpace G]

omit [TopologicalSpace G] [CompactSpace G] in
lemma orbit {u : G → A →+* A} (hu : ∀ x, u 1 x = x)
    (hm : ∀ g h x, u (g*h) x = u g (u h x)) {x : A}
    (hfin : (Set.range (fun g => u g x)).Finite) (f q : A →+* B)
    (he : ∀ a, (∀ g, u g a = a) → f a = q a) :
    ∃ g, f (u g x) = q x := by
  let S := hfin.toFinset
  have mem (a : A) : a ∈ S ↔ ∃ g, u g x = a := hfin.mem_toFinset
  have hx : x ∈ S := (mem x).mpr ⟨1,hu _⟩
  let F : A[X] := ∏ a ∈ S, (X - C a)
  have hF (g : G) : F.map (u g) = F := by
    unfold F
    simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    apply Finset.prod_bij (fun a _ => u g a)
    · intro a ha
      obtain ⟨v,rfl⟩ := (mem _).mp ha
      exact (mem _).mpr ⟨g*v,hm _ _ _⟩
    · intro a _ b _ hab
      have e := congrArg (u g⁻¹) hab
      simpa only [← hm,inv_mul_cancel,hu] using e
    · intro b hb
      obtain ⟨v,rfl⟩ := (mem _).mp hb
      exact ⟨u (g⁻¹*v) x,(mem _).mpr ⟨_,rfl⟩,by rw [← hm,mul_inv_cancel_left]⟩
    · exact fun _ _ => rfl
  have hq : F.map f = F.map q := by
    ext n
    rw [coeff_map,coeff_map]
    apply he
    intro g
    rw [← coeff_map,hF]
  have hz : (F.map f).eval (q x) = 0 := by
    rw [hq]
    unfold F
    simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
      eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero hx (sub_self _)
  unfold F at hz
  simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
    eval_prod,eval_sub,eval_X,eval_C,prod_eq_zero_iff,sub_eq_zero] at hz
  obtain ⟨a,ha,h⟩ := hz
  obtain ⟨g,rfl⟩ := (mem _).mp ha
  exact ⟨g,h.symm⟩

lemma encode (S : Finset A) :
    ∃ P : A[X], ∀ f q : A →+* B, P.map f = P.map q → ∀ x ∈ S, f x = q x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨C a + X*P,fun f q h => ?_⟩
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X] at h
    have he : f a = q a := by simpa using congrArg (eval 0) h
    rw [he,add_right_inj] at h
    have h' := hP f q (mul_left_cancel₀ X_ne_zero h)
    intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact he
    exact h' b hb

lemma conjugate {u : G → A →+* A} (hu : ∀ x, u 1 x = x)
    (hm : ∀ g h x, u (g*h) x = u g (u h x))
    (hl : ∀ x, IsLocallyConstant (fun g => u g x)) (f q : A →+* B)
    (he : ∀ a, (∀ g, u g a = a) → f a = q a) :
    ∃ g, ∀ x, f (u g x) = q x := by
  let T : A → Set G := fun x => {g | f (u g x) = q x}
  have ht : ∀ x, IsClosed (T x) := fun x => ((hl x).comp f).isClosed_fiber (q x)
  suffices h : ∀ S : Finset A, ((Set.univ : Set G) ∩ ⋂ x ∈ S, T x).Nonempty by
    obtain ⟨g,_,hg⟩ := isCompact_univ.inter_iInter_nonempty T ht h
    exact ⟨g,fun x => Set.mem_iInter.mp hg x⟩
  intro S
  obtain ⟨P,hP⟩ := encode (B:=B) S
  let v : G → A[X] →+* A[X] := fun g => mapRingHom (u g)
  have h1 (R : A[X]) : v 1 R = R := by
    change R.map (u 1) = R
    ext k; rw [coeff_map,hu]
  have h2 (g h : G) (R : A[X]) : v (g*h) R = v g (v h R) := by
    change R.map (u (g*h)) = (R.map (u h)).map (u g)
    ext k; rw [coeff_map,coeff_map,coeff_map,hm]
  have h3 : IsLocallyConstant (fun g => v g P) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have hx : ∀ᶠ h in 𝓝 g, ∀ k ∈ P.support, u h (P.coeff k) = u g (P.coeff k) :=
      (eventually_all_finset _).mpr fun k _ => (IsLocallyConstant.iff_eventually_eq _).mp
        (hl (P.coeff k)) g
    filter_upwards [hx] with h hh
    change P.map (u h) = P.map (u g)
    ext k
    rw [coeff_map,coeff_map]
    by_cases hk : k ∈ P.support
    · exact hh k hk
    simp [notMem_support_iff.mp hk]
  have h4 (R : A[X]) (h : ∀ g, v g R = R) : mapRingHom f R = mapRingHom q R := by
    change R.map f = R.map q
    ext k
    rw [coeff_map,coeff_map]
    apply he
    intro g
    have ha : R.map (u g) = R := h g
    rw [← coeff_map,ha]
  obtain ⟨g,hg⟩ := orbit (u:=v) h1 h2 h3.range_finite _ _ h4
  change (P.map (u g)).map f = P.map q at hg
  rw [Polynomial.map_map] at hg
  exact ⟨g,Set.mem_univ _,Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr
    (fun hx => hP (f.comp (u g)) q hg x hx)⟩

open AlgEquiv IntermediateField
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
variable (L : IntermediateField ℚ Ω) [NumberField L] [IsGalois ℚ L]

omit [NumberField L] [IsGalois ℚ L] in
lemma lc (x : 𝓞 Ω) : IsLocallyConstant (fun g : L.fixingSubgroup => (g.val • x : 𝓞 Ω)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  let K := IntermediateField.adjoin ℚ {(x:Ω)}
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
    (fun y _ => Algebra.IsIntegral.isIntegral y)
  have ht : Continuous (fun h : L.fixingSubgroup => g.val⁻¹ * h.val) :=
    continuous_const.mul continuous_subtype_val
  have h1 : g.val⁻¹ * g.val ∈ K.fixingSubgroup := by simp
  filter_upwards [(K.fixingSubgroup_isOpen.preimage ht).mem_nhds
    (show g ∈ (fun h : L.fixingSubgroup => g.val⁻¹ * h.val) ⁻¹' K.fixingSubgroup from h1)] with h hh
  have h' := (IntermediateField.mem_fixingSubgroup_iff K (g.val⁻¹ * h.val)).mp hh x
    (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
  apply Subtype.ext
  change h.val x = g.val x
  have hv := congrArg (fun z => g.val z) h'
  simpa only [← AlgEquiv.mul_apply,mul_inv_cancel_left] using hv

omit [NumberField L] [IsGalois ℚ L] in
lemma invariants {x : 𝓞 Ω} (hx : ∀ g : L.fixingSubgroup, g.val • x = x) :
    ∃ y : 𝓞 L, algebraMap (𝓞 L) (𝓞 Ω) y = x := by
  have hm : (x:Ω) ∈ L := by
    have hh : (x:Ω) ∈ IntermediateField.fixedField L.fixingSubgroup :=
      (IntermediateField.mem_fixedField_iff _ _).mpr (fun g hg => congrArg Subtype.val (hx ⟨g,hg⟩))
    rwa [InfiniteGalois.fixedField_fixingSubgroup] at hh
  let y : L := ⟨x,hm⟩
  have hi : IsIntegral ℤ y :=
    (isIntegral_algebraMap_iff (algebraMap L Ω).injective).mp x.property
  exact ⟨⟨y,hi⟩,rfl⟩

omit [IsGalois ℚ Ω] [NumberField L] in
lemma restrict_smul (g : (Ω ≃ₐ[ℚ] Ω)) (x : 𝓞 L) :
    algebraMap (𝓞 L) (𝓞 Ω) (restrictNormalHom L g • x) = g • algebraMap (𝓞 L) (𝓞 Ω) x :=
  Subtype.ext (restrictNormal_commutes g L x.val)

/-- A residue map extending a prescribed action on the finite subfield
is realized by a lift of that same action. -/
lemma extend (σ : L ≃ₐ[ℚ] L) {R : Type} [CommRing R] [IsDomain R]
    (r q : 𝓞 Ω →+* R)
    (he : ∀ x : 𝓞 L, r (algebraMap (𝓞 L) (𝓞 Ω) (σ • x)) =
      q (algebraMap (𝓞 L) (𝓞 Ω) x)) :
    ∃ g : (Ω ≃ₐ[ℚ] Ω), restrictNormalHom L g = σ ∧ ∀ x : 𝓞 Ω, r (g • x) = q x := by
  obtain ⟨g,rfl⟩ := restrictNormalHom_surjective Ω σ
  let _ : CompactSpace L.fixingSubgroup :=
    isCompact_iff_compactSpace.mp L.fixingSubgroup_isClosed.isCompact
  let u := fun h : L.fixingSubgroup => MulSemiringAction.toRingHom ((Ω ≃ₐ[ℚ] Ω)) (𝓞 Ω) h.val
  let f := r.comp (MulSemiringAction.toRingHom ((Ω ≃ₐ[ℚ] Ω)) (𝓞 Ω) g)
  have h (x : 𝓞 Ω) (hx : ∀ a, u a x = x) : f x = q x := by
    obtain ⟨y,rfl⟩ := invariants L hx
    specialize he y
    rw [restrict_smul L] at he
    exact he
  obtain ⟨a,ha⟩ := conjugate (u:=u) (one_smul ((Ω ≃ₐ[ℚ] Ω)))
    (fun v w x => mul_smul v.val w.val x) (lc L) f q h
  have he' : restrictNormalHom L a.val = 1 := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    exact (restrictNormal_commutes a.val L x).trans
      ((IntermediateField.mem_fixingSubgroup_iff _ _).mp a.property x x.property)
  refine ⟨g*a.val,by rw [map_mul,he',mul_one],fun x => ?_⟩
  rw [mul_smul]
  exact ha x

omit [IsGalois ℚ Ω] in
lemma gaussian {i : Ω} (hi : i^2 = -1) {p : ℕ} (hp : p.Prime) (h2 : 2 < p)
    {Q : Ideal (𝓞 Ω)} [Q.IsPrime] (hm : (p : 𝓞 Ω) ∈ Q) {g : (Ω ≃ₐ[ℚ] Ω)}
    (hg : g ∈ Q.inertia ((Ω ≃ₐ[ℚ] Ω))) : g i = i := by
  have h : (g i)^2 = i^2 := by rw [← map_pow,hi,map_neg,map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with ht | ht
  · exact ht
  have hi' : IsIntegral ℤ i := by
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    rw [hi]
    exact isIntegral_one.neg
  let j : 𝓞 Ω := ⟨i,hi'⟩
  have hj : j^2 = -1 := by
    apply NumberField.RingOfIntegers.ext
    change (algebraMap (𝓞 Ω) Ω) (j^2) = (algebraMap (𝓞 Ω) Ω) (-1)
    rw [map_pow,map_neg,map_one];exact hi
  have hh : g • j = -j := Subtype.ext ht
  have hc : g • j - j ∈ Q := hg j
  rw [hh] at hc
  have h0 := minus_i Q j hj (j:=0) hp h2.ne' hm (by simpa using hc)
  norm_num at h0
end

section
open AlgEquiv IntermediateField
lemma transitive (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) (P U : Ideal (𝓞 K)) (hP : P ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K))) (hU : U ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K))) :
    ∃ a : K ≃ₐ[ℚ] K, a • P = U := by
  obtain ⟨h1,h2⟩ := above K hp hP
  obtain ⟨h3,h4⟩ := above K hp hU
  exact Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p:ℤ)}) P U (K ≃ₐ[ℚ] K)

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
variable (L : IntermediateField ℚ Ω) [nL : NumberField L] [hgL : IsGalois ℚ L]

omit [IsGalois ℚ Ω] in
lemma move {P : Ideal (𝓞 L)} {p : ℕ} (hp : p.Prime) (hP : P ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L)))
    (Q : Ideal (𝓞 Ω)) [Q.IsPrime] (hm : (p : 𝓞 Ω) ∈ Q) :
    ∃ a : (L ≃ₐ[ℚ] L), a • P = Q.comap (algebraMap (𝓞 L) (𝓞 Ω)) := by
  let U := Q.comap (algebraMap (𝓞 L) (𝓞 Ω))
  have hU : U ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L)) := by
    refine (place_iff L hp U).mpr ⟨Ideal.comap_isPrime _ _,?_⟩
    rw [Ideal.mem_comap,map_natCast]
    exact hm
  exact @transitive L _ nL hgL _ hp P U hP hU

lemma transport {P : Ideal (𝓞 L)} {p : ℕ} (hp : p.Prime) (hP : P ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 L)))
    (Q : Ideal (𝓞 Ω)) [Q.IsPrime] (hm : (p : 𝓞 Ω) ∈ Q)
    (σ : (L ≃ₐ[ℚ] L)) (m : ℕ) (ht : ∀ z : 𝓞 L, σ • z - z^m ∈ P)
    (q : (𝓞 Ω ⧸ Q) →+* (𝓞 Ω ⧸ Q)) (hq : ∀ z, q z = z^m) :
    ∃ (a : (Ω ≃ₐ[ℚ] Ω)) (g : (Ω ≃ₐ[ℚ] Ω)), restrictNormalHom L (a⁻¹*g*a) = σ ∧
      ∀ x : 𝓞 Ω, g • x - x^m ∈ Q := by
  obtain ⟨b,hb⟩ := move L hp hP Q hm
  obtain ⟨a,ha⟩ := restrictNormalHom_surjective Ω b
  let r := Ideal.Quotient.mk Q
  let τ := b*σ*b⁻¹
  have h (x : 𝓞 L) : τ • x - x^m ∈ Q.comap (algebraMap (𝓞 L) (𝓞 Ω)) := by
    have h' := Ideal.smul_mem_pointwise_smul b _ P (ht (b⁻¹ • x))
    rw [hb,smul_sub,smul_pow',smul_inv_smul] at h'
    simpa only [τ,mul_smul] using h'
  have he (x : 𝓞 L) : r (algebraMap (𝓞 L) (𝓞 Ω) (τ • x)) =
      (q.comp r) (algebraMap (𝓞 L) (𝓞 Ω) x) := by
    rw [RingHom.comp_apply,hq,← map_pow,← map_pow,Ideal.Quotient.mk_eq_mk_iff_sub_mem,← map_sub]
    exact h x
  obtain ⟨g,hg,hg'⟩ := extend L τ r (q.comp r) he
  refine ⟨a,g,?_,fun x => ?_⟩
  · rw [map_mul,map_mul,map_inv,ha,hg]
    unfold τ
    group
  · rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem,map_pow]
    simpa only [RingHom.comp_apply,hq] using hg' x

end

open AlgEquiv

theorem main : H1 → H2 → OMA.R_mo_49937_R1.H1 := by
  intro hlocal hquot E hE hn
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := by
    convert! AlgebraicClosure.instIsAlgClosure ℚ using 1
  have : IsGalois ℚ (AlgebraicClosure ℚ) := IsAlgClosure.isGalois _ _
  obtain ⟨i,L,nL,hgL,hi,hnL,hk,j,σ,hj,hs,hf⟩ := hquot E hn
  obtain ⟨S,hS⟩ := support E
  have pos (p : ℕ) (h : p ∈ S) : 1 ≤ p := by
    obtain ⟨hp,_⟩ := (hS p).mp h
    exact hp.pos
  have goodOutside (p : ℕ) [hp : Fact p.Prime] (h : p ∉ S) :
      ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p] := by
    by_contra hbad
    apply h
    refine (hS p).mpr ⟨hp.out,?_⟩
    simp only [localConductorExponent,if_neg hbad]
    split <;> omega
  refine ⟨S,hS,L,inferInstance,nL,hgL,hnL,?_,σ,?_⟩
  · apply @of_inertia L _ nL hgL S pos hnL
    intro p hp h2 hb P hP τ hτ
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨Q,hQ,hm,hu,_⟩ := hlocal E hn p h2 (goodOutside p hb)
    have ht (z : 𝓞 L) : τ • z - z^1 ∈ P := by rw [pow_one]; exact hτ z
    obtain ⟨a,g,he,he'⟩ := transport L hp hP Q hm τ 1 ht (RingHom.id _) (by simp)
    have hin : g ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
      fun z => by simpa using he' z
    have hfix := hk g (gaussian hi hp h2 hm hin) (hu g hin)
    rw [← he,map_mul,map_mul,map_inv,hfix,mul_one,inv_mul_cancel]
  · rintro p hp h2 hb ⟨P,hP,hpP,hF⟩
    let _ : Fact p.Prime := ⟨hp⟩
    have ht (x : 𝓞 L) : σ • x - x^p ∈ P := by
      obtain ⟨w,hw,he⟩ := hF x
      exact (show w = σ • x - x^p from Subtype.ext he) ▸ hw
    have hj' := ht j
    rw [hs] at hj'
    have hr := minus_i P j hj (j:=1) hp h2.ne' hpP (by simpa using hj')
    rw [pow_one] at hr
    refine ⟨hr,?_⟩
    intro hz
    obtain ⟨Q,hQ,hm,_,hu⟩ := hlocal E hn p h2 (goodOutside p hb)
    have hv := (place_iff L hp P).mpr ⟨hP,hpP⟩
    have : CharP (𝓞 (AlgebraicClosure ℚ) ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
      rw [← map_natCast (Ideal.Quotient.mk Q),Ideal.Quotient.eq_zero_iff_mem]; exact hm)
    obtain ⟨a,g,he,he'⟩ := transport L hp hv Q hm σ p ht (frobenius _ p) (fun _ => rfl)
    exact hf g a he p (hu hr hz g he')

end OMA.R_mo_49937_R1_H1_R2
