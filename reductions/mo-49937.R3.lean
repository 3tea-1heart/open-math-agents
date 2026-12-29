import OMAStatements.S_mo_49937
import Mathlib.Tactic.IntervalCases

-- Reduction mo-49937.R3 of Fake CM elliptic curves
-- Credit: @qtyan0721, developed with OpenAI Codex (GPT-6).
-- Statement and conductor conventions from @chenyangsu.
-- The geometric inputs and discriminant argument are adapted from my PR 390666.
-- The arithmetic Frobenius comparison is adapted from my Left to Solve Wiki
-- lemma submitted/bc2551148a804ee0bcac.lean. See also my reduction R1.
-- The new cyclic sieve only needs ordinary Dedekind coefficients in subfields.

namespace OMA.R_mo_49937_R3
open OMA.S_mo_49937
open scoped Classical NumberField Pointwise

lemma degree_one {A : Type} [CommRing A] [CharZero A] [IsDedekindDomain A]
    [Module.Free ℤ A] {p : ℕ} (hp : p.Prime) (Q : Ideal A) [Q.IsPrime] (hm : (p : A) ∈ Q) :
    (Ideal.absNorm Q = p ↔ ∀ z : A, z^p - z ∈ Q) ∧
    (Ideal.absNorm Q = p → ∀ z : A, ∃ n : ℤ, z - n ∈ Q) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : Q ≠ ⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hm
  have := Ideal.IsPrime.isMaximal (inferInstance : Q.IsPrime) hn
  let _ : Field (A ⧸ Q) := Ideal.Quotient.field Q
  have : CharP (A ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk Q),Ideal.Quotient.eq_zero_iff_mem]; exact hm)
  have hall (hc : Ideal.absNorm Q = p) (x : A ⧸ Q) : x ^ p = x := by
    have he : Nat.card (A ⧸ Q) = p := hc
    let _ : Finite (A ⧸ Q) := Nat.finite_of_card_ne_zero (by rw [he];exact hp.ne_zero)
    let _ := Fintype.ofFinite (A ⧸ Q)
    rw [Nat.card_eq_fintype_card] at he
    rw [← he,FiniteField.pow_card]
  refine ⟨⟨fun hc z => ?_,fun h => ?_⟩,fun hc z => ?_⟩
  · rw [← Ideal.Quotient.eq,map_pow]
    exact hall hc _
  · have he : (⊥ : Subfield (A ⧸ Q)) = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Subfield.mem_bot_iff_pow_eq_self _ p,← map_pow,Ideal.Quotient.eq]
      exact h z
    have hh := Subfield.card_bot (A ⧸ Q) p
    rw [he] at hh
    change Nat.card (A ⧸ Q) = p
    exact (Nat.card_congr (Subfield.topEquiv (K:=A ⧸ Q)).toEquiv).symm.trans hh
  · have he := (Subfield.mem_bot_iff_pow_eq_self _ p).mpr (hall hc (Ideal.Quotient.mk Q z))
    obtain ⟨n,hn'⟩ := (mem_bot_iff_intCast p (A ⧸ Q)).mp he
    exact ⟨n,by rw [← Ideal.Quotient.eq,map_intCast];exact hn'.symm⟩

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
lemma bad_product_le (E : WeierstrassCurve ℚ) (S : Finset ℕ)
    (hS : ∀ p : ℕ, p ∈ S ↔ ∃ hp : p.Prime, 0 < @localConductorExponent E p ⟨hp⟩) :
    (∏ p ∈ S, p) ≤ conductor E := by
  classical
  let F : ℕ → ℕ := fun p => if hp : p.Prime then p ^ @localConductorExponent E p ⟨hp⟩ else 1
  have hs : Function.mulSupport F ⊆ (S : Set ℕ) := by
    intro p h
    change F p ≠ 1 at h
    by_cases hp : p.Prime
    · refine (hS p).mpr ⟨hp, Nat.pos_of_ne_zero ?_⟩
      intro hz
      exact h (by simp only [F, dif_pos hp, hz, pow_zero])
    · exact (h (by simp only [F, dif_neg hp])).elim
  change (∏ p ∈ S, p) ≤ ∏ᶠ p, F p
  rw [finprod_eq_prod_of_mulSupport_subset F hs]
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
  intro p hp
  obtain ⟨hpr, he⟩ := (hS p).mp hp
  simp only [F, dif_pos hpr]
  exact Nat.le_self_pow (Nat.ne_of_gt he) p

lemma discr_window {x : ℝ} {R D : ℕ} (hx : 10 ^ 9 ≤ x)
    (hR : (R : ℝ) < x ^ 3) (hD : D ≤ (48 * R) ^ 24) : (D : ℝ) ≤ x ^ 96 := by
  have h0 : 0 ≤ x := by linarith
  calc
    (D : ℝ) ≤ ((↑(48 * R : ℕ) : ℝ)) ^ 24 := by exact_mod_cast hD
    _ ≤ (x * x ^ 3) ^ 24 := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      exact mul_le_mul (by linarith) hR.le (by positivity) h0
    _ = x ^ 96 := by ring

section
variable {S G : Type*} [CommRing S] [IsDomain S] [IsNoetherianRing S]
  [Group G] [MulSemiringAction G S] [SMulCommClass G ℤ S] [FaithfulSMul G S]
  {Q : Ideal S} [Q.IsPrime] [Algebra.IsUnramifiedAt ℤ Q] {g h F : G}

/-- Compare g and h by converting their discrepancy into two Frobenius lifts. -/
lemma equal_of_residue (hf : IsArithFrobAt ℤ F Q)
    (he : ∀ z : S, g • z - h • z ∈ Q) : g = h := by
  have h' : IsArithFrobAt ℤ (g * h⁻¹ * F) Q := by
    intro z
    change (g * h⁻¹ * F) • z - z ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q
    have hz : F • z - z ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q := hf z
    have hd := he (h⁻¹ • F • z)
    rw [smul_inv_smul] at hd
    rw [mul_smul, mul_smul, ← sub_add_sub_cancel _ (F • z)]
    exact Q.add_mem hd hz
  have hh := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt h' hf Q.primeCompl_le_nonZeroDivisors
  have ht : g * h⁻¹ * F = F := by
    apply eq_of_smul_eq_smul (α := S)
    intro z
    exact DFunLike.congr_fun hh z
  exact mul_inv_eq_one.mp (mul_right_cancel (ht.trans (one_mul F).symm))
variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
open NumberField
omit [NumberField L] [IsGalois ℚ L] in
lemma base_size (p : ℕ) (hp : p.Prime) (P : Ideal (𝓞 L)) [hP : P.IsPrime]
    (hm : (p : 𝓞 L) ∈ P) : Nat.card (ℤ ⧸ P.under ℤ) = p := by
  have hi : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hu : P.under ℤ = Ideal.span {(p : ℤ)} := by
    symm
    apply hi.isMaximal_span_singleton.eq_of_le Ideal.IsPrime.ne_top'
    rw [Ideal.span_singleton_le_iff_mem]
    change algebraMap ℤ (𝓞 L) (p : ℤ) ∈ P
    simpa using hm
  rw [hu, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]

lemma has_frobenius (p : ℕ) (hp : p.Prime)
    (P : Ideal (𝓞 L)) [P.IsPrime] (hm : (p : 𝓞 L) ∈ P) :
    ∃ F : L ≃ₐ[ℚ] L, IsArithFrobAt ℤ F P := by
  have hn : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hm
  let : Finite (𝓞 L ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hn
  exact IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) P

end
section
open IntermediateField
variable {Ω : Type} [Field Ω] [CharZero Ω]
variable (L : IntermediateField ℚ Ω)
lemma prime_over (P : Ideal (𝓞 L)) [P.IsPrime] :
    ∃ Q : Ideal (𝓞 Ω), Q.IsPrime ∧ Q.comap (algebraMap (𝓞 L) (𝓞 Ω)) = P := by
  apply Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
  intro x hx
  have ht : (x:L) = 0 := by
    apply (algebraMap L Ω).injective
    rw [map_zero]
    exact congrArg (fun z : 𝓞 Ω => (z:Ω)) (show algebraMap (𝓞 L) (𝓞 Ω) x = 0 from hx)
  exact (show x = 0 from Subtype.ext ht) ▸ P.zero_mem

end
section
open Finset
lemma small_budget (m : ℕ) (hm : 0 < m) (hm' : m ≤ 24) :
    6 * ∑ q ∈ m.primeFactors, m / q ≤ 5 * m := by
  have hs : m.primeFactors = (Finset.range 25).filter (fun q => q.Prime ∧ q ∣ m) := by
    ext q
    simp only [Nat.mem_primeFactors,mem_filter,mem_range]
    exact ⟨fun h => ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hm h.2.1).trans hm'),h.1,h.2.1⟩,
      fun h => ⟨h.2.1,h.2.2,hm.ne'⟩⟩
  rw [hs]
  interval_cases m <;> decide +kernel

/-- The sum over all roots is at least m*x/60, where m is the target order.
The hypotheses only concern cyclic subgroups and require no precise class counts. -/
lemma root_mass {G ι : Type} [Group G] [Finite G] (T : Finset ι) (f : ι → G)
    (w : ι → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i) {x : ℝ} (hx : 0 ≤ x)
    (σ : G) (hσ : orderOf σ ≤ 24)
    (lo : 6 * (orderOf σ : ℝ) * x ≤ 10 * ∑ i ∈ T,
      if ∃ j : ℕ, σ^j = f i then w i else 0)
    (hi : ∀ q ∈ (orderOf σ).primeFactors, 10 * (∑ i ∈ T,
      if ∃ j : ℕ, (σ^q)^j = f i then w i else 0) ≤ 7 * (orderOf (σ^q) : ℝ) * x) :
    (orderOf σ : ℝ) * x ≤ 60 * ∑ i ∈ T,
      if ∃ r : ℕ, (f i)^r = σ then w i else 0 := by
  let C (g : G) (i : ι) : ℝ := if ∃ j : ℕ, g^j = f i then w i else 0
  let R (i : ι) : ℝ := if ∃ r : ℕ, (f i)^r = σ then w i else 0
  let U := (orderOf σ).primeFactors
  have h0 := orderOf_pos σ
  have hcover : (∑ i ∈ T, C σ i) ≤ (∑ i ∈ T, R i) +
      ∑ q ∈ U, ∑ i ∈ T, C (σ^q) i := by
    rw [sum_comm (s:=U), ← sum_add_distrib]
    apply sum_le_sum
    intro i hi'
    have hc (q : ℕ) (_ : q ∈ U) : 0 ≤ C (σ^q) i := by
      unfold C
      split <;> simp [hw i hi']
    by_cases hr : ∃ r : ℕ, (f i)^r = σ
    · apply le_add_of_le_of_nonneg _ (sum_nonneg hc)
      simp only [C,R,if_pos hr]
      split <;> simp [hw i hi']
    simp only [R, if_neg hr,zero_add]
    by_cases hj : ∃ j : ℕ, σ^j = f i
    · rw [show C σ i = w i from if_pos hj]
      obtain ⟨j,hj⟩ := hj
      have hnc : ¬ j.Coprime (orderOf σ) := by
        intro hcop
        apply hr
        rw [← hj]
        exact exists_pow_eq_self_of_coprime hcop
      obtain ⟨q,hp,hj',hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      have hq : q ∈ U := Nat.mem_primeFactors.mpr ⟨hp,hm,h0.ne'⟩
      apply le_trans _ (single_le_sum hc hq)
      obtain ⟨b,hb⟩ := hj'
      exact le_of_eq (if_pos (show ∃ r : ℕ, (σ^q)^r = f i from
        ⟨b,by rw [← pow_mul,← hb,hj]⟩)).symm
    · rw [show C σ i = 0 from if_neg hj]
      exact sum_nonneg hc
  have hsum : 10 * (∑ q ∈ U, ∑ i ∈ T, C (σ^q) i) ≤
      7 * (↑(∑ q ∈ U, orderOf σ / q) : ℝ) * x := by
    rw [Nat.cast_sum,mul_sum,mul_sum,sum_mul]
    apply sum_le_sum
    intro q hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    simpa only [orderOf_pow_of_dvd hp.ne_zero hd] using hi q hq
  have hb : 6 * (↑(∑ q ∈ U, orderOf σ / q) : ℝ) ≤ 5 * (orderOf σ : ℝ) := by
    exact_mod_cast small_budget _ h0 hσ
  change 6 * (orderOf σ : ℝ) * x ≤ 10 * ∑ i ∈ T, C σ i at lo
  change (orderOf σ : ℝ) * x ≤ 60 * ∑ i ∈ T, R i
  linarith only [lo,hcover,hsum,mul_le_mul_of_nonneg_right hb hx]

end

section
open AlgEquiv IntermediateField
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable (K : IntermediateField ℚ L) (P : Ideal (𝓞 L))
omit [IsGalois ℚ L] in
lemma mem_ev {t : (L ≃ₐ[ℚ] L)} {z : 𝓞 K} : z ∈ RingHom.ker ((((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t)).comp (algebraMap (𝓞 K) (𝓞 L)))) ↔
    t • (algebraMap (𝓞 K) (𝓞 L) z) ∈ P := by
  rw [RingHom.mem_ker]
  exact Ideal.Quotient.eq_zero_iff_mem

variable [P.IsPrime] {p : ℕ} (hp : p.Prime) (hm : (p : (𝓞 L)) ∈ P)
variable {F : (L ≃ₐ[ℚ] L)} (hf : IsArithFrobAt ℤ F P)

omit [IsGalois ℚ L] in
include hp hm hf in
lemma act (t : (L ≃ₐ[ℚ] L)) (z : 𝓞 K) : (((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) (F*t))).comp (algebraMap (𝓞 K) (𝓞 L))) z = ((((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t)).comp (algebraMap (𝓞 K) (𝓞 L))) z)^p := by
  let y := t • (algebraMap (𝓞 K) (𝓞 L) z)
  have h : F • y - y ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P := hf y
  rw [base_size L p hp P hm,← Ideal.Quotient.eq,map_pow] at h
  change Ideal.Quotient.mk P ((F*t) • (algebraMap (𝓞 K) (𝓞 L) z)) = _
  rw [mul_smul]
  exact h

omit [IsGalois ℚ L] in
include hp hm hf in
lemma degree (t : (L ≃ₐ[ℚ] L)) :
    Ideal.absNorm (RingHom.ker ((((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t)).comp (algebraMap (𝓞 K) (𝓞 L))))) = p ↔ (((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t)).comp (algebraMap (𝓞 K) (𝓞 L))) = (((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) (F*t))).comp (algebraMap (𝓞 K) (𝓞 L))) := by
  have hmem : (p : 𝓞 K) ∈ RingHom.ker ((((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t)).comp (algebraMap (𝓞 K) (𝓞 L)))) := by
    rw [RingHom.mem_ker,map_natCast,← map_natCast (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
  let : (RingHom.ker ((((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t)).comp (algebraMap (𝓞 K) (𝓞 L))))).IsPrime := RingHom.ker_isPrime _
  rw [(degree_one hp _ hmem).1]
  constructor
  · intro h
    ext z
    have he := h z
    rw [RingHom.mem_ker,map_sub,map_pow,sub_eq_zero] at he
    exact (act K P hp hm hf t z).trans he |>.symm
  · intro h z
    rw [RingHom.mem_ker,map_sub,map_pow,sub_eq_zero,← act K P hp hm hf t z]
    exact DFunLike.congr_fun h.symm z

omit [IsGalois ℚ L] in
include hp hm in
lemma same (t u : (L ≃ₐ[ℚ] L)) (hn : Ideal.absNorm (RingHom.ker ((((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t)).comp (algebraMap (𝓞 K) (𝓞 L))))) = p)
    (he : RingHom.ker ((((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t)).comp (algebraMap (𝓞 K) (𝓞 L)))) = RingHom.ker ((((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) u)).comp (algebraMap (𝓞 K) (𝓞 L))))) :
    (((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t)).comp (algebraMap (𝓞 K) (𝓞 L))) = (((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) u)).comp (algebraMap (𝓞 K) (𝓞 L))) := by
  have hmem : (p : 𝓞 K) ∈ RingHom.ker ((((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t)).comp (algebraMap (𝓞 K) (𝓞 L)))) := by
    rw [RingHom.mem_ker,map_natCast,← map_natCast (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
  let : (RingHom.ker ((((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t)).comp (algebraMap (𝓞 K) (𝓞 L))))).IsPrime := RingHom.ker_isPrime _
  ext z
  obtain ⟨n,hn'⟩ := (degree_one hp _ hmem).2 hn z
  have h' := hn'
  rw [he] at h'
  rw [RingHom.mem_ker,map_sub,map_intCast,sub_eq_zero] at hn' h'
  exact hn'.trans h'.symm

include hp hm hf in
lemma equivalent (hd : ¬p ∣ (NumberField.discr L).natAbs) (t u : (L ≃ₐ[ℚ] L)) :
    (((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t)).comp (algebraMap (𝓞 K) (𝓞 L))) = (((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) u)).comp (algebraMap (𝓞 K) (𝓞 L))) ↔ t⁻¹*u ∈ K.fixingSubgroup := by
  constructor
  · intro he
    let v := fun h : K.fixingSubgroup => MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) h.val
    let r := Ideal.Quotient.mk P
    let f := r.comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t)
    let q := r.comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) u)
    have h (z : (𝓞 L)) (hz : ∀ a, v a z = z) : f z = q z := by
      obtain ⟨y,rfl⟩ := invariants K hz
      exact DFunLike.congr_fun he y
    obtain ⟨a,ha⟩ := conjugate (u:=v) (one_smul ((L ≃ₐ[ℚ] L)))
      (fun b c x => mul_smul b.val c.val x) (lc K) f q h
    have hi : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hd' : ¬ (p : ℤ) ∣ NumberField.discr L := by
      simpa only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] using hd
    let : Algebra.IsUnramifiedAt ℤ P :=
      (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) hi).mp hd' P inferInstance
        (by simpa using hm)
    let : FaithfulSMul ((L ≃ₐ[ℚ] L)) (𝓞 L) := IsGaloisGroup.faithful ℤ
    have he' : t * a.val = u := by
      apply equal_of_residue hf
      intro z
      rw [mul_smul,← Ideal.Quotient.eq]
      exact ha z
    rw [← he',inv_mul_cancel_left]
    exact a.property
  · intro h
    ext z
    have he : (t⁻¹*u) • (algebraMap (𝓞 K) (𝓞 L) z) = algebraMap (𝓞 K) (𝓞 L) z := by
      apply Subtype.ext
      exact (mem_fixingSubgroup_iff K _).mp h z.val z.val.property
    rw [mul_smul,inv_smul_eq_iff] at he
    exact congrArg (Ideal.Quotient.mk P) he.symm

include hp hm in
lemma all_ideals (Q : Ideal (𝓞 K)) (hq : Ideal.absNorm Q = p) :
    ∃ t : (L ≃ₐ[ℚ] L), RingHom.ker ((((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t)).comp (algebraMap (𝓞 K) (𝓞 L)))) = Q := by
  have hQ := Ideal.isPrime_of_irreducible_absNorm (I:=Q)
    ((Nat.irreducible_iff_nat_prime _).mpr (hq.symm ▸ hp))
  obtain ⟨U,hU,hu⟩ := prime_over K Q
  have hmU : (p : (𝓞 L)) ∈ U := by
    have hmem := Q.absNorm_mem
    rw [hq,← hu,Ideal.mem_comap,map_natCast] at hmem
    exact hmem
  obtain ⟨t,ht⟩ := transitive L hp U P
    ((place_iff L hp U).mpr ⟨hU,hmU⟩) ((place_iff L hp P).mpr ⟨inferInstance,hm⟩)
  refine ⟨t,?_⟩
  ext z
  rw [mem_ev,← hu,Ideal.mem_comap,← ht]
  exact Ideal.smul_mem_pointwise_smul_iff

include hp hm hf
lemma cardinality (hd : ¬p ∣ (NumberField.discr L).natAbs) :
    Nat.card {t : (L ≃ₐ[ℚ] L) // t⁻¹*(F*t) ∈ K.fixingSubgroup} =
      Nat.card K.fixingSubgroup * Nat.card {Q : Ideal (𝓞 K) // Ideal.absNorm Q = p} := by
  let D := {Q : Ideal (𝓞 K) // Ideal.absNorm Q = p}
  let A := {t : (L ≃ₐ[ℚ] L) // t⁻¹*(F*t) ∈ K.fixingSubgroup}
  have h (t : (L ≃ₐ[ℚ] L)) : Ideal.absNorm (RingHom.ker ((((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t)).comp (algebraMap (𝓞 K) (𝓞 L))))) = p ↔
      t⁻¹*(F*t) ∈ K.fixingSubgroup :=
    (degree K P hp hm hf t).trans (equivalent K P hp hm hf hd _ _)
  have hs (d : D) : ∃ t : (L ≃ₐ[ℚ] L), RingHom.ker ((((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t)).comp (algebraMap (𝓞 K) (𝓞 L)))) = d.val :=
    all_ideals K P hp hm d.val d.property
  choose b hb using hs
  have hmul (g : K.fixingSubgroup) (d : D) : RingHom.ker ((((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) (b d * g.val))).comp (algebraMap (𝓞 K) (𝓞 L)))) = d.val := by
    have he := (equivalent K P hp hm hf hd (b d) (b d * g.val)).mpr
      (by rw [inv_mul_cancel_left];exact g.property)
    rw [← he,hb]
  let e : K.fixingSubgroup × D → A := fun z =>
    ⟨b z.2 * z.1.val,(h _).mp ((congrArg Ideal.absNorm (hmul z.1 z.2)).trans z.2.property)⟩
  have hin : Function.Injective e := by
    rintro ⟨g,d⟩ ⟨g',d'⟩ he
    have he' : b d * g.val = b d' * g'.val := congrArg Subtype.val he
    have heq : d = d' := by
      apply Subtype.ext
      exact (hmul g d).symm.trans ((congrArg (fun u => RingHom.ker ((((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) u)).comp (algebraMap (𝓞 K) (𝓞 L))))) he').trans
        (hmul g' d'))
    subst d'
    exact Prod.ext (Subtype.ext (mul_left_cancel he')) rfl
  have hsur : Function.Surjective e := by
    intro t
    let d : D := ⟨RingHom.ker ((((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t.val)).comp (algebraMap (𝓞 K) (𝓞 L)))),(h _).mpr t.property⟩
    have he : (((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) (b d))).comp (algebraMap (𝓞 K) (𝓞 L))) = (((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t.val)).comp (algebraMap (𝓞 K) (𝓞 L))) :=
      same K P hp hm _ _ ((congrArg Ideal.absNorm (hb d)).trans d.property) (hb d)
    have hh := (equivalent K P hp hm hf hd _ _).mp he
    exact ⟨(⟨_,hh⟩,d),Subtype.ext (mul_inv_cancel_left _ _)⟩
  exact (Nat.card_congr (Equiv.ofBijective e ⟨hin,hsur⟩)).symm.trans (Nat.card_prod _ _)

lemma cyclic (hd : ¬p ∣ (NumberField.discr L).natAbs) (σ : (L ≃ₐ[ℚ] L)) :
    Nat.card {t : (L ≃ₐ[ℚ] L) // ∃ j : ℕ, σ^j = t⁻¹*(F*t)} =
      orderOf σ * Nat.card {Q : Ideal (𝓞 (IntermediateField.fixedField (Subgroup.zpowers σ))) //
        Ideal.absNorm Q = p} := by
  have hc := cardinality (IntermediateField.fixedField (Subgroup.zpowers σ)) P hp hm hf hd
  rw [IntermediateField.fixingSubgroup_fixedField,Nat.card_zpowers] at hc
  have he (t : (L ≃ₐ[ℚ] L)) : t⁻¹*(F*t) ∈ Subgroup.zpowers σ ↔ ∃ j : ℕ, σ^j = t⁻¹*(F*t) :=
    mem_powers_iff_mem_zpowers.symm.trans (Submonoid.mem_powers_iff _ _)
  simp_rw [he] at hc
  exact hc

omit [IsGalois ℚ L] in
lemma frob_conj (t : (L ≃ₐ[ℚ] L)) : ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ (p : (𝓞 L)) ∈ Q ∧
      ∀ z : (𝓞 L), (t⁻¹*(F*t)) • z - z^p ∈ Q := by
  let Q := P.comap (MulSemiringAction.toRingHom ((L ≃ₐ[ℚ] L)) (𝓞 L) t)
  refine ⟨Q,Ideal.comap_isPrime _ _,?_,?_⟩
  · rw [Ideal.mem_comap,map_natCast]
    exact hm
  intro z
  have h : F • (t • z) - (t • z) ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P := hf (t • z)
  rw [base_size L p hp P hm] at h
  change t • ((t⁻¹*(F*t)) • z - z^p) ∈ P
  rw [smul_sub,mul_smul,smul_inv_smul,mul_smul,smul_pow']
  exact h

end
section
open Finset
lemma weighted {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (T : Finset ℕ) (F : ℕ → L ≃ₐ[ℚ] L)
    (hF : ∀ p ∈ T, ∃ P : Ideal (𝓞 L), P.IsPrime ∧ (p : 𝓞 L) ∈ P ∧
      IsArithFrobAt ℤ (F p) P)
    (hp : ∀ p ∈ T, p.Prime ∧ ¬ p ∣ (NumberField.discr L).natAbs)
    (σ : L ≃ₐ[ℚ] L) :
    (∑ i ∈ T ×ˢ (univ : Finset (L ≃ₐ[ℚ] L)),
      if ∃ j : ℕ, σ^j = i.2⁻¹ * (F i.1 * i.2) then Real.log (i.1:ℝ) else 0) =
      (orderOf σ : ℝ) *
      ∑ p ∈ T, (Nat.card {Q : Ideal (𝓞 (IntermediateField.fixedField (Subgroup.zpowers σ)))
        // Ideal.absNorm Q = p} : ℝ) * Real.log (p:ℝ) := by
  rw [Finset.sum_product,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p h
  obtain ⟨P,hP,hm,hf⟩ := hF p h
  obtain ⟨hpr,hd⟩ := hp p h
  have he := cyclic P hpr hm hf hd σ
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at he
  simp only [← Finset.sum_filter,sum_const,nsmul_eq_mul,he,Nat.cast_mul,mul_assoc]

lemma extract {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (hn : Module.finrank ℚ L ≤ 24) (T : Finset ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ ¬ p ∣ (NumberField.discr L).natAbs)
    {x : ℝ} (hx : 0 < x)
    (ha : ∀ K : IntermediateField ℚ L,
        let a := ∑ p ∈ T, (Nat.card {Q : Ideal (𝓞 K) // Ideal.absNorm Q = p} : ℝ) *
          Real.log (p:ℝ)
        6*x ≤ 10*a ∧ 10*a ≤ 7*x)
    (σ : L ≃ₐ[ℚ] L) :
    ∃ p ∈ T, ∃ (τ : L ≃ₐ[ℚ] L) (P : Ideal (𝓞 L)), P.IsPrime ∧ (p : 𝓞 L) ∈ P ∧
      (∀ z : 𝓞 L, τ • z - z^p ∈ P) ∧ ∃ r : ℕ, τ^r = σ := by
  have haux (p : ℕ) (h : p ∈ T) :
      ∃ (g : L ≃ₐ[ℚ] L) (P : Ideal (𝓞 L)), P.IsPrime ∧ (p : 𝓞 L) ∈ P ∧
        IsArithFrobAt ℤ g P := by
    have hpr := (hp p h).1
    obtain ⟨P,hP⟩ := places_nonempty L hpr
    obtain ⟨hP',hm⟩ := (place_iff L hpr P).mp hP
    obtain ⟨g,hg⟩ := has_frobenius L p hpr P hm
    exact ⟨g,P,hP',hm,hg⟩
  choose! F hF using haux
  let U := T ×ˢ (univ : Finset (L ≃ₐ[ℚ] L))
  let f := fun i : ℕ × (L ≃ₐ[ℚ] L) => i.2⁻¹ * (F i.1 * i.2)
  let w := fun i : ℕ × (L ≃ₐ[ℚ] L) => Real.log (i.1 : ℝ)
  have hw (i) (hi : i ∈ U) : 0 ≤ w i :=
    Real.log_nonneg (by exact_mod_cast (hp i.1 (mem_product.mp hi).1).1.one_le)
  have hb (z : L ≃ₐ[ℚ] L) :
      let c := ∑ i ∈ U, if ∃ j : ℕ, z^j = f i then w i else 0
      6 * (orderOf z : ℝ) * x ≤ 10 * c ∧ 10 * c ≤ 7 * (orderOf z : ℝ) * x := by
    have hm := ha (IntermediateField.fixedField (Subgroup.zpowers z))
    have hz : 0 ≤ (orderOf z : ℝ) := Nat.cast_nonneg _
    dsimp only [U,f,w]
    rw [weighted T F hF hp z]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hm.1 hz]
    · linarith only [mul_le_mul_of_nonneg_left hm.2 hz]
  have hσ : orderOf σ ≤ 24 :=
    orderOf_le_card.trans ((IsGalois.card_aut_eq_finrank ℚ L).le.trans hn)
  have he := root_mass U f w hw hx.le σ hσ (hb σ).1 (fun q _ => (hb (σ^q)).2)
  have ht : ∃ i ∈ U, ∃ r : ℕ, (f i)^r = σ := by
    by_contra! h
    have hz : (∑ i ∈ U, if ∃ r : ℕ, (f i)^r = σ then w i else 0) = 0 :=
      sum_eq_zero (fun i hi => if_neg (not_exists.mpr (h i hi)))
    rw [hz,mul_zero] at he
    exact (mul_pos (Nat.cast_pos.mpr (orderOf_pos σ)) hx).not_ge he
  obtain ⟨⟨p,t⟩,hi,hr⟩ := ht
  have h := (mem_product.mp hi).1
  obtain ⟨P,hP,hm,hf⟩ := hF p h
  obtain ⟨Q,hQ,hpQ,hg⟩ := frob_conj P (hp p h).1 hm hf t
  exact ⟨p,h,_,Q,hQ,hpQ,hg,hr⟩
end
lemma sign {L : Type} [Field L] [NumberField L] (τ : L ≃ₐ[ℚ] L)
    (j : 𝓞 L) (hj : j^2 = -1) {n : ℕ} (h : τ^n • j = -j) :
    τ • j = -j ∧ Odd n := by
  have hne : j ≠ -j := by
    intro he
    have hz : j = 0 := (mul_eq_zero.mp (show 2 * j = 0 by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)).resolve_left two_ne_zero
    simp [hz] at hj
  have he : (τ • j)^2 = j^2 := by rw [← smul_pow', hj,smul_neg,smul_one]
  have ht : τ • j = -j := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with hfix|hfix
    · have hall (k : ℕ) : τ^k • j = j := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ,mul_smul,hfix,ih]
      exact (hne ((hall n).symm.trans h)).elim
    · exact hfix
  refine ⟨ht,?_⟩
  by_contra hn
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp hn
  have h2 : τ^2 • j = j := by rw [sq,mul_smul,ht,smul_neg,ht,neg_neg]
  have hall (r : ℕ) : (τ^2)^r • j = j := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ,mul_smul,h2,ih]
  rw [hk,← two_mul,pow_mul,hall] at h
  exact hne h

section
open AlgEquiv

/-- Scalar action of a square survives passage to every odd power. -/
lemma scalar_odd (E : WeierstrassCurve ℚ)
    (g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (p : ℕ)
    (P : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point)
    (h : WeierstrassCurve.Affine.Point.map (W':=E.toAffine) (g*g).toAlgHom P = -(p • P))
    (r : ℕ) (ho : Odd r) :
    WeierstrassCurve.Affine.Point.map (W':=E.toAffine) (g^r*g^r).toAlgHom P =
      -((p^r) • P) := by
  let act := fun t : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ =>
    WeierstrassCurve.Affine.Point.map (W':=E.toAffine) t.toAlgHom
  have comp (u v : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (x : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Point) :
      act (u*v) x = act u (act v x) := by cases x <;> rfl
  have he : g^r*g^r = (g*g)^r := by rw [← sq,← pow_mul,Nat.mul_comm r 2,pow_mul,sq]
  change act (g^r*g^r) P = _
  change act (g*g) P = _ at h
  rw [he]
  clear he
  obtain ⟨k,rfl⟩ := ho
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega,pow_succ',pow_succ' _ (2*k+1),comp (g*g),
      comp (g*g),ih,map_neg,map_nsmul,h,smul_neg,neg_neg,map_nsmul,map_nsmul,h,smul_neg,
      smul_neg,← mul_smul,← mul_smul,pow_succ p (2*k+1+1),pow_succ p (2*k+1)]

/-- A weak uniform prime ideal theorem for subfields of a bounded degree
Galois extension. Each prime ideal of norm q contributes log q once for
every positive power of q up to y. There is no Frobenius class condition. -/
def H3 : Prop :=
  ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
    ∀ (L : Type) [Field L] [NumberField L], IsGalois ℚ L →
    Module.finrank ℚ L ≤ 24 → ((NumberField.discr L).natAbs : ℝ) ≤ y^192 →
    ∀ K : IntermediateField ℚ L,
      let b := ∑ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime,
        ∑ Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)}) (𝓞 K),
          (⌊Real.log y / Real.log (Ideal.absNorm Q : ℝ)⌋₊ : ℝ) * Real.log (Ideal.absNorm Q : ℝ)
      49*y ≤ 50*b ∧ 50*b ≤ 51*y

section
open Finset Real
lemma mask_bound (B : ℕ) (hb : 0 < B) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p ∣ B) : ∑ p ∈ P, log p ≤ log B := by
  have hsub : P ⊆ B.primeFactors :=
    fun p h => Nat.mem_primeFactors.mpr ⟨(hp p h).1,(hp p h).2,hb.ne'⟩
  have pos : ∀ p ∈ B.primeFactors, 0 < (p:ℝ) :=
    fun p h => Nat.cast_pos.mpr (Nat.mem_primeFactors.mp h).1.pos
  apply le_trans (sum_le_sum_of_subset_of_nonneg hsub
    (fun (p : ℕ) _ _ => Real.log_natCast_nonneg p))
  rw [← Real.log_prod (fun p h => (pos p h).ne')]
  apply Real.log_le_log (prod_pos pos)
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd hb (Nat.prod_primeFactors_dvd B)



lemma coeff_card (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    Nat.card {Q : Ideal (𝓞 K) // Ideal.absNorm Q = p} =
      ((IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)}) (𝓞 K)).filter (fun Q => Ideal.absNorm Q = p)).card := by
  let U := (IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)}) (𝓞 K)).filter (fun Q => Ideal.absNorm Q = p)
  have hmem (Q : Ideal (𝓞 K)) : Q ∈ U ↔ Ideal.absNorm Q = p := by
    unfold U
    rw [mem_filter,place_iff K hp]
    refine ⟨And.right,fun h => ⟨⟨?_,?_⟩,h⟩⟩
    · exact Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr
        (by rw [h];exact hp))
    · rw [← h];exact Q.absNorm_mem
  let e : {Q : Ideal (𝓞 K) // Ideal.absNorm Q = p} ≃ ↥U :=
    Equiv.subtypeEquivRight (fun Q => (hmem Q).symm)
  exact (Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card,Fintype.card_coe])

lemma place_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (hn : Module.finrank ℚ L ≤ 24) (K : IntermediateField ℚ L) {p : ℕ} (hp : p.Prime) :
    (IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)}) (𝓞 K)).card ≤ 24 := by
  let U := (IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)}) (𝓞 K))
  obtain ⟨P,hP⟩ := places_nonempty L hp
  have h (q : ↥U) : ∃ g : L ≃ₐ[ℚ] L,
      (g • P).comap (algebraMap (𝓞 K) (𝓞 L)) = q.val := by
    obtain ⟨hQ,hm⟩ := (place_iff K hp q.val).mp q.property
    obtain ⟨R,hR,he⟩ := prime_over K q.val
    rw [← he,Ideal.mem_comap,map_natCast] at hm
    obtain ⟨g,hg⟩ := transitive L hp P R hP ((place_iff L hp R).mpr ⟨hR,hm⟩)
    exact ⟨g,by rw [hg,he]⟩
  choose g hg using h
  have hi : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    rw [← hg a,← hg b,hab]
  have ht := Nat.card_le_card_of_injective g hi
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,IsGalois.card_aut_eq_finrank] at ht
  exact ht.trans hn

lemma coefficient_le {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (hn : Module.finrank ℚ L ≤ 24) (K : IntermediateField ℚ L) {p : ℕ} (hp : p.Prime) :
    (Nat.card {Q : Ideal (𝓞 K) // Ideal.absNorm Q = p} : ℝ) ≤ 24 := by
  rw [coeff_card K hp]
  exact_mod_cast (card_filter_le _ _).trans (place_bound hn K hp)

lemma power_error {p q : ℕ} (hp : p.Prime) (hq : ∃ f : ℕ, 0 < f ∧ q = p^f)
    {x y : ℝ} (hpy : (p:ℝ) ≤ y) (hy : y ≤ x) :
    let w := if q = p then log (p:ℝ) else 0
    let v := (⌊log y / log (q:ℝ)⌋₊ : ℝ) * log (q:ℝ)
    w ≤ v ∧ v ≤ w + if (p:ℝ) ≤ √x then log x else 0 := by
  obtain ⟨f,hf,hq⟩ := hq
  have hpp : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hqq : 1 < (q:ℝ) := by rw [hq,Nat.cast_pow];exact one_lt_pow₀ hpp hf.ne'
  have h0 : 0 < y := by linarith
  have h1 : 1 ≤ y := by linarith
  have hl := log_pos hqq
  have hv := Nat.floor_le (div_nonneg (log_nonneg h1) hl.le)
  have hv' := (le_div_iff₀ hl).mp hv
  dsimp only
  constructor
  · split
    · next he =>
        have hle : 1 ≤ ⌊log y / log (q:ℝ)⌋₊ :=
          Nat.le_floor (by rw [Nat.cast_one,one_le_div hl,he];exact log_le_log (by linarith) hpy)
        have hc : (1:ℝ) ≤ (⌊log y / log (q:ℝ)⌋₊ : ℝ) := by exact_mod_cast hle
        have hh := mul_le_mul_of_nonneg_right hc hl.le
        rw [one_mul] at hh
        rw [← he]; exact hh
    · exact mul_nonneg (Nat.cast_nonneg _) hl.le
  · by_cases h : (p:ℝ) ≤ √x
    · rw [if_pos h]
      exact (hv'.trans (log_le_log h0 hy)).trans (le_add_of_nonneg_left
        (by split;exact log_natCast_nonneg _;exact le_rfl))
    rw [if_neg h,add_zero]
    have hs : y < (p:ℝ)^2 := by
      apply hy.trans_lt
      exact (Real.sqrt_lt (by linarith) (by linarith)).mp (lt_of_not_ge h)
    by_cases he : q = p
    · rw [if_pos he,he]
      have hlt : log y < 2 * log (p:ℝ) := by
        have e := log_lt_log h0 hs
        rw [log_pow] at e
        norm_num at e
        exact e
      have hm : ⌊log y / log (p:ℝ)⌋₊ < 2 :=
        Nat.floor_lt (div_nonneg (log_nonneg h1) (log_pos hpp).le) |>.mpr
          (by push_cast;exact (div_lt_iff₀ (log_pos hpp)).mpr hlt)
      exact mul_le_of_le_one_left (log_pos hpp).le (by exact_mod_cast (show
        ⌊log y / log (p:ℝ)⌋₊ ≤ 1 by omega))
    · rw [if_neg he]
      have hf' : 2 ≤ f := by
        by_contra! h
        rw [show f = 1 by omega,pow_one] at hq
        exact he hq
      have hq' : y < (q:ℝ) := by
        rw [hq,Nat.cast_pow]
        exact hs.trans_le (pow_le_pow_right₀ hpp.le hf')
      have hm : ⌊log y / log (q:ℝ)⌋₊ < 1 :=
        (Nat.floor_lt (div_nonneg (log_nonneg h1) hl.le)).mpr
          (by rw [Nat.cast_one,div_lt_one hl];exact log_lt_log h0 hq')
      simp [show ⌊log y / log (q:ℝ)⌋₊ = 0 by omega]

lemma per_base {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (hn : Module.finrank ℚ L ≤ 24) (K : IntermediateField ℚ L)
    {p : ℕ} (hp : p.Prime) {x y : ℝ} (hpy : (p:ℝ) ≤ y) (hy : y ≤ x) :
    let v := ∑ Q ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)}) (𝓞 K)), (⌊log y / log (Ideal.absNorm Q : ℝ)⌋₊ : ℝ) * log (Ideal.absNorm Q : ℝ)
    let w := (Nat.card {Q : Ideal (𝓞 K) // Ideal.absNorm Q = p} : ℝ) * log (p:ℝ)
    w ≤ v ∧ v ≤ w + if (p:ℝ) ≤ √x then 24 * log x else 0 := by
  let U := (IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)}) (𝓞 K))
  let f (Q : Ideal (𝓞 K)) := (⌊log y / log (Ideal.absNorm Q : ℝ)⌋₊ : ℝ) * log (Ideal.absNorm Q : ℝ)
  let g (Q : Ideal (𝓞 K)) := if Ideal.absNorm Q = p then log (p:ℝ) else 0
  let e := if (p:ℝ) ≤ √x then log x else (0 : ℝ)
  have he (Q : Ideal (𝓞 K)) (hQ : Q ∈ U) : g Q ≤ f Q ∧ f Q ≤ g Q + e := by
    obtain ⟨hpr,ho⟩ := above K hp hQ
    have := base_max hp
    have := Ideal.IsMaximal.of_liesOver_isMaximal Q (Ideal.span {(p:ℤ)})
    have ha : Ideal.absNorm Q = p ^ Q.inertiaDeg ℤ := by
      rw [← Ideal.inertiaDeg'_eq_inertiaDeg (Ideal.span {(p:ℤ)}) Q]
      have : Q.LiesOver (Ideal.span {(p:ℤ)}) := ho
      exact Ideal.absNorm_eq_pow_inertiaDeg' Q hp
    exact power_error hp ⟨_,Ideal.inertiaDeg_pos _ _,ha⟩ hpy hy
  have hg : (Nat.card {Q : Ideal (𝓞 K) // Ideal.absNorm Q = p} : ℝ) * log (p:ℝ) =
      ∑ Q ∈ U, g Q := by
    unfold g U
    rw [coeff_card K hp,← sum_filter,sum_const,nsmul_eq_mul]
  dsimp only
  rw [hg]
  refine ⟨sum_le_sum (fun Q hQ => (he Q hQ).1),?_⟩
  have hh := sum_le_sum (s:=U) (fun Q hQ => (he Q hQ).2)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  apply hh.trans
  apply add_le_add_right
  unfold e
  split
  · apply mul_le_mul_of_nonneg_right
    · exact_mod_cast place_bound hn K hp
    · exact log_nonneg ((show 1 ≤ (p:ℝ) by exact_mod_cast hp.one_le).trans (hpy.trans hy))
  · simp

lemma truncation {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (hn : Module.finrank ℚ L ≤ 24) (K : IntermediateField ℚ L)
    {x y : ℝ} (h1 : 1 ≤ y) (hy : y ≤ x) :
    let A := (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime
    let b := ∑ p ∈ A, ∑ Q ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)}) (𝓞 K)), (⌊log y / log (Ideal.absNorm Q : ℝ)⌋₊ : ℝ) * log (Ideal.absNorm Q : ℝ)
    let a := ∑ p ∈ A, (Nat.card {Q : Ideal (𝓞 K) // Ideal.absNorm Q = p} : ℝ) * log (p:ℝ)
    a ≤ b ∧ b ≤ a + 24 * √x * log x := by
  let A := (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime
  let w (p : ℕ) := (Nat.card {Q : Ideal (𝓞 K) // Ideal.absNorm Q = p} : ℝ) * log (p:ℝ)
  let v (p : ℕ) := ∑ Q ∈ (IsDedekindDomain.primesOverFinset (Ideal.span {(p:ℤ)}) (𝓞 K)), (⌊log y / log (Ideal.absNorm Q : ℝ)⌋₊ : ℝ) * log (Ideal.absNorm Q : ℝ)
  have h (p : ℕ) (hp : p ∈ A) : w p ≤ v p ∧ v p ≤ w p + if (p:ℝ) ≤ √x then 24 * log x else 0 := by
    obtain ⟨hu,hp'⟩ := mem_filter.mp hp
    exact per_base hn K hp' ((Nat.le_floor_iff (by linarith : 0 ≤ y)).mp
      (Nat.lt_succ_iff.mp (mem_range.mp hu))) hy
  refine ⟨sum_le_sum (fun p hp => (h p hp).1),?_⟩
  have hh := sum_le_sum (s:=A) (fun p hp => (h p hp).2)
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at hh
  apply hh.trans
  apply add_le_add_right
  have hs : A.filter (fun p : ℕ => (p:ℝ) ≤ √x) ⊆ Icc 1 ⌊√x⌋₊ := by
    intro p hp
    obtain ⟨ha,hp'⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_filter.mp ha).2.pos,Nat.le_floor hp'⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have hc' := (Nat.cast_le (α:=ℝ) |>.mpr hc).trans (Nat.floor_le (sqrt_nonneg _))
  have hl := log_nonneg (h1.trans hy)
  rw [mul_left_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' (by norm_num)) hl

lemma room {x : ℝ} (hx : 10^20 ≤ x) :
    24 * √x * log x + 24 * (99 * log x) ≤ x/100 := by
  have hx0 : 0 < x := by linarith
  have h : 10000000000 ≤ √x := by
    apply (Real.le_sqrt (by norm_num) hx0.le).mpr
    linarith
  have h' : 100000 ≤ √(√x) := by
    apply (Real.le_sqrt (by norm_num) (sqrt_nonneg _)).mpr
    linarith
  have hl := log_le_sub_one_of_pos (by linarith : 0 < √(√x))
  rw [log_sqrt (sqrt_nonneg _),log_sqrt hx0.le] at hl
  have ha := mul_le_mul_of_nonneg_left (show log x ≤ 4 * √(√x) by linarith)
    (show 0 ≤ 24 * √x + 24 * 99 by positivity)
  have hb := mul_le_mul_of_nonneg_right h' (show 0 ≤ √(√x) by positivity)
  rw [mul_self_sqrt (sqrt_nonneg _)] at hb
  have hc := mul_le_mul_of_nonneg_left hb (sqrt_nonneg x)
  rw [mul_self_sqrt hx0.le] at hc
  linarith only [ha,hb,hc,show 0 ≤ √x * √(√x) by positivity,
    mul_le_mul_of_nonneg_right h (show 0 ≤ √(√x) by positivity)]

lemma counts (hh : H3) : 
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ (L : Type) [Field L] [NumberField L], IsGalois ℚ L →
    Module.finrank ℚ L ≤ 24 → ((NumberField.discr L).natAbs : ℝ) ≤ x^96 →
    ∀ S : Finset ℕ, (∀ p ∈ S, 1 ≤ p) → ((∏ p ∈ S, p : ℕ) : ℝ) < x^3 →
    ∃ T : Finset ℕ,
      (∀ p ∈ T, Nat.Prime p ∧ x/3 < (p:ℝ) ∧ (p:ℝ) < x ∧ p ∉ S ∧
        ¬ p ∣ (NumberField.discr L).natAbs) ∧
      ∀ K : IntermediateField ℚ L,
        let a := ∑ p ∈ T, (Nat.card {Q : Ideal (𝓞 K) // Ideal.absNorm Q = p} : ℝ) *
          Real.log (p:ℝ)
        6*x ≤ 10*a ∧ 10*a ≤ 7*x := by
  obtain ⟨y₀,h⟩ := hh
  refine ⟨max (3*y₀) (10^20),?_⟩
  intro x hx L fL nL hg hn hd S hs hb
  have hx' : 10^20 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  let A := fun y : ℝ => (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime
  let b := x/3
  let c := 99*x/100
  have h1 : 1 ≤ b := by unfold b;linarith
  have h2 : b ≤ c := by unfold b c;linarith
  have h3 : c < x := by unfold c;linarith
  have hm (y : ℝ) (hy : 1 ≤ y) (p : ℕ) : p ∈ A y ↔ (p:ℝ) ≤ y ∧ p.Prime := by
    rw [show A y = (range (⌊y⌋₊+1)).filter Nat.Prime from rfl,mem_filter,mem_range,
      Nat.lt_succ_iff,Nat.le_floor_iff (by linarith)]
  have hsub : A b ⊆ A c := by
    intro p hp
    obtain ⟨hpb,hpp⟩ := (hm b h1 p).mp hp
    exact (hm c (h1.trans h2) p).mpr ⟨hpb.trans h2,hpp⟩
  let U := A c \ A b
  let B := (NumberField.discr L).natAbs * ∏ p ∈ S, p
  have hpos : 0 < B := Nat.mul_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L))
    (prod_pos hs)
  have hB : (B:ℝ) ≤ x^99 := by
    rw [show 99=96+3 by rfl,pow_add,show B = (NumberField.discr L).natAbs * ∏ p ∈ S,p from rfl,Nat.cast_mul]
    exact mul_le_mul hd hb.le (Nat.cast_nonneg _) (by positivity)
  let T := U.filter (fun p => ¬ p ∣ B)
  have hprime (p : ℕ) (hp : p ∈ U) : p.Prime ∧ x/3 < (p:ℝ) ∧ (p:ℝ) < x := by
    obtain ⟨ha,hb'⟩ := mem_sdiff.mp hp
    obtain ⟨hu,hp'⟩ := (hm c (h1.trans h2) p).mp ha
    exact ⟨hp',lt_of_not_ge (fun hl => hb' ((hm b h1 p).mpr ⟨hl,hp'⟩)),hu.trans_lt h3⟩
  refine ⟨T,?_,?_⟩
  · intro p hp
    obtain ⟨hu,hn'⟩ := mem_filter.mp hp
    obtain ⟨hp',hl,hr⟩ := hprime p hu
    refine ⟨hp',hl,hr,fun he => hn' (dvd_mul_of_dvd_right ?_ _),fun he =>
      hn' (dvd_mul_of_dvd_left he _)⟩
    exact dvd_prod_of_mem (fun q => q) he
  intro K
  let w (p : ℕ) := (Nat.card {Q : Ideal (𝓞 K) // Ideal.absNorm Q = p} : ℝ) * log (p:ℝ)
  have hbound (y : ℝ) (hy : b ≤ y) (hy' : y ≤ x) :
      49*y ≤ 50 * ((∑ p ∈ A y,w p) + 24 * √x * log x) ∧ 50 * (∑ p ∈ A y,w p) ≤ 51*y := by
    have h0 : y₀ ≤ y := by
      have hh₀ := (le_max_left _ _).trans hx
      unfold b at hy
      linarith
    have hsq : x ≤ y^2 := by
      have hh' : x ≤ b^2 := by
        unfold b
        nlinarith
      exact hh'.trans (pow_le_pow_left₀ (by linarith) hy _)
    have hd' : ((NumberField.discr L).natAbs : ℝ) ≤ y^192 :=
      hd.trans ((pow_le_pow_left₀ hx0.le hsq 96).trans_eq (by rw [← pow_mul]))
    have ha := h y h0 L hg hn hd' K
    have htr := truncation hn K (h1.trans hy) hy'
    exact ⟨ha.1.trans (mul_le_mul_of_nonneg_left htr.2 (by norm_num)),
      (mul_le_mul_of_nonneg_left htr.1 (by norm_num : (0:ℝ) ≤ 50)).trans ha.2⟩
  have hlow := hbound b le_rfl (h2.trans h3.le)
  have hhigh := hbound c h2 h3.le
  have hsum : (∑ p ∈ T,w p) + (∑ p ∈ U \ T,w p) + (∑ p ∈ A b,w p) = ∑ p ∈ A c,w p := by
    rw [add_comm (∑ p ∈ T,w p),sum_sdiff (filter_subset _ _),sum_sdiff hsub]
  have hloss : (∑ p ∈ U \ T,w p) ≤ 24 * (99*log x) := by
    calc
      _ ≤ ∑ p ∈ U \ T, 24 * log (p:ℝ) := by
        apply sum_le_sum
        intro p hp
        exact mul_le_mul_of_nonneg_right (coefficient_le hn K (hprime p (mem_sdiff.mp hp).1).1)
          (log_natCast_nonneg _)
      _ ≤ 24 * log (B:ℝ) := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mask_bound _ hpos
        intro p hp
        obtain ⟨hU,ht⟩ := mem_sdiff.mp hp
        exact ⟨(hprime p hU).1,Classical.byContradiction fun h' => ht (mem_filter.mpr ⟨hU,h'⟩)⟩
      _ ≤ 24 * (99 * log x) := by
        have h' := log_le_log (Nat.cast_pos.mpr hpos) hB
        rw [log_pow] at h'
        push_cast at h'
        linarith
  have hnon : 0 ≤ ∑ p ∈ U \ T,w p :=
    sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  have hm0 : 0 ≤ 24 * (99 * log x) := hnon.trans hloss
  change 6*x ≤ 10*(∑ p ∈ T,w p) ∧ 10*(∑ p ∈ T,w p) ≤ 7*x
  unfold c at hhigh
  unfold b at hlow
  constructor <;> linarith only [hlow.1,hlow.2,hhigh.1,hhigh.2,hloss,hnon,hm0,
    hsum,room hx',hx0]

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_49937.main := by
  intro hlocal hquot hpnt
  obtain ⟨x₀,hcount⟩ := counts hpnt
  refine ⟨max x₀ (10^9),lt_of_lt_of_le (by norm_num : (0:ℝ) < 10^9) (le_max_right _ _),?_⟩
  intro x hx E hE hN hz
  have hx' : 10^9 ≤ x := (le_max_right _ _).trans hx
  by_contra hn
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

  have hb : ((∏ p ∈ S, p : ℕ) : ℝ) < x^3 :=
    (Nat.cast_le.mpr (bad_product_le E S hS)).trans_lt hN
  have hD : (NumberField.discr L).natAbs ≤ (48 * ∏ p ∈ S, p)^24 := by
    apply @of_inertia L _ nL hgL S pos hnL
    intro p hp h2 hb P hP τ hτ
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨Q,hQ,hm,hu,_⟩ := hlocal E hn p h2 (goodOutside p hb)
    have ht (z : 𝓞 L) : τ • z - z^1 ∈ P := by rw [pow_one]; exact hτ z
    obtain ⟨a,g,he,he'⟩ := transport L hp hP Q hm τ 1 ht (RingHom.id _) (by simp)
    have hin : g ∈ Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
      fun z => by simpa using he' z
    have hfix := hk g (gaussian hi hp h2 hm hin) (hu g hin)
    rw [← he,map_mul,map_mul,map_inv,hfix,mul_one,inv_mul_cancel]

  obtain ⟨T,hT,ha⟩ := hcount x ((le_max_left _ _).trans hx) L hgL hnL
    (discr_window hx' hb hD) S pos hb
  obtain ⟨p,hpT,τ,P,hP,hpP,ht,r,hr⟩ := extract hnL T
    (fun q h => ⟨(hT q h).1,(hT q h).2.2.2.2⟩) (by linarith : 0 < x) ha σ
  obtain ⟨hp,hlo,hhi,hb',_⟩ := hT p hpT
  have h2 : 2 < p := by exact_mod_cast (by linarith : (2:ℝ) < p)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨hjτ,ho⟩ := sign τ j hj (n:=r) (by rw [hr];exact hs)
  have hj' := ht j
  rw [hjτ] at hj'
  have hmod := minus_i P j hj (j:=1) hp h2.ne' hpP (by simpa using hj')
  rw [pow_one] at hmod
  obtain ⟨Q,hQ,hm,_,hu⟩ := hlocal E hn p h2 (goodOutside p hb')
  have hv := (place_iff L hp P).mpr ⟨hP,hpP⟩
  have : CharP (𝓞 (AlgebraicClosure ℚ) ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk Q),Ideal.Quotient.eq_zero_iff_mem]; exact hm)
  obtain ⟨a,g,he,he'⟩ := transport L hp hv Q hm τ p ht (frobenius _ p) (fun _ => rfl)
  have heq (e : ℕ) : a⁻¹*g^e*a = (a⁻¹*g*a)^e := by
    induction e with
    | zero => simp
    | succ m ih => rw [pow_succ g,pow_succ (a⁻¹*g*a),← ih];group
  apply hf (g^r) a (by rw [heq r,map_pow,he];exact hr) (p^r)
  intro n R hR
  exact scalar_odd E g p R (hu hmod (hz p hp hmod hlo hhi) g he' n R hR) r ho

end
end OMA.R_mo_49937_R3
