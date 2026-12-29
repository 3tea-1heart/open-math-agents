import OMAReductions.R_mo_243113_R3
import Mathlib

/-! # Finite-height localizations of complete regular towers are regular

Credit: @bigdegenenergy

A tower limit is stationary, or it is a quotient of the power series ring in
countably many variables over a complete discrete valuation ring by one
element `C w - G`. The localizations of such a quotient at primes of finite
height are regular. This uses Weierstrass preparation after a shear change of
variables and induction on the height.

Reused lemmas, with thanks:
* the namespace `OMA.P420702` holds lemmas copied from the accepted proof of
  mo-420702 by @CoyStan;
* the namespaces `OMA.H3Proof` and `CohenNormalization` hold lemmas copied from the
  accepted proof of
  SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R1.H2.R1.H1, which
  uses the coefficient ring construction of @mattdorman (PR 12944).
-/

-- Credit: @bigdegenenergy

namespace OMA.P420702

variable {R S : Type} [CommRing R] [CommRing S]

lemma height_le_height_extension [IsNoetherianRing R] [IsNoetherianRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] (I : Ideal R) :
    I.height ≤ (I.map (algebraMap R S)).height := by
  rw [Ideal.height_eq_inf_minimalPrimes (I.map _)]
  refine le_iInf₂ fun q hq ↦ ?_
  have := hq.isPrime
  calc
    I.height ≤ (q.under R).height := Ideal.height_mono (Ideal.map_le_iff_le_comap.mp hq.le)
    _ ≤ q.height := by
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (q.under R) q]
      exact le_self_add

open IsLocalRing

lemma completion_map_exists (f : R →+* S) (I : Ideal R) (J : Ideal S)
    (h : I.map f ≤ J) :
    ∃ g : AdicCompletion I R →+* AdicCompletion J S,
      g.comp (algebraMap R _) = (algebraMap S _).comp f := by
  let d (n : ℕ) := Ideal.quotientMap (J ^ n) f
    (Ideal.map_le_iff_le_comap.mp (show (I ^ n).map f ≤ J ^ n by
      rw [Ideal.map_pow]; exact pow_le_pow_left' h n))
  let e (n : ℕ) := (d n).comp (AdicCompletion.evalₐ I n).toRingHom
  have he {m n : ℕ} (hmn : m ≤ n) : (Ideal.Quotient.factorPow J hmn).comp (e n) = e m := by
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := AdicCompletion.mk_surjective I R x
    simp only [e, d, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    apply Ideal.map_le_iff_le_comap.mp (show (I ^ m).map f ≤ J ^ m by
      rw [Ideal.map_pow]; exact pow_le_pow_left' h m)
    have hy := y.property hmn
    simpa [SModEq.sub_mem] using hy.symm
  refine ⟨AdicCompletion.liftRingHom J e he, RingHom.ext fun x ↦ ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  change AdicCompletion.evalₐ J n (AdicCompletion.liftRingHom J e he (AdicCompletion.of I R x)) =
    AdicCompletion.evalₐ J n (AdicCompletion.of J S (f x))
  rw [AdicCompletion.evalₐ_liftRingHom J e he]
  simp [e, d]

lemma completion_surjection (f : R →+* S) (I : Ideal R) (J : Ideal S)
    (hi : I.FG) (hj : J.FG) (hmap : I.map f = J)
    (hs : Function.Surjective ((Ideal.Quotient.mk J).comp f)) :
    ∃ g : AdicCompletion I R →+* AdicCompletion J S,
      Function.Surjective g ∧ g.comp (algebraMap R _) = (algebraMap S _).comp f := by
  obtain ⟨g, hg⟩ := completion_map_exists f I J hmap.le
  let L := I.map (algebraMap R (AdicCompletion I R))
  let K := J.map (algebraMap S (AdicCompletion J S))
  have hLK : L.map g = K := by
    change (I.map _).map g = J.map _
    rw [Ideal.map_map, hg, ← Ideal.map_map, hmap]
  have := AdicCompletion.isAdicComplete_self I hi
  have : IsAdicComplete (L.map g) (AdicCompletion J S) :=
    hLK ▸ AdicCompletion.isAdicComplete_self J hj
  refine ⟨g, surjective_of_mk_map_comp_surjective (I := L) g ?_, hg⟩
  intro z
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨r, hr⟩ := hs (AdicCompletion.evalOneₐ J t)
  use algebraMap R _ r
  apply Ideal.Quotient.eq.mpr
  simp only [hLK, K]
  rw [← AdicCompletion.ker_evalOneₐ_eq_map J hj, RingHom.mem_ker, map_sub, sub_eq_zero]
  change AdicCompletion.evalOneₐ J (g.comp (algebraMap R _) r) = _
  rw [hg]
  exact hr

lemma powerSeries_regular [IsRegularLocalRing R] : IsRegularLocalRing (PowerSeries R) := by
  let c := PowerSeries.constantCoeff (R := R)
  have heq : Ideal.span {(PowerSeries.X : PowerSeries R)} = RingHom.ker c := by
    ext x; exact (Ideal.mem_span_singleton.trans PowerSeries.X_dvd_iff)
  have hX : (PowerSeries.X : PowerSeries R) ∈ maximalIdeal _ := by
    exact fun h ↦ not_isUnit_zero (M₀ := R) (by simpa [c] using h.map c)
  have hd := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson
    (x := (PowerSeries.X : PowerSeries R)) PowerSeries.X_mul_injective
    (by simpa [ringJacobson_eq_maximalIdeal] using hX)
  have hc : Function.Surjective c := PowerSeries.constantCoeff_surj
  rw [heq, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hc)] at hd
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← hd, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), ← Nat.cast_one,
    ← Nat.cast_add, Nat.cast_le]
  have h := PowerSeries.spanFinrank_le_spanFinrank_map_constantCoeff_add_one_of_isPrime
    (P := maximalIdeal (PowerSeries R))
  rwa [map_maximalIdeal_of_surjective c hc] at h

lemma mvPowerSeries_regular [IsRegularLocalRing R] (n : ℕ) :
    IsRegularLocalRing (MvPowerSeries (Fin n) R) := by
  induction n with
  | zero => exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) R).symm.toRingEquiv
  | succ n ih =>
    have := powerSeries_regular (R := MvPowerSeries (Fin n) R)
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.finSuccEquiv R n).symm.toRingEquiv

lemma variables_completion_surjection_of_generators (f : R →+* S) (J : Ideal S) (t : Finset S)
    (ht : Ideal.span (t : Set S) = J)
    (hs : Function.Surjective ((Ideal.Quotient.mk J).comp f)) :
    ∃ (g : AdicCompletion (MvPolynomial.idealOfVars (Fin t.card) R)
      (MvPolynomial (Fin t.card) R) →+* AdicCompletion J S),
      Function.Surjective g ∧ g.comp (algebraMap R _) = (algebraMap S _).comp f := by
  classical
  let e := t.equivFin.symm
  let v : Fin t.card → S := fun i ↦ (e i).val
  let P := MvPolynomial (Fin t.card) R
  let F : P →+* S := MvPolynomial.eval₂Hom f v
  let I := MvPolynomial.idealOfVars (Fin t.card) R
  have hC : F.comp MvPolynomial.C = f := RingHom.ext fun _ ↦ MvPolynomial.eval₂_C ..
  have hmap : I.map F = J := by
    change (Ideal.span (Set.range MvPolynomial.X)).map F = J
    rw [Ideal.map_span, ← Set.range_comp]
    convert ht using 2
    change Set.range (F ∘ MvPolynomial.X) = _
    have hv : F ∘ MvPolynomial.X = v := funext fun _ ↦ MvPolynomial.eval₂_X ..
    rw [hv, show v = Subtype.val ∘ e from rfl, Set.range_comp, e.surjective.range_eq]
    simp
  have hs' : Function.Surjective ((Ideal.Quotient.mk J).comp F) := by
    intro x
    obtain ⟨r, hr⟩ := hs x
    use MvPolynomial.C r
    simpa [RingHom.comp_apply, F, MvPolynomial.eval₂Hom] using hr
  obtain ⟨g, hg, hcomp⟩ := completion_surjection F I J (MvPolynomial.idealOfVars_fg _ _) ⟨t, ht⟩ hmap hs'
  refine ⟨g, hg, ?_⟩
  rw [IsScalarTower.algebraMap_eq R P _, ← RingHom.comp_assoc, hcomp, RingHom.comp_assoc]
  exact congrArg _ hC

lemma variables_completion_surjection (f : R →+* S) (J : Ideal S) (hj : J.FG)
    (hs : Function.Surjective ((Ideal.Quotient.mk J).comp f)) :
    ∃ (n : ℕ) (g : AdicCompletion (MvPolynomial.idealOfVars (Fin n) R)
      (MvPolynomial (Fin n) R) →+* AdicCompletion J S),
      Function.Surjective g ∧ g.comp (algebraMap R _) = (algebraMap S _).comp f := by
  obtain ⟨t, ht⟩ := hj
  exact ⟨t.card, variables_completion_surjection_of_generators f J t ht hs⟩

lemma completion_noetherian [IsNoetherianRing R] (I : Ideal R) :
    IsNoetherianRing (AdicCompletion I R) := by
  obtain ⟨n, g, hg, _⟩ := variables_completion_surjection (RingHom.id R) I
    I.fg_of_isNoetherianRing Ideal.Quotient.mk_surjective
  have := isNoetherianRing_of_ringEquiv (MvPowerSeries (Fin n) R)
    (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) R).toRingEquiv
  exact isNoetherianRing_of_surjective _ _ g hg

/-- At the bottom of a prime chain as long as a generating list for the
maximal ideal, the prime is zero. -/
lemma head_eq_bot_of_length [IsLocalRing R] [IsNoetherianRing R]
    (n : ℕ) (s : Finset R) (hs : Ideal.span (s : Set R) = maximalIdeal R)
    (c : LTSeries (PrimeSpectrum R)) (hc : c.length = n)
    (hn : s.card ≤ n) (hl : c.last.asIdeal = maximalIdeal R) : c.head.asIdeal = ⊥ := by
  classical
  induction n generalizing R with
  | zero =>
    have h : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    exact bot_unique ((show c.head.asIdeal ≤ c.last.asIdeal from c.head_le_last).trans (hl.trans_le (by simp [← hs, h])))
  | succ n ih =>
    have hlt : c.head < c.last := c.strictMono (show (0 : Fin (c.length+1)) < Fin.last _ by
      simp [Fin.lt_def, hc])
    obtain ⟨x, hxs, hx⟩ : ∃ x ∈ s, x ∉ c.head.asIdeal := by
      by_contra! h
      exact hlt.not_ge (show c.last.asIdeal ≤ c.head.asIdeal by
        rw [hl, ← hs]; exact Ideal.span_le.mpr h)
    have hxm : x ∈ maximalIdeal R := hs ▸ Ideal.subset_span hxs
    obtain ⟨q, hx1, hlen, hhead, hlast⟩ := PrimeSpectrum.exist_ltSeries_mem_one_of_mem_last c (hl ▸ hxm)
    let I := Ideal.span {x}
    let g := Ideal.Quotient.mk I
    have hIm : I ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).mpr hxm
    have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (hIm.trans_lt (maximalIdeal.isMaximal R).lt_top).ne
    have : IsLocalRing (R ⧸ I) := .of_surjective' g Ideal.Quotient.mk_surjective
    let e := I.primeSpectrumQuotientOrderIsoZeroLocus.symm
    have hnq : q.length = n+1 := hlen.symm.trans hc
    let idx (i : Fin (n+1)) : Fin (q.length+1) := ⟨i.val + 1, by have := i.isLt; omega⟩
    have hi (i : Fin (n+1)) : (1 : Fin (q.length+1)) ≤ idx i := by
      rw [Fin.one_eq_mk_of_lt (by omega)]
      exact Nat.le_add_left _ _
    let pt (i : Fin (n+1)) : PrimeSpectrum.zeroLocus (R := R) I :=
      ⟨q (idx i), (Ideal.span_singleton_le_iff_mem _).mpr (q.monotone (hi i) hx1)⟩
    let d : LTSeries (PrimeSpectrum (R ⧸ I)) :=
      { length := n
        toFun := fun i ↦ e (pt i)
        step := fun i ↦ e.strictMono (show q (idx i.castSucc) < q (idx i.succ) from
          q.strictMono (show (idx i.castSucc).val < (idx i.succ).val by simp [idx])) }
    have hlastidx : idx (Fin.last n) = Fin.last _ := Fin.ext (by simp [idx, hnq])
    have hdlast : d.last.asIdeal = maximalIdeal (R ⧸ I) := by
      change (q (idx (Fin.last n))).asIdeal.map g = _
      rw [hlastidx]
      change q.last.asIdeal.map g = _
      rw [← hlast, hl, map_maximalIdeal_of_surjective g Ideal.Quotient.mk_surjective]
    let t := (s.erase x).image g
    have hspan : Ideal.span (t : Set (R ⧸ I)) = maximalIdeal _ := by
      have hh := congrArg (Ideal.map g) hs
      rw [map_maximalIdeal_of_surjective g Ideal.Quotient.mk_surjective] at hh
      rw [← hh, ← Finset.insert_erase hxs, Finset.coe_insert, Ideal.span_insert,
        Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      have hzero : g x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      simp [hzero, t, Ideal.map_span]
    have hcard : t.card ≤ n := Finset.card_image_le.trans (by
      have := Finset.card_erase_add_one hxs; omega)
    have hd := ih t hspan d rfl hcard hdlast
    change (q (idx 0)).asIdeal.map g = ⊥ at hd
    have hle : c.head.asIdeal ≤ I := by
      have h0 : c.head.asIdeal ≤ (q (idx 0)).asIdeal := hhead ▸ q.monotone (Fin.zero_le _)
      exact h0.trans (show (q (idx 0)).asIdeal ≤ I by
        intro a ha
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        exact (show g a ∈ (⊥ : Ideal _) from hd ▸ Ideal.mem_map_of_mem g ha))
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I _ (IsNoetherian.noetherian _) _ (hIm.trans (maximalIdeal_le_jacobson _))
    intro z hz
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp (hle hz)
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ((c.head.isPrime.mem_or_mem hz).resolve_left hx)

lemma regularLocal_isDomain [IsRegularLocalRing R] : IsDomain R := by
  let m := maximalIdeal R
  obtain ⟨c, hl, hn⟩ := m.exists_ltSeries_length_eq_height
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank m.fg_of_isNoetherianRing
  have he : (s.card : WithBot ℕ∞) = c.length := by
    rw [hs, IsRegularLocalRing.spanFinrank_maximalIdeal, ← maximalIdeal_height_eq_ringKrullDim (R := R)]
    exact congrArg _ hn.symm
  have h := head_eq_bot_of_length c.length s hspan c rfl (le_of_eq (by exact_mod_cast he)) (congrArg PrimeSpectrum.asIdeal hl)
  have hprime := c.head.isPrime
  rw [h] at hprime
  exact IsDomain.of_bot_isPrime R

section
open IsLocalRing Pointwise RingTheory.Sequence Submodule
variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

end

lemma regular_completion [IsRegularLocalRing R] :
    IsRegularLocalRing (AdicCompletion (maximalIdeal R) R) := by
  let T := AdicCompletion (maximalIdeal R) R
  have : IsNoetherianRing T := completion_noetherian _
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [AdicCompletion.spanFinrank_maximalIdeal_eq, IsRegularLocalRing.spanFinrank_maximalIdeal,
    ← maximalIdeal_height_eq_ringKrullDim (R := T), ← maximalIdeal_height_eq_ringKrullDim (R := R),
    AdicCompletion.maximalIdeal_eq_map, WithBot.coe_le_coe]
  exact height_le_height_extension _

section
open MvPowerSeries

end

section
open IsLocalRing
variable {A T B : Type} [CommRing A] [CommRing T] [CommRing B]
end

section
open IsLocalRing

section
open MvPowerSeries MvPowerSeries.WithPiTopology

end
end

section
open IsLocalRing MvPowerSeries

end

section
open IsLocalRing

lemma formallySmooth_charZero (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨ι,v,hv⟩ := exists_isTranscendenceBasis' K L
  have := hv.isAlgebraic_field
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hv.1

private lemma ratMap_of_charZero_residue [IsLocalRing R] [CharZero (ResidueField R)] :
    Nonempty (ℚ →+* R) := by
  let f := Int.castRingHom R
  have hu (z : nonZeroDivisors ℤ) : IsUnit (f z) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    change residue R (z.val : R) ≠ 0
    rw [map_intCast]
    exact Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero z.2)
  exact ⟨IsLocalization.lift hu⟩

lemma coefficient_field_of_charZero_residue [IsLocalRing R] [CharZero (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R] :
    ∃ f : ResidueField R →+* R, (residue R).comp f = RingHom.id _ := by
  let k := R ⧸ maximalIdeal R
  let : Field k := Ideal.Quotient.field _
  obtain ⟨a⟩ := ratMap_of_charZero_residue (R := R)
  let := a.toAlgebra
  have := formallySmooth_charZero ℚ k
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := maximalIdeal R) (AlgHom.id ℚ k)
  exact ⟨g.toRingHom, RingHom.ext fun x ↦ DFunLike.congr_fun hg x⟩
end

section
open CategoryTheory
open scoped Pointwise
variable [IsLocalRing R] [IsNoetherianRing R]
open scoped TensorProduct
open RingTheory.Sequence
end

section
open scoped Pointwise

end

section FieldSmooth
open Polynomial

private lemma subring_isField {B : Type} [CommRing B] [Nontrivial B] (L : Subring B)
    (h : ∀ x ∈ L, x ≠ 0 → ∃ y ∈ L, x * y = 1) : IsField L where
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro a ha
    obtain ⟨y, hy, hxy⟩ := h a a.2 (fun h ↦ ha (Subtype.ext h))
    exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩

/-- Adjoining a `p`-th root which is not already present keeps a subfield of a ring a field. -/
private lemma adjoin_pth_root (p : ℕ) (hp : p.Prime) (K B : Type) [Field K] [CommRing B]
    (j : K →+* B) (e : B) (a : K) (he : e ^ p = j a) (hna : ∀ b : K, b ^ p ≠ a) :
    ∃ L' : Subring B, j.range ≤ L' ∧ e ∈ L' ∧ (∀ M : Subring B, j.range ≤ M → e ∈ M → L' ≤ M) ∧
      ∀ y ∈ L', y ≠ 0 → ∃ z ∈ L', y * z = 1 := by
  let P : K[X] := X ^ p - C a
  have hirr : Irreducible P := X_pow_sub_C_irreducible_of_prime hp hna
  have : Fact (Irreducible P) := ⟨hirr⟩
  have h0 : eval₂ j e P = 0 := by simp [P, he]
  let φ := AdjoinRoot.lift j e h0
  refine ⟨φ.range, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨AdjoinRoot.of P x, AdjoinRoot.lift_of h0⟩
  · exact ⟨AdjoinRoot.root P, AdjoinRoot.lift_root h0⟩
  · rintro M hM heM _ ⟨y, rfl⟩
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [AdjoinRoot.lift_mk, eval₂_eq_sum_range]
    exact sum_mem fun i _ ↦ mul_mem (hM ⟨_, rfl⟩) (pow_mem heM i)
  · rintro _ ⟨y, rfl⟩ hy
    have hy0 : y ≠ 0 := fun h ↦ hy (by rw [h, map_zero])
    exact ⟨φ y⁻¹, ⟨_, rfl⟩, by rw [← map_mul, mul_inv_cancel₀ hy0, map_one]⟩

/-- A ring map from a field of characteristic `p` lifts across every square-zero
extension of rings of characteristic `p`. A maximal subfield containing the image of
Frobenius maps onto the image of the field. -/
lemma field_lift_square_zero (p : ℕ) [Fact p.Prime] (k B : Type) [Field k] [CommRing B]
    [CharP B p] (I : Ideal B) (hI : I ^ 2 = ⊥) (hI1 : I ≠ ⊤) (f : k →+* B ⧸ I) :
    ∃ g : k →+* B, (Ideal.Quotient.mk I).comp g = f := by
  classical
  have hp : p.Prime := Fact.out
  have hnt : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI1
  have hntB : Nontrivial B :=
    ⟨⟨0, 1, fun h ↦ hI1 ((Ideal.eq_top_iff_one I).mpr (h ▸ I.zero_mem))⟩⟩
  have hfinj : Function.Injective f := f.injective
  have hIp : ∀ i ∈ I, i ^ p = 0 := by
    intro i hi
    have h2 : i ^ 2 = 0 := by
      have : i ^ 2 ∈ I ^ 2 := Ideal.pow_mem_pow hi 2
      rwa [hI, Ideal.mem_bot] at this
    obtain ⟨m, rfl⟩ : ∃ m, p = 2 + m := ⟨p - 2, by have := hp.two_le; omega⟩
    rw [pow_add, h2, zero_mul]
  let M : Subring B := f.range.comap (Ideal.Quotient.mk I)
  let F : Subring B := M.map (frobenius B p)
  have hFM : F ≤ M := by
    rintro _ ⟨b, hb, rfl⟩
    exact pow_mem hb p
  have hFinv : ∀ x ∈ F, x ≠ 0 → ∃ y ∈ F, x * y = 1 := by
    rintro _ ⟨b, ⟨c, hc⟩, rfl⟩ hne
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact hne (hIp b (Ideal.Quotient.eq_zero_iff_mem.mp hc.symm))
    obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (f c⁻¹)
    refine ⟨frobenius B p b', ⟨b', ⟨c⁻¹, hb'.symm⟩, rfl⟩, ?_⟩
    have h1 : b * b' - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ← hc, hb', ← map_mul,
        mul_inv_cancel₀ hc0, map_one, sub_self]
    have h2 := hIp _ h1
    rw [sub_pow_char, one_pow, mul_pow, sub_eq_zero] at h2
    exact h2
  let 𝒮 : Set (Subring B) := {L | F ≤ L ∧ L ≤ M ∧ ∀ x ∈ L, x ≠ 0 → ∃ y ∈ L, x * y = 1}
  have hF : F ∈ 𝒮 := ⟨le_rfl, hFM, hFinv⟩
  obtain ⟨L, hLmax⟩ := zorn_le₀ 𝒮 (by
    intro c hc hchain
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨F, hF, by simp⟩
    · refine ⟨sSup c, ⟨?_, sSup_le fun L hL ↦ (hc hL).2.1, ?_⟩, fun L hL ↦ le_sSup hL⟩
      · obtain ⟨L, hL⟩ := hne
        exact (hc hL).1.trans (le_sSup hL)
      · intro x hx hx0
        obtain ⟨L, hL, hxL⟩ := (Subring.mem_sSup_of_directedOn hne hchain.directedOn).mp hx
        obtain ⟨y, hy, hxy⟩ := (hc hL).2.2 x hxL hx0
        exact ⟨y, le_sSup hL hy, hxy⟩)
  obtain ⟨hFL, hLM, hLinv⟩ := hLmax.prop
  have hsurj : ∀ x : k, ∃ l ∈ L, Ideal.Quotient.mk I l = f x := by
    intro x
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective (f x)
    have heM : e ∈ M := ⟨x, he.symm⟩
    have haL : e ^ p ∈ L := hFL ⟨e, heM, rfl⟩
    let : Field L := (subring_isField L hLinv).toField
    obtain ⟨L', hLL', heL', hmin, hinv⟩ :=
      adjoin_pth_root p hp L B L.subtype e ⟨e ^ p, haL⟩ rfl (by
        intro b hb
        have hb' : (b : B) ^ p = e ^ p := congrArg Subtype.val hb
        obtain ⟨y, hy⟩ := hLM b.2
        have h1 : (e - b) ^ p = 0 := by rw [sub_pow_char, hb', sub_self]
        have h2 : f ((x - y) ^ p) = 0 := by
          rw [map_pow, map_sub, hy, ← he, ← map_sub, ← map_pow, h1, map_zero]
        have h3 : x = y := sub_eq_zero.mp
          ((pow_eq_zero_iff hp.ne_zero).mp ((map_eq_zero_iff f hfinj).mp h2))
        exact hcon b b.2 (by rw [← hy, h3]))
    have hle : L ≤ L' := fun x hx ↦ hLL' ⟨⟨x, hx⟩, rfl⟩
    have hL'S : L' ∈ 𝒮 := ⟨hFL.trans hle,
      hmin M (by rintro _ ⟨x, rfl⟩; exact hLM x.2) heM, hinv⟩
    exact hcon e (hLmax.le_of_ge hL'S hle heL') he
  have hinjL : ∀ l ∈ L, Ideal.Quotient.mk I l = 0 → l = 0 := by
    intro l hl h0
    by_contra hne
    obtain ⟨y, _, hy⟩ := hLinv l hl hne
    have := congrArg (Ideal.Quotient.mk I) hy
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  choose g hgL hg using hsurj
  have huniq : ∀ (x : k) (l : B), l ∈ L → Ideal.Quotient.mk I l = f x → l = g x := by
    intro x l hl h
    exact sub_eq_zero.mp (hinjL _ (sub_mem hl (hgL x)) (by rw [map_sub, h, hg, sub_self]))
  exact ⟨{ toFun := g
           map_one' := (huniq 1 1 L.one_mem (by rw [map_one, map_one])).symm
           map_mul' := fun x y ↦ (huniq _ _ (mul_mem (hgL x) (hgL y))
             (by rw [map_mul, map_mul, hg, hg])).symm
           map_zero' := (huniq 0 0 L.zero_mem (by rw [map_zero, map_zero])).symm
           map_add' := fun x y ↦ (huniq _ _ (add_mem (hgL x) (hgL y))
             (by rw [map_add, map_add, hg, hg])).symm }, RingHom.ext hg⟩

/-- Every field of characteristic `p` is formally smooth over the prime field. -/
lemma formallySmooth_zmod_field (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra (ZMod p) k] :
    Algebra.FormallySmooth (ZMod p) k := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI f
  by_cases hI1 : I = ⊤
  · have hB : Subsingleton B := by
      have h : (⊥ : Ideal B) = ⊤ := by rw [← hI, hI1, Ideal.top_pow]
      have h1 : (1 : B) ∈ (⊥ : Ideal B) := h ▸ Submodule.mem_top
      exact subsingleton_of_zero_eq_one (Ideal.mem_bot.mp h1).symm
    have hQ : Subsingleton (B ⧸ I) := ⟨fun x y ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Subsingleton.elim x y]⟩
    exact ⟨{ toFun := fun _ ↦ 0
             map_one' := Subsingleton.elim _ _
             map_mul' := fun _ _ ↦ Subsingleton.elim _ _
             map_zero' := rfl
             map_add' := fun _ _ ↦ Subsingleton.elim _ _
             commutes' := fun _ ↦ Subsingleton.elim _ _ }, AlgHom.ext fun x ↦ Subsingleton.elim _ _⟩
  · have hntB : Nontrivial B :=
      ⟨⟨0, 1, fun h ↦ hI1 ((Ideal.eq_top_iff_one I).mpr (h ▸ I.zero_mem))⟩⟩
    have : CharP B p := charP_of_injective_algebraMap (algebraMap (ZMod p) B).injective p
    obtain ⟨g, hg⟩ := field_lift_square_zero p k B I hI hI1 f.toRingHom
    refine ⟨{ g with commutes' := fun r ↦ ?_ }, AlgHom.ext fun x ↦ DFunLike.congr_fun hg x⟩
    exact DFunLike.congr_fun
      (Subsingleton.elim (g.comp (algebraMap (ZMod p) k)) (algebraMap (ZMod p) B)) r

end FieldSmooth


/-- A surjective image of a complete Noetherian local ring is complete. -/
lemma adicComplete_of_surjective [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [IsLocalRing S] (f : R →+* S)
    (hf : Function.Surjective f) : IsAdicComplete (maximalIdeal S) S := by
  have : IsNoetherianRing S := isNoetherianRing_of_surjective R S f hf
  let := f.toAlgebra
  have hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S :=
    map_maximalIdeal_of_surjective f hf
  have hpre : IsPrecomplete (maximalIdeal R) S := by
    rw [← AdicCompletion.of_surjective_iff]
    let g : R →ₗ[R] S := Algebra.linearMap R S
    intro y
    obtain ⟨x, rfl⟩ := AdicCompletion.map_surjective (maximalIdeal R) (f := g) hf y
    obtain ⟨r, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal R) R x
    exact ⟨g r, (AdicCompletion.map_of (maximalIdeal R) g r).symm⟩
  have h2 : IsPrecomplete (maximalIdeal S) S := hm ▸ IsPrecomplete.map_algebraMap_iff.mpr hpre
  exact { }

/-- Quotienting a regular local ring by a parameter outside the square of the
maximal ideal gives a regular local ring with fewer generators. -/
lemma regular_quotient_parameter [IsRegularLocalRing R] {x : R} (hx : x ∈ maximalIdeal R)
    (hx2 : x ∉ maximalIdeal R ^ 2) :
    ∃ (_ : IsRegularLocalRing (R ⧸ Ideal.span {x})),
      (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank < (maximalIdeal R).spanFinrank := by
  classical
  let m := maximalIdeal R
  let κ := ResidueField R
  let V := CotangentSpace R
  let f := Ideal.Quotient.mk (Ideal.span {x})
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr
    (((Ideal.span_singleton_le_iff_mem _).mpr hx).trans_lt (maximalIdeal.isMaximal R).lt_top).ne
  have : IsLocalRing (R ⧸ Ideal.span {x}) := .of_surjective' f hf
  have : IsDomain R := regularLocal_isDomain
  have hx0 : x ≠ 0 := fun h ↦ hx2 (h ▸ Ideal.zero_mem _)
  let v : V := m.toCotangent ⟨x, hx⟩
  have hv : v ≠ 0 := fun h ↦ hx2 ((Ideal.toCotangent_eq_zero m ⟨x, hx⟩).mp h)
  let N : Submodule κ V := Submodule.span κ {v}
  have hrank : Module.finrank κ V = m.spanFinrank :=
    congrArg Cardinal.toNat (rank_cotangentSpace_eq_spanrank_maximalIdeal (R := R))
  have hN : Module.finrank κ N = 1 := finrank_span_singleton hv
  have hq : Module.finrank κ (V ⧸ N) + 1 = m.spanFinrank := by
    rw [← hrank, ← hN]
    exact Submodule.finrank_quotient_add_finrank N
  let bq := Module.finBasis κ (V ⧸ N)
  have hlift : ∀ i, ∃ y : m, N.mkQ (m.toCotangent y) = bq i := fun i ↦ by
    obtain ⟨w, hw⟩ := N.mkQ_surjective (bq i)
    obtain ⟨y, rfl⟩ := m.toCotangent_surjective w
    exact ⟨y, hw⟩
  choose y hy using hlift
  have hspanV : Submodule.span κ (m.toCotangent '' (Set.range y ∪ {⟨x, hx⟩})) = ⊤ := by
    rw [Set.image_union, Set.image_singleton, Submodule.span_union, sup_comm]
    rw [← Submodule.map_mkQ_eq_top]
    rw [Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
    have : (N.mkQ ∘ m.toCotangent ∘ y) = bq := funext hy
    rw [this]
    exact bq.span_eq
  have hspanR : Submodule.span R (Set.range y ∪ {⟨x, hx⟩}) = ⊤ :=
    CotangentSpace.span_image_eq_top_iff.mp hspanV
  have hm : Ideal.span (Subtype.val '' (Set.range y ∪ {⟨x, hx⟩}) : Set R) = m := by
    have h := congrArg (Submodule.map m.subtype) hspanR
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h
    exact h
  let T : Finset (R ⧸ Ideal.span {x}) := Finset.univ.image fun i ↦ f (y i)
  have hm' : maximalIdeal (R ⧸ Ideal.span {x}) = Ideal.span (T : Set (R ⧸ Ideal.span {x})) := by
    rw [← map_maximalIdeal_of_surjective f hf]
    change m.map f = _
    rw [← hm, Ideal.map_span]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨_, ⟨z, hz | hz, rfl⟩, rfl⟩
      · obtain ⟨i, rfl⟩ := hz
        exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      · rw [Set.mem_singleton_iff.mp hz]
        have : f x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
        change f x ∈ _
        rw [this]
        exact Ideal.zero_mem _
    · apply Ideal.span_mono
      intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      exact ⟨_, ⟨y i, Or.inl ⟨i, rfl⟩, rfl⟩, rfl⟩
  have hgen : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ Module.finrank κ (V ⧸ N) := by
    rw [hm']
    refine (Submodule.spanFinrank_span_le_ncard_of_finite T.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp)
  have hlt : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank < m.spanFinrank := by omega
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_, hlt⟩
  have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim (x := x)
    (IsRegular.of_ne_zero hx0).left.isSMulRegular hx
  have h1 : (m.spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have hdim' : ((maximalIdeal (R ⧸ Ideal.span {x})).height : WithBot ℕ∞) + 1 =
      (m.spanFinrank : WithBot ℕ∞) := by
    rw [maximalIdeal_height_eq_ringKrullDim, hdim, h1]
  have hdim'' : (maximalIdeal (R ⧸ Ideal.span {x})).height + 1 = (m.spanFinrank : ℕ∞) := by
    exact_mod_cast hdim'
  rw [← maximalIdeal_height_eq_ringKrullDim]
  have h2 : ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : ℕ∞) + 1 ≤
      (maximalIdeal (R ⧸ Ideal.span {x})).height + 1 := by
    rw [hdim'']
    exact_mod_cast hlt
  exact_mod_cast (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp h2

private abbrev quotientPowerMap (f : R →+* S) (I : Ideal R) (n : ℕ) :=
  Ideal.quotientMap ((I.map f)^n) f (Ideal.map_le_iff_le_comap.mp (Ideal.map_pow f I n).le)

private lemma flat_quotientPowerMap (f : R →+* S) (hf : f.Flat) (I : Ideal R) (n : ℕ) :
    (quotientPowerMap f I n).Flat := by
  let := f.toAlgebra
  have : Module.Flat R S := hf
  let L := I^n
  have h : (algebraMap (R ⧸ L) (S ⧸ L.map (algebraMap R S))).Flat :=
    RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_linearEquiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S L).toLinearEquiv)
  let e := Ideal.quotEquivOfEq (Ideal.map_pow f I n)
  rw [show quotientPowerMap f I n = e.toRingHom.comp (algebraMap (R ⧸ L) (S ⧸ L.map (algebraMap R S))) from
    RingHom.ext fun x ↦ by obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x; rfl]
  exact h.comp (RingHom.Flat.of_bijective e.bijective)

private lemma square_zero_transition (I : Ideal R) (n : ℕ) :
    (RingHom.ker (Ideal.Quotient.factorPow I (Nat.le_succ (n+1))))^2 = ⊥ := by
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, ← pow_mul]
  exact eq_bot_mono (Ideal.map_mono (Ideal.pow_le_pow_right (by omega))) (Ideal.map_quotient_self _)

/-- Flatness and formal smoothness on the special fiber give formal smoothness at every
positive level of the adic filtration. -/
lemma formallySmooth_quotient_powers (f : R →+* S) (hf : f.Flat) (I : Ideal R)
    (hs : (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).FormallySmooth) (n : ℕ) :
    (quotientPowerMap f I (n+1)).FormallySmooth := by
  induction n with
  | zero =>
    let e := Ideal.quotEquivOfEq (pow_one I)
    let d := Ideal.quotEquivOfEq (pow_one (I.map f))
    have he : quotientPowerMap f I 1 = d.symm.toRingHom.comp
        ((Ideal.quotientMap (I.map f) f Ideal.le_comap_map).comp e.toRingHom) :=
      RingHom.ext fun x ↦ by obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
    rw [he]
    exact ((RingHom.FormallySmooth.of_bijective e.bijective).comp hs).comp (.of_bijective d.symm.bijective)
  | succ n ih =>
    let F := quotientPowerMap f I (n+2)
    let u := Ideal.Quotient.factorPow I (Nat.le_succ (n+1))
    let v := Ideal.Quotient.factorPow (I.map f) (Nat.le_succ (n+1))
    apply RingHom.FormallySmooth.of_flat_of_ker_eq_map_of_square_zero F (flat_quotientPowerMap f hf I _)
      u v _ (Ideal.Quotient.factor_surjective _) (Ideal.Quotient.factor_surjective _) _ (square_zero_transition I n) _ ih
    · apply RingHom.ext
      intro x
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    · dsimp only [u,v,Ideal.Quotient.factorPow]
      rw [Ideal.Quotient.factor_ker, Ideal.Quotient.factor_ker, Ideal.map_map, ← Ideal.map_pow f I (n+1), Ideal.map_map]
      rfl

private lemma smooth_square_lift {A B C D : Type} [CommRing A] [CommRing B]
    [CommRing C] [CommRing D] (u : A →+* B) (h : u.FormallySmooth)
    (v : C →+* D) (hv : Function.Surjective v) (hn : IsNilpotent (RingHom.ker v))
    (a : A →+* C) (b : B →+* D) (hc : b.comp u = v.comp a) :
    ∃ c : B →+* C, c.comp u = a ∧ v.comp c = b := by
  let := u.toAlgebra
  let := a.toAlgebra
  let := (v.comp a).toAlgebra
  have : Algebra.FormallySmooth A B := h
  let b' : B →ₐ[A] D := { b with commutes' := DFunLike.congr_fun hc }
  let v' : C →ₐ[A] D := { v with commutes' := fun _ ↦ rfl }
  let c := Algebra.FormallySmooth.liftOfSurjective b' v' hv hn
  exact ⟨c.toRingHom, RingHom.ext c.commutes, RingHom.ext
    (Algebra.FormallySmooth.liftOfSurjective_apply b' v' hv hn)⟩

private lemma adic_lift_step {T : Type} [CommRing T] (f : R →+* S) (I : Ideal R)
    (u : R →+* T) (J : Ideal T) (hle : I.map u ≤ J) (n : ℕ)
    (hs : (quotientPowerMap f I (n+2)).FormallySmooth)
    (g : S →+* T ⧸ J^(n+1)) (hg : g.comp f = (Ideal.Quotient.mk _).comp u) :
    ∃ h : S →+* T ⧸ J^(n+2), h.comp f = (Ideal.Quotient.mk _).comp u ∧
      (Ideal.Quotient.factorPow J (Nat.le_succ (n+1))).comp h = g := by
  let a := Ideal.quotientMap (J^(n+2)) u (Ideal.map_le_iff_le_comap.mp (by
    rw [Ideal.map_pow]; exact pow_le_pow_left' hle _ : (I^(n+2)).map u ≤ _))
  have hk : (I.map f)^(n+2) ≤ RingHom.ker g := by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap, RingHom.comap_ker, hg, ← RingHom.comap_ker]
    rw [Ideal.mk_ker, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact (pow_le_pow_left' hle _).trans (Ideal.pow_le_pow_right (Nat.le_succ _))
  let b := Ideal.Quotient.lift _ g hk
  let v := Ideal.Quotient.factorPow J (Nat.le_succ (n+1))
  obtain ⟨c,hc,hd⟩ := smooth_square_lift _ hs v (Ideal.Quotient.factor_surjective _)
    ⟨2,square_zero_transition J n⟩ a b (RingHom.ext fun x ↦ by
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact DFunLike.congr_fun hg r)
  exact ⟨c.comp (Ideal.Quotient.mk _), RingHom.ext fun r ↦ DFunLike.congr_fun hc (Ideal.Quotient.mk _ r),
    RingHom.ext fun s ↦ DFunLike.congr_fun hd (Ideal.Quotient.mk _ s)⟩

private lemma adic_lift_family {T : Type} [CommRing T] (f : R →+* S) (hf : f.Flat)
    (I : Ideal R) (hs : (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).FormallySmooth)
    (u : R →+* T) (J : Ideal T) (hle : I.map u ≤ J)
    (g : S →+* T ⧸ J) (hg : g.comp f = (Ideal.Quotient.mk J).comp u) :
    ∃ F : (n : ℕ) → S →+* T ⧸ J^n,
      (∀ {m n} (hmn : m ≤ n), (Ideal.Quotient.factorPow J hmn).comp (F n) = F m) ∧
      (∀ n, (F n).comp f = (Ideal.Quotient.mk _).comp u) ∧
      (Ideal.Quotient.factor (show J^1 ≤ J by simp)).comp (F 1) = g := by
  let L (n : ℕ) := {v : S →+* T ⧸ J^n // v.comp f = (Ideal.Quotient.mk _).comp u}
  let e := Ideal.quotEquivOfEq (pow_one J)
  let first : L 1 := ⟨e.symm.toRingHom.comp g, RingHom.ext fun r ↦ congrArg e.symm (DFunLike.congr_fun hg r)⟩
  have step (n : ℕ) (v : L (n+1)) := adic_lift_step f I u J hle n
    (formallySmooth_quotient_powers f hf I hs (n+1)) v.val v.property
  let seq : (n : ℕ) → L (n+1) := Nat.rec first fun n v ↦ ⟨(step n v).choose,(step n v).choose_spec.1⟩
  let F : (n : ℕ) → S →+* T ⧸ J^n
    | 0 => (Ideal.Quotient.factorPow J (Nat.zero_le 1)).comp first.val
    | n+1 => (seq n).val
  have succ (n : ℕ) : (Ideal.Quotient.factorPow J n.le_succ).comp (F (n+1)) = F n := by
    cases n with
    | zero => rfl
    | succ n => exact (step n (seq n)).choose_spec.2
  have compat {m n : ℕ} (hmn : m ≤ n) : (Ideal.Quotient.factorPow J hmn).comp (F n) = F m := by
    induction n, hmn using Nat.le_induction with
    | base => simp [Ideal.Quotient.factorPow]
    | succ n h ih =>
      have he : Ideal.Quotient.factorPow J (Nat.le_succ_of_le h) =
          (Ideal.Quotient.factorPow J h).comp (Ideal.Quotient.factorPow J n.le_succ) :=
        (Ideal.Quotient.factor_comp _ _).symm
      rw [he, RingHom.comp_assoc, succ, ih]
  refine ⟨F,compat,?_,RingHom.ext fun x ↦ e.apply_symm_apply _⟩
  intro n
  cases n with
  | zero => exact RingHom.ext fun r ↦ congrArg (Ideal.Quotient.factorPow J (Nat.zero_le 1)) (DFunLike.congr_fun first.property r)
  | succ n => exact (seq n).property

lemma adic_lift_of_flat_smooth_fiber {T : Type} [CommRing T] (f : R →+* S) (hf : f.Flat)
    (I : Ideal R) (hs : (Ideal.quotientMap (I.map f) f Ideal.le_comap_map).FormallySmooth)
    (u : R →+* T) (J : Ideal T) [IsAdicComplete J T] (hle : I.map u ≤ J)
    (g : S →+* T ⧸ J) (hg : g.comp f = (Ideal.Quotient.mk J).comp u) :
    ∃ h : S →+* T, h.comp f = u ∧ (Ideal.Quotient.mk J).comp h = g := by
  obtain ⟨F,compat,hbase,hfirst⟩ := adic_lift_family f hf I hs u J hle g hg
  let G := AdicCompletion.liftRingHom J F compat
  let d := (AdicCompletion.ofAlgEquiv J).symm
  refine ⟨d.toRingHom.comp G, RingHom.ext fun r ↦ ?_, RingHom.ext fun s ↦ ?_⟩
  · apply d.symm.injective
    change d.symm (d _) = _
    rw [d.symm_apply_apply]
    apply AdicCompletion.ext_evalₐ
    intro n
    simp only [G, AdicCompletion.evalₐ_liftRingHom]
    exact DFunLike.congr_fun (hbase n) r
  · change Ideal.Quotient.mk J (d (G s)) = _
    rw [AdicCompletion.mk_ofAlgEquiv_symm_eq_evalOneₐ, ← AdicCompletion.factorₐ_evalₐ_one]
    simp only [G, AdicCompletion.evalₐ_liftRingHom]
    exact DFunLike.congr_fun hfirst s

/-- Lift a specified residue map from an unramified coefficient domain, including
the case of an imperfect residue field. -/
private lemma unramified_quotient_family [IsLocalRing R] [IsDomain R] [CharZero R]
    (p : ℕ) [Fact p.Prime] (hm : maximalIdeal R = Ideal.span {(p : R)})
    (J : Ideal S) (hp : (p : S) ∈ J) (i : ResidueField R →+* S ⧸ J) :
    ∃ F : (n : ℕ) → R →+* S ⧸ J^n,
      (∀ {m n} (h : m ≤ n),(Ideal.Quotient.factorPow J h).comp (F n) = F m) ∧
      (Ideal.Quotient.factor (show J^1 ≤ J by simp)).comp (F 1) = i.comp (residue R) := by
  let I := Ideal.span {(p : ℤ)}
  let f := algebraMap ℤ R
  let u := algebraMap ℤ S
  have he : I.map f = maximalIdeal R := by simp [I, f, Ideal.map_span, hm]
  let e := Int.quotientSpanNatEquivZMod p
  let d := Ideal.quotEquivOfEq he
  let F := Ideal.quotientMap (I.map f) f Ideal.le_comap_map
  let z : ZMod p →+* ResidueField R := d.toRingHom.comp (F.comp e.symm.toRingHom)
  let : Algebra (ZMod p) (ResidueField R) := z.toAlgebra
  have hz : z.FormallySmooth := formallySmooth_zmod_field p (ResidueField R)
  have heq : F = d.symm.toRingHom.comp (z.comp e.toRingHom) :=
    RingHom.ext fun x ↦ by change _ = d.symm (d (F (e.symm (e x)))); simp
  have hs : F.FormallySmooth := heq ▸ ((RingHom.FormallySmooth.of_bijective e.bijective).comp hz).comp
    (.of_bijective d.symm.bijective)
  have hle : I.map u ≤ J := by simpa [I,u,Ideal.map_span, Ideal.span_singleton_le_iff_mem] using hp
  obtain ⟨F,hF,_,h₁⟩ := adic_lift_family f (RingHom.flat_algebraMap_iff.mpr inferInstance)
    I hs u J hle (i.comp (residue R)) (Subsingleton.elim _ _)
  exact ⟨F,hF,h₁⟩

lemma lift_unramified_coefficients [IsLocalRing R] [IsDomain R] [CharZero R]
    (p : ℕ) [Fact p.Prime] (hm : maximalIdeal R = Ideal.span {(p : R)})
    (J : Ideal S) [IsAdicComplete J S] (hp : (p : S) ∈ J) (i : ResidueField R →+* S ⧸ J) :
    ∃ c : R →+* S, (Ideal.Quotient.mk J).comp c = i.comp (residue R) := by
  let I := Ideal.span {(p : ℤ)}
  let f := algebraMap ℤ R
  let u := algebraMap ℤ S
  have he : I.map f = maximalIdeal R := by simp [I, f, Ideal.map_span, hm]
  let e := Int.quotientSpanNatEquivZMod p
  let d := Ideal.quotEquivOfEq he
  let F := Ideal.quotientMap (I.map f) f Ideal.le_comap_map
  let z : ZMod p →+* ResidueField R := d.toRingHom.comp (F.comp e.symm.toRingHom)
  let : Algebra (ZMod p) (ResidueField R) := z.toAlgebra
  have hz : z.FormallySmooth := formallySmooth_zmod_field p (ResidueField R)
  have heq : F = d.symm.toRingHom.comp (z.comp e.toRingHom) :=
    RingHom.ext fun x ↦ by change _ = d.symm (d (F (e.symm (e x)))); simp
  have hs : F.FormallySmooth := heq ▸ ((RingHom.FormallySmooth.of_bijective e.bijective).comp hz).comp
    (.of_bijective d.symm.bijective)
  have hle : I.map u ≤ J := by simpa [I,u,Ideal.map_span, Ideal.span_singleton_le_iff_mem] using hp
  obtain ⟨c,_,hc⟩ := adic_lift_of_flat_smooth_fiber f (RingHom.flat_algebraMap_iff.mpr inferInstance)
    I hs u J hle (i.comp (residue R)) (Subsingleton.elim _ _)
  exact ⟨c,hc⟩

section CohenConstruction
variable {B L : Type} [CommRing B] [Field L]

private lemma inverse_in_field_range {k A : Type} [Field k] [CommRing A] [Nontrivial A]
    (g : k →+* A) {x y : A} (hx : x ∈ g.range) (h : x*y=1) : y ∈ g.range := by
  obtain ⟨z,rfl⟩ := hx
  have hz : z ≠ 0 := by intro e; simp [e] at h
  refine ⟨z⁻¹,?_⟩
  calc
    g z⁻¹ = g z⁻¹ * (g z * y) := by rw [h,mul_one]
    _ = y := by rw [← mul_assoc,← map_mul, inv_mul_cancel₀ hz,map_one,one_mul]

private structure CoefficientStage (p : ℕ) (v : B →+* L) (K : Subfield L) where
  ring : Subring B
  mem_field : ∀ x ∈ ring, v x ∈ K
  onto : ∀ t : K, ∃ x ∈ ring, v x = t
  inverse_mem : ∀ x ∈ ring, ∀ y, x*y=1 → y ∈ ring
  products : ∀ x ∈ ring, v x = 0 → ∀ y ∈ ring, v y = 0 →
    ∃ z ∈ ring, x*y = (p : B)*z

private lemma refine_coefficient_stage (p : ℕ) [Fact p.Prime] [CharP L p]
    (v : B →+* L) (K : Subfield L) (C : CoefficientStage p v K) :
    ∃ D : CoefficientStage p v K, D.ring ≤ C.ring ∧
      (∀ x ∈ C.ring, (p : B)*x ∈ D.ring) ∧
      ∀ x ∈ D.ring, v x = 0 → ∃ z ∈ C.ring, x = (p : B)*z := by
  let c : C.ring →+* K := (v.comp C.ring.subtype).codRestrict K fun x ↦ C.mem_field x x.2
  have hc : Function.Surjective c := fun t ↦ by
    obtain ⟨x,hx,ht⟩ := C.onto t
    exact ⟨⟨x,hx⟩,Subtype.ext ht⟩
  let I := Ideal.span {(p : C.ring)}
  let q := Ideal.Quotient.mk I
  have hp0 : c (p : C.ring) = 0 := by rw [map_natCast]; exact CharP.cast_eq_zero K p
  have hIc : I ≤ RingHom.ker c := (Ideal.span_singleton_le_iff_mem _).mpr hp0
  let u := Ideal.Quotient.lift I c hIc
  have hu : Function.Surjective u := fun t ↦ by obtain ⟨x,rfl⟩ := hc t; exact ⟨q x,rfl⟩
  have : Nontrivial (C.ring ⧸ I) := u.domain_nontrivial
  have : CharP (C.ring ⧸ I) p := by
    have H : (p : C.ring ⧸ I) = 0 := (map_natCast q p) ▸ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    obtain ⟨n,hn⟩ := CharP.exists (C.ring ⧸ I)
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp ((CharP.cast_eq_zero_iff _ n p).mp H) with e | e
    · exact False.elim (one_ne_zero (show (1 : C.ring ⧸ I) = 0 by simpa [e] using CharP.cast_eq_zero (C.ring ⧸ I) n))
    · exact e ▸ hn
  have hn : (RingHom.ker u)^2 = ⊥ := by
    rw [pow_two,eq_bot_iff]
    apply Ideal.mul_le.mpr
    intro x hx y hy
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    have ha : v a = 0 := congrArg Subtype.val (show c a = 0 from hx)
    have hb : v b = 0 := congrArg Subtype.val (show c b = 0 from hy)
    obtain ⟨z,hz,he⟩ := C.products a a.2 ha b b.2 hb
    apply Ideal.mem_bot.mpr
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr ⟨⟨z,hz⟩,Subtype.ext he⟩
  let e := RingHom.quotientKerEquivOfSurjective hu
  obtain ⟨g,hg⟩ := field_lift_square_zero p K _ _ hn (RingHom.ker_ne_top u) e.symm.toRingHom
  have hgu (t : K) : u (g t) = t := (congrArg e (DFunLike.congr_fun hg t)).trans (e.apply_symm_apply t)
  let A := g.range.comap q
  let D := A.map C.ring.subtype
  have hDC : D ≤ C.ring := fun x ⟨a,_,he⟩ ↦ he ▸ a.2
  have hpD (x : B) (hx : x ∈ C.ring) : (p : B)*x ∈ D := by
    refine ⟨(p : C.ring)*⟨x,hx⟩,?_,rfl⟩
    change q _ ∈ g.range
    rw [map_mul, show q (p : C.ring) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),zero_mul]
    exact g.range.zero_mem
  have hdiv (x : B) (hx : x ∈ D) (hv : v x = 0) : ∃ z ∈ C.ring, x = (p : B)*z := by
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨t,ht⟩ := (show q a ∈ g.range from ha)
    have heq : t = 0 := (hgu t).symm.trans (by rw [ht]; exact Subtype.ext hv)
    have hq : q a = 0 := ht.symm.trans (heq ▸ map_zero g)
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    exact ⟨z,z.2,congrArg Subtype.val hz⟩
  refine ⟨⟨D,fun x hx ↦ C.mem_field x (hDC hx),?_,?_,?_⟩,hDC,hpD,hdiv⟩
  · intro t
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (g t)
    exact ⟨x,⟨x,⟨t,hx.symm⟩,rfl⟩,congrArg Subtype.val ((congrArg u hx).trans (hgu t))⟩
  · intro x hx y he
    obtain ⟨a,ha,rfl⟩ := hx
    let b : C.ring := ⟨y,C.inverse_mem a a.2 y he⟩
    exact ⟨b,inverse_in_field_range g ha (show q a*q b=1 by rw [← map_mul,show a*b=1 from Subtype.ext he,map_one]),rfl⟩
  · intro x hx hv y hy hw
    obtain ⟨a,ha,rfl⟩ := hdiv x hx hv
    obtain ⟨b,hb,rfl⟩ := hdiv y hy hw
    exact ⟨p*(a*b),hpD _ (C.ring.mul_mem ha hb),by ring⟩

private lemma coefficient_intersection (p : ℕ) [Fact p.Prime] [CharP L p]
    (v : B →+* L) (hv : Function.Surjective v)
    (hk : RingHom.ker v = Ideal.span {(p : B)}) (K : Subfield L)
    [IsAdicComplete (Ideal.span {(p : B)}) B] [IsDomain B] (hp : (p : B) ≠ 0) :
    ∃ D : Subring B, (∀ x ∈ D, v x ∈ K) ∧ (∀ t : K, ∃ x ∈ D, v x = t) ∧
      (∀ x ∈ D, ∀ y, x*y=1 → y ∈ D) ∧ (∀ y : B, (p : B)*y ∈ D → y ∈ D) := by
  let I := Ideal.span {(p : B)}
  have hzero : v (p : B) = 0 := by rw [map_natCast,CharP.cast_eq_zero]
  let C₀ := K.toSubring.comap v
  have div {x : B} (h : v x = 0) : ∃ a : B, x = p*a :=
    Ideal.mem_span_singleton.mp (hk ▸ (show x ∈ RingHom.ker v from h))
  have p_mem (x : B) : (p : B)*x ∈ C₀ := by
    change v _ ∈ K
    rw [map_mul,hzero,zero_mul]; exact K.zero_mem
  let first : CoefficientStage p v K := {
    ring := C₀
    mem_field := fun _ h ↦ h
    onto := fun t ↦ by obtain ⟨x,hx⟩ := hv t; exact ⟨x,show v x ∈ K from hx ▸ t.2,hx⟩
    inverse_mem := fun x hx y h ↦ by
      change v y ∈ K
      have hh : v x * v y = 1 := by rw [← map_mul,h,map_one]
      have h0 : v x ≠ 0 := fun h ↦ by simp [h] at hh
      have he : v y = (v x)⁻¹ := by field_simp [h0]; simpa [mul_comm] using hh
      exact he ▸ K.inv_mem hx
    products := fun x _ hx y _ hy ↦ by
      obtain ⟨a,rfl⟩ := div hx
      obtain ⟨b,rfl⟩ := div hy
      exact ⟨p*(a*b),p_mem _,by ring⟩ }
  let step := refine_coefficient_stage p v K
  let C : ℕ → CoefficientStage p v K := Nat.rec first fun _ A ↦ (step A).choose
  have down (n : ℕ) : (C (n+1)).ring ≤ (C n).ring := (step (C n)).choose_spec.1
  have times (n : ℕ) := (step (C n)).choose_spec.2.1
  have divide (n : ℕ) := (step (C n)).choose_spec.2.2
  have thick (n : ℕ) : ∀ x : B, (p : B)^(n+1)*x ∈ (C n).ring := by
    induction n with
    | zero => simpa [C,first] using p_mem
    | succ n ih =>
      intro x
      rw [pow_succ',mul_assoc]
      exact times n _ (ih x)
  have near (n : ℕ) : ∀ x ∈ (C n).ring, ∃ y ∈ (C (n+1)).ring, x-y ∈ I^(n+1) := by
    induction n with
    | zero =>
      intro x hx
      obtain ⟨y,hy,he⟩ := (C 1).onto ⟨v x,(C 0).mem_field x hx⟩
      exact ⟨y,hy,by rw [pow_one,show I = RingHom.ker v from hk.symm]; change v (x-y)=0; rw [map_sub,he]; simp⟩
    | succ n ih =>
      intro x hx
      obtain ⟨y,hy,he⟩ := (C (n+2)).onto ⟨v x,(C (n+1)).mem_field x hx⟩
      have hm := (C (n+1)).ring.sub_mem hx (down (n+1) hy)
      obtain ⟨a,ha,hd⟩ := divide n (x-y) hm (by rw [map_sub,he]; simp)
      obtain ⟨b,hb,hab⟩ := ih a ha
      refine ⟨y+p*b,(C (n+2)).ring.add_mem hy (times (n+1) _ hb),?_⟩
      have hh : x-(y+p*b) = p*(a-b) := by rw [mul_sub,← hd]; ring
      rw [hh,pow_succ']
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hab
  let D := ⨅ n, (C n).ring
  have memD {x : B} : x ∈ D ↔ ∀ n, x ∈ (C n).ring := Subring.mem_iInf
  refine ⟨D,fun x hx ↦ (C 0).mem_field x (memD.mp hx 0),?_,
    fun x hx y h ↦ memD.mpr fun n ↦ (C n).inverse_mem x (memD.mp hx n) y h,?_⟩
  · intro t
    obtain ⟨x,hx,ht⟩ := (C 0).onto t
    let a : (n : ℕ) → (C n).ring := Nat.rec (⟨x,hx⟩ : (C 0).ring) fun n z ↦
      ⟨(near n z z.2).choose,(near n z z.2).choose_spec.1⟩
    let f (n : ℕ) : B := (a n).val
    have hs (n : ℕ) : f n - f (n+1) ∈ I^(n+1) := (near n (a n).val (a n).2).choose_spec.2
    have hmn {m n : ℕ} (h : m ≤ n) : f m - f n ∈ I^m := by
      induction n,h using Nat.le_induction with
      | base => simp
      | succ n h ih =>
        rw [show f m - f (n+1) = (f m-f n)+(f n-f (n+1)) by abel]
        exact (I^m).add_mem ih (Ideal.pow_le_pow_right (Nat.le_succ_of_le h) (hs n))
    obtain ⟨z,hz⟩ := (inferInstance : IsPrecomplete I B).prec (f := f) fun h ↦ by
      simpa only [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top] using hmn h
    have H (n : ℕ) : f n-z ∈ I^n := by simpa only [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top] using hz n
    have hlim (n : ℕ) : f (n+1)-z ∈ (C n).ring := by
      obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (show f (n+1)-z ∈ Ideal.span {(p:B)^(n+1)} from
        (Ideal.span_singleton_pow (p:B) (n+1)) ▸ H (n+1))
      exact hw ▸ thick n w
    refine ⟨z,memD.mpr fun n ↦ ?_,?_⟩
    · have h := (C n).ring.sub_mem (down n (a (n+1)).2) (hlim n)
      simpa [f] using h
    · have h : f 0 - z ∈ I := by
        rw [show f 0-z = (f 0-f 1)+(f 1-z) by abel]
        exact I.add_mem (by simpa using hs 0) (by simpa using H 1)
      have : v (f 0-z) = 0 := (show f 0-z ∈ RingHom.ker v from hk.symm ▸ h)
      rw [map_sub,sub_eq_zero] at this
      exact this.symm.trans ht
  · intro y hy
    refine memD.mpr fun n ↦ ?_
    obtain ⟨z,hz,he⟩ := divide n _ (memD.mp hy (n+1)) (by rw [map_mul,hzero,zero_mul])
    exact (mul_left_cancel₀ hp he).symm ▸ hz

/-- Every field of characteristic p is the residue field of a mixed-characteristic
discrete valuation ring with uniformizer p. -/
lemma exists_coefficient_DVR (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (_ : CharZero V),
      maximalIdeal V = Ideal.span {(p : V)} ∧ Nonempty (ResidueField V ≃+* k) := by
  let L := AlgebraicClosure k
  let B := WittVector p L
  let i := algebraMap k L
  let K := i.fieldRange
  let v : B →+* L := WittVector.constantCoeff
  have hp : Irreducible (p : B) := WittVector.irreducible p
  obtain ⟨D,hK,honto,hinv,hsat⟩ := coefficient_intersection p v (WittVector.constantCoeff_surjective p)
    WittVector.ker_constantCoeff K hp.ne_zero
  have hlocal : IsLocalHom D.subtype := ⟨fun x hx ↦ by
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
    exact isUnit_iff_exists_inv.mpr ⟨⟨y,hinv x x.2 _ hy⟩,Subtype.ext hy⟩⟩
  have hirr : Irreducible (p : D) := ⟨fun h ↦ hp.not_isUnit (h.map D.subtype),
    fun y z he ↦ (hp.isUnit_or_isUnit (congrArg Subtype.val he)).imp
      ((isUnit_map_iff D.subtype y).mp) ((isUnit_map_iff D.subtype z).mp)⟩
  have hpow (n : ℕ) (y : B) (h : (p : B)^n*y ∈ D) : y ∈ D := by
    induction n with
    | zero => simpa using h
    | succ n ih => exact ih (hsat _ (by simpa only [pow_succ',mul_assoc] using h))
  have : IsDiscreteValuationRing D := by
    apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    refine ⟨(p : D),hirr,?_⟩
    intro x hx
    obtain ⟨n,b,hb⟩ := WittVector.exists_eq_pow_p_mul' (x : B) (fun h ↦ hx (Subtype.ext h))
    let y : D := ⟨b,hpow n b (hb ▸ x.2)⟩
    have hu : IsUnit y := (isUnit_map_iff D.subtype y).mp b.isUnit
    exact ⟨n,hu.unit,Subtype.ext (show (p : B)^n * (hu.unit : D).val = (x:B) by rw [hu.unit_spec]; exact hb.symm)⟩
  let g : D →+* K := (v.comp D.subtype).codRestrict K fun x ↦ hK x x.2
  have hsur : Function.Surjective g := fun t ↦ by
    obtain ⟨x,hx,he⟩ := honto t
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  have hker : RingHom.ker g = maximalIdeal D := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective g hsur)
  let e := (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsur)
  let d : k →+* K := i.codRestrict K fun x ↦ ⟨x,rfl⟩
  have hd : Function.Surjective d := fun x ↦ by obtain ⟨a,ha⟩ := x.property; exact ⟨a,Subtype.ext ha⟩
  have : CharZero D := by
    obtain ⟨n,hn⟩ := CharP.exists D
    rcases CharP.char_is_prime_or_zero D n with hn' | rfl
    · have h := congrArg (v.comp D.subtype) (CharP.cast_eq_zero D n)
      rw [map_natCast,map_zero,CharP.cast_eq_zero_iff L p] at h
      rcases (Nat.dvd_prime hn').mp h with h | h
      · exact False.elim ((Fact.out : p.Prime).ne_one h)
      · exact False.elim (hirr.ne_zero (h ▸ CharP.cast_eq_zero D n))
    · exact CharP.charP_to_charZero _
  exact ⟨D,_,inferInstance,inferInstance,inferInstance,hirr.maximalIdeal_eq,⟨e.trans (RingEquiv.ofBijective d ⟨d.injective,hd⟩).symm⟩⟩
end CohenConstruction

lemma complete_coefficient_DVR (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (_ : CharZero V)
      (_ : IsAdicComplete (maximalIdeal V) V),
      maximalIdeal V = Ideal.span {(p : V)} ∧ Nonempty (ResidueField V ≃+* k) := by
  obtain ⟨D,_,_,_,_,hm,⟨e⟩⟩ := exists_coefficient_DVR p k
  let V := AdicCompletion (maximalIdeal D) D
  let j := algebraMap D V
  have : IsRegularLocalRing V := regular_completion
  have : IsDomain V := regularLocal_isDomain
  have hj : Function.Injective j := AdicCompletion.of_injective _ _
  have : CharZero V := ⟨fun a b h ↦ Nat.cast_injective (R := D) (hj (by simpa only [map_natCast] using h))⟩
  have hV : maximalIdeal V = Ideal.span {(p : V)} := by
    exact AdicCompletion.maximalIdeal_eq_map.trans ((congrArg (Ideal.map j) hm).trans (by rw [Ideal.map_span,Set.image_singleton,map_natCast]))
  have hnf : ¬IsField V := fun H ↦ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : V) ≠ 0)
    (Ideal.mem_bot.mp ((isField_iff_maximalIdeal_eq.mp H) ▸ (hV ▸ Ideal.mem_span_singleton_self _ : (p : V) ∈ maximalIdeal V)))
  have : IsDiscreteValuationRing V := ((IsDiscreteValuationRing.TFAE V hnf).out 4 0).mp
    (show (maximalIdeal V).IsPrincipal from ⟨_,hV⟩)
  let d := RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective D)
  exact ⟨V,_,inferInstance,inferInstance,inferInstance,inferInstance,hV,⟨d.symm.trans e⟩⟩

lemma absolute_coefficient_map [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (_ : CharZero V)
      (_ : IsAdicComplete (maximalIdeal V) V) (c : V →+* R) (_ : IsLocalHom c),
      maximalIdeal V = Ideal.span {(p : V)} ∧ Function.Surjective ((residue R).comp c) := by
  obtain ⟨V,_,_,_,_,_,hm,⟨e⟩⟩ := complete_coefficient_DVR p (ResidueField R)
  have hpR : (p : R) ∈ maximalIdeal R := by rw [← residue_eq_zero_iff,map_natCast]; exact CharP.cast_eq_zero _ p
  obtain ⟨c,hc⟩ := lift_unramified_coefficients p hm _ hpR e.toRingHom
  have : IsLocalHom c := ((local_hom_TFAE c).out 2 0).mp (by
    rw [hm,Ideal.map_span,Set.image_singleton,map_natCast,Ideal.span_singleton_le_iff_mem]; exact hpR)
  exact ⟨V,_,inferInstance,inferInstance,inferInstance,inferInstance,c,inferInstance,hm,hc ▸ e.surjective.comp residue_surjective⟩

private lemma realize_quotient_family {A C : Type} [CommRing A] [CommRing C] (N : Ideal C)
    (F : (n : ℕ) → A →+* C ⧸ N^n)
    (hF : ∀ {m n} (h : m ≤ n),(Ideal.Quotient.factorPow N h).comp (F n) = F m)
    (J : Ideal R) [IsAdicComplete J R] (u : C →+* R) (hu : N.map u ≤ J) :
    ∃ h : A →+* R, ∀ n x z, Ideal.Quotient.mk (N^n) z = F n x →
      Ideal.Quotient.mk (J^n) (h x) = Ideal.Quotient.mk (J^n) (u z) := by
  let q (n : ℕ) := Ideal.quotientMap (J^n) u (Ideal.map_le_iff_le_comap.mp (by
    rw [Ideal.map_pow]; exact pow_le_pow_left' hu n : (N^n).map u ≤ J^n))
  let G (n : ℕ) := (q n).comp (F n)
  have compat {m n : ℕ} (hmn : m ≤ n) : (Ideal.Quotient.factorPow J hmn).comp (G n) = G m := by
    apply RingHom.ext
    intro x
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (F n x)
    have h := DFunLike.congr_fun (hF hmn) x
    change Ideal.Quotient.factorPow N hmn (F n x) = F m x at h
    change Ideal.Quotient.factorPow J hmn (q n (F n x)) = q m (F m x)
    rw [← h,← hz]
    rfl
  let d := (AdicCompletion.ofAlgEquiv J).symm
  refine ⟨d.toRingHom.comp (AdicCompletion.liftRingHom J G compat),?_⟩
  intro n x z hz
  change Ideal.Quotient.mk _ (d _) = _
  rw [AdicCompletion.mk_ofAlgEquiv_symm,AdicCompletion.evalₐ_liftRingHom]
  change q n (F n x) = _
  rw [← hz]; rfl

/-- A specified map from a complete unramified coefficient DVR lifts along a
surjection of complete local rings. The residue field extension can be inseparable. -/
lemma lift_coefficient_presentation {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CharZero V] [IsAdicComplete (maximalIdeal V) V]
    (p : ℕ) [Fact p.Prime] (hm : maximalIdeal V = Ideal.span {(p : V)})
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] [IsNoetherianRing S] [IsLocalRing S]
    (u : R →+* S) (hu : Function.Surjective u) (i : V →+* S) [IsLocalHom i] :
    ∃ g : V →+* R, u.comp g = i := by
  let C : Subring (R × V) := {
    carrier := {z | u z.1 = i z.2}
    zero_mem' := by simp
    one_mem' := by simp
    add_mem' := fun {a b} ha hb ↦ by change u (a.1+b.1) = i (a.2+b.2); rw [map_add,map_add,ha,hb]
    mul_mem' := fun {a b} ha hb ↦ by change u (a.1*b.1) = i (a.2*b.2); rw [map_mul,map_mul,ha,hb]
    neg_mem' := fun {a} ha ↦ by change u (-a.1) = i (-a.2); rw [map_neg,map_neg,ha] }
  let b := (RingHom.fst R V).comp C.subtype
  let c := (RingHom.snd R V).comp C.subtype
  have hc : Function.Surjective c := fun x ↦ by
    obtain ⟨z,hz⟩ := hu (i x)
    exact ⟨⟨(z,x),hz⟩,rfl⟩
  let N := (maximalIdeal V).comap c
  let r := (residue V).comp c
  have hN : RingHom.ker r = N := by ext x; exact residue_eq_zero_iff (c x)
  let e := (Ideal.quotEquivOfEq hN.symm).trans (RingHom.quotientKerEquivOfSurjective (residue_surjective.comp hc))
  have hpm : (p : V) ∈ maximalIdeal V := hm ▸ Ideal.mem_span_singleton_self _
  have hpN : (p : C) ∈ N := show c (p : C) ∈ maximalIdeal V by rwa [map_natCast]
  obtain ⟨F,hF,hfirst⟩ := unramified_quotient_family p hm N hpN e.symm.toRingHom
  have : IsLocalHom u := IsLocalHom.of_surjective u hu
  have hNb : N.map b ≤ maximalIdeal R := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    change b z ∈ maximalIdeal R
    rw [← maximalIdeal_comap u]
    change u (b z) ∈ maximalIdeal S
    rw [show u (b z) = i (c z) from z.2]
    exact map_nonunit i _ hz
  obtain ⟨h,hh⟩ := realize_quotient_family N F hF _ b hNb
  obtain ⟨a,ha⟩ := realize_quotient_family N F hF _ c Ideal.map_comap_le
  have hra : (residue V).comp a = residue V := RingHom.ext fun x ↦ by
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (F 1 x)
    have h₁ := congrArg (Ideal.Quotient.factor (show (maximalIdeal V)^1 ≤ _ from (pow_one _).le)) (ha 1 x z hz)
    change residue V (a x) = residue V (c z) at h₁
    have h₂ := DFunLike.congr_fun hfirst x
    change Ideal.Quotient.factor (show N^1 ≤ N by simp) (F 1 x) = e.symm (residue V x) at h₂
    rw [← hz] at h₂
    exact h₁.trans ((congrArg e h₂).trans (e.apply_symm_apply _))
  have hma : (maximalIdeal V).map a = maximalIdeal V := by rw [hm,Ideal.map_span,Set.image_singleton,map_natCast]
  have hsur : Function.Surjective a := by
    have : IsHausdorff ((maximalIdeal V).map a) V := by rw [hma]; infer_instance
    apply surjective_of_mk_map_comp_surjective a (I := maximalIdeal V)
    rw [hma]; exact hra ▸ residue_surjective
  have hinj : Function.Injective a := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hn
    have hk := eq_maximalIdeal ((RingHom.ker_isPrime a).isMaximal hn)
    have H : a (p : V) = 0 := (show (p : V) ∈ RingHom.ker a from hk ▸ hpm)
    rw [map_natCast] at H
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) H
  have H : u.comp h = i.comp a := RingHom.ext fun x ↦ by
    apply (IsHausdorff.eq_iff_smodEq (I := maximalIdeal S)).mpr
    intro n
    obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (F n x)
    have mapdiff {D : Type} [CommRing D] [IsLocalRing D] (g : D →+* S) [IsLocalHom g] {x y : D}
        (H : Ideal.Quotient.mk ((maximalIdeal D)^n) x = Ideal.Quotient.mk _ y) :
        g x - g y ∈ (maximalIdeal S)^n := by
      rw [← map_sub]
      have h := Ideal.mem_map_of_mem g (Ideal.Quotient.eq.mp H)
      rw [Ideal.map_pow] at h
      exact pow_le_pow_left' (map_maximalIdeal_le g) n h
    have H1 := mapdiff u (hh n x z hz)
    have H2 := mapdiff i (ha n x z hz)
    rw [show i (c z) = u (b z) from z.2.symm] at H2
    simpa only [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,RingHom.comp_apply,sub_sub_sub_cancel_right]
      using ((maximalIdeal S)^n).sub_mem H1 H2
  let E := RingEquiv.ofBijective a ⟨hinj,hsur⟩
  exact ⟨h.comp E.symm.toRingHom,RingHom.ext fun x ↦
    (DFunLike.congr_fun H (E.symm x)).trans (congrArg i (E.apply_symm_apply x))⟩

private lemma dimension_series_regular (V : Type) [CommRing V] [IsRegularLocalRing V] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) V) = ringKrullDim V + n := by
  induction n with
  | zero => rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) V).toRingEquiv]; simp
  | succ n ih =>
    let B := MvPowerSeries (Fin n) V
    have : IsRegularLocalRing B := mvPowerSeries_regular n
    let c := PowerSeries.constantCoeff (R := B)
    have hker : Ideal.span {(PowerSeries.X : PowerSeries B)} = RingHom.ker c := by
      ext x; exact Ideal.mem_span_singleton.trans PowerSeries.X_dvd_iff
    have hx : (PowerSeries.X : PowerSeries B) ∈ maximalIdeal _ :=
      fun h ↦ not_isUnit_zero (M₀ := B) (by simpa [c] using h.map c)
    have hd := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim
      (x := (PowerSeries.X : PowerSeries B)) PowerSeries.X_mul_injective hx
    rw [hker, ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective (f := c) PowerSeries.constantCoeff_surj)] at hd
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv V n).toRingEquiv, ← hd,
      show ringKrullDim B = _ from ih, Nat.cast_add_one, add_assoc]

/-- For a surjection between regular local rings whose dimensions differ by one,
the kernel is generated by a parameter. -/
lemma kernel_parameter_of_codimension_one [IsRegularLocalRing R] [IsRegularLocalRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    (hd : ringKrullDim R = ringKrullDim S + 1) :
    ∃ x ∉ maximalIdeal R ^ 2, RingHom.ker f = Ideal.span {x} := by
  classical
  let m := maximalIdeal R
  let n := maximalIdeal S
  have hn : n.spanFinrank + 1 = m.spanFinrank := by
    exact_mod_cast (show (n.spanFinrank : WithBot ℕ∞) + 1 = m.spanFinrank by
      rw [IsRegularLocalRing.spanFinrank_maximalIdeal,IsRegularLocalRing.spanFinrank_maximalIdeal,hd])
  have : IsLocalHom f := IsLocalHom.of_surjective f hf
  have hm : n.comap f = m := maximalIdeal_comap f
  obtain ⟨x,hx,h2⟩ : ∃ x ∈ RingHom.ker f, x ∉ m^2 := by
    by_contra! h
    obtain ⟨t,ht,hts⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank n.fg_of_isNoetherianRing
    let u := Function.surjInv hf
    let L := Ideal.span (u '' (t : Set S))
    have hL : L.map f = n := by
      rw [show L = _ from rfl,Ideal.map_span,← Set.image_comp,
        (Function.rightInverse_surjInv hf).comp_eq_id, Set.image_id]
      exact hts
    have he := congrArg (Ideal.comap f) hL
    rw [Ideal.comap_map_of_surjective f hf,← RingHom.ker_eq_comap_bot,hm] at he
    have H : m ≤ L ⊔ m • m := by
      rw [smul_eq_mul,← pow_two]
      exact he.ge.trans (sup_le_sup_left (show RingHom.ker f ≤ m^2 from h) L)
    have hle := Submodule.le_of_le_smul_of_le_jacobson_bot m.fg_of_isNoetherianRing
      (maximalIdeal_le_jacobson (R := R) _) H
    have heq : m = L := hle.antisymm (le_sup_left.trans he.le)
    have hcard : m.spanFinrank ≤ t.card := by
      rw [heq]
      exact (Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (t.finite_toSet.image u)).trans
        ((Set.ncard_image_le t.finite_toSet).trans_eq (Set.ncard_coe_finset t))
    omega
  have hxm : x ∈ m := le_maximalIdeal (RingHom.ker_ne_top f) hx
  obtain ⟨reg,_⟩ := regular_quotient_parameter hxm h2
  let I := Ideal.span {x}
  let g := Ideal.Quotient.lift I f ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  have hg : Function.Surjective g := fun y ↦ by
    obtain ⟨r,rfl⟩ := hf y
    exact ⟨Ideal.Quotient.mk _ r,rfl⟩
  have : IsDomain R := regularLocal_isDomain
  have hx0 : x ≠ 0 := fun h ↦ h2 (h ▸ Ideal.zero_mem _)
  have drop := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim (x := x)
    (IsRegular.of_ne_zero hx0).left.isSMulRegular hxm
  have : IsDomain (R ⧸ I) := regularLocal_isDomain
  have hinj : Function.Injective g := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    apply eq_bot_iff.mpr
    intro z hz
    by_contra h0
    have hne : z ≠ 0 := h0
    have hh := ringKrullDim_succ_le_of_surjective g hg (mem_nonZeroDivisors_of_ne_zero hne) hz
    change ringKrullDim S + 1 ≤ ringKrullDim (R ⧸ Ideal.span {x}) at hh
    have H : ringKrullDim S + 1 + 1 ≤ ringKrullDim S + 1 := by
      exact (add_le_add_left hh 1).trans_eq (drop.trans hd)
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)] at H
    have : n.spanFinrank + 1 + 1 ≤ n.spanFinrank + 1 := by exact_mod_cast H
    omega
  exact ⟨x,h2,le_antisymm (fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mp
    (hinj (show g (Ideal.Quotient.mk _ r) = g 0 by rw [map_zero]; exact hr)))
    ((Ideal.span_singleton_le_iff_mem _).mpr hx)⟩

section
open MvPowerSeries Pointwise
private lemma completion_ext_into_local [IsLocalRing S] [IsNoetherianRing S]
    (I : Ideal R) (hI : I.FG) (F G : AdicCompletion I R →+* S)
    (he : F.comp (algebraMap R _) = G.comp (algebraMap R _))
    (hm : I.map (F.comp (algebraMap R _)) ≤ maximalIdeal S) : F = G := by
  let A := AdicCompletion I R
  let i := algebraMap R A
  let K := I.map i
  have H (f : A →+* S) (hf : I.map (f.comp i) ≤ maximalIdeal S) (n : ℕ) {z : A}
      (hz : z ∈ K ^ n) : f z ∈ maximalIdeal S ^ n := by
    apply (show (K ^ n).map f ≤ maximalIdeal S ^ n from ?_) (Ideal.mem_map_of_mem f hz)
    rw [Ideal.map_pow, show K.map f = I.map (f.comp i) from Ideal.map_map i f]
    exact pow_le_pow_left' hf n
  ext1 z
  apply sub_eq_zero.mp
  apply (show (⨅ n : ℕ, maximalIdeal S ^ n) = ⊥ from Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal S).ne_top).le
  rw [Submodule.mem_iInf]
  
  intro n
  obtain ⟨r,hr⟩ := Submodule.mkQ_surjective (I^n • (⊤ : Ideal R)) (AdicCompletion.eval I R n z)
  have hz : z - i r ∈ K ^ n := by
    change z - algebraMap R A r ∈ (I.map (algebraMap R A)) ^ n
    rw [← Ideal.map_pow, ← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map]
    change z - i r ∈ (I ^ n • (⊤ : Submodule R A))
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hr.symm
  have hF := H F hm n hz
  have hG := H G (he ▸ hm) n hz
  convert (maximalIdeal S ^ n).sub_mem hF hG using 1
  rw [map_sub, map_sub, show F (i r) = G (i r) from DFunLike.congr_fun he r]
  abel

lemma powerSeries_hom_ext_local (k : Type) [CommRing k] (n : ℕ) [IsLocalRing S] [IsNoetherianRing S]
    (F G : MvPowerSeries (Fin n) k →+* S) (hC : F.comp C = G.comp C)
    (hX : ∀ i, F (X i) = G (X i)) (hm : ∀ i, F (X i) ∈ maximalIdeal S) : F = G := by
  let P := MvPolynomial (Fin n) k
  let I := MvPolynomial.idealOfVars (Fin n) k
  let e := MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) k
  let i := algebraMap P (AdicCompletion I P)
  let c := MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin n) (R := k)
  have hmap (z : P) : e.symm (i z) = c z := e.symm.commutes z
  have hpoly : F.comp c = G.comp c := MvPolynomial.ringHom_ext (fun r ↦ by
    simpa [c] using DFunLike.congr_fun hC r) (fun j ↦ by simpa [c] using hX j)
  have he : (F.comp e.symm.toRingHom).comp i = (G.comp e.symm.toRingHom).comp i := by
    apply RingHom.ext; intro z; change F (e.symm (i z)) = G (e.symm (i z))
    rw [hmap]; exact DFunLike.congr_fun hpoly z
  have hle : I.map ((F.comp e.symm.toRingHom).comp i) ≤ maximalIdeal S := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro z ⟨j,rfl⟩
    change F (e.symm (i (MvPolynomial.X j))) ∈ maximalIdeal S
    rw [hmap]; simpa [c] using hm j
  have h := completion_ext_into_local I (MvPolynomial.idealOfVars_fg _ _) _ _ he hle
  exact RingHom.ext fun x ↦ by simpa using DFunLike.congr_fun h (e x)

end

end OMA.P420702

namespace OMA.H3Proof

open IsLocalRing Ideal Module
open scoped Pointwise

section PBasis

variable (k : Type) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

end PBasis

section CohenRingConstruction

variable (k : Type) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
variable (B : Set k)

end CohenRingConstruction

section CohenRingMap

variable (R : Type) [CommRing R] [IsLocalRing R]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField R) p]

end CohenRingMap

section IteratedPowerSeries

lemma powerSeries_mem_maximalIdeal_iff {A : Type*} [CommRing A] [IsLocalRing A]
    (f : PowerSeries A) :
    f ∈ maximalIdeal (PowerSeries A) ↔ PowerSeries.constantCoeff f ∈ maximalIdeal A := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]

lemma powerSeries_X_mem_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A] :
    (PowerSeries.X : PowerSeries A) ∈ maximalIdeal (PowerSeries A) := by
  rw [powerSeries_mem_maximalIdeal_iff, PowerSeries.constantCoeff_X]
  exact (maximalIdeal A).zero_mem

lemma powerSeries_map_constantCoeff_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A] :
    (maximalIdeal (PowerSeries A)).map PowerSeries.constantCoeff = maximalIdeal A := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    exact (powerSeries_mem_maximalIdeal_iff f).mp hf
  · intro a ha
    have hCa : PowerSeries.C a ∈ maximalIdeal (PowerSeries A) := by
      rw [powerSeries_mem_maximalIdeal_iff, PowerSeries.constantCoeff_C]
      exact ha
    have := Ideal.mem_map_of_mem PowerSeries.constantCoeff hCa
    simpa using this

lemma powerSeries_mem_span_X_pow_of_coeff_zero {A : Type*} [CommRing A] :
    ∀ (k : ℕ) (f : PowerSeries A),
      (∀ i < k, PowerSeries.coeff i f = 0) → f ∈ Ideal.span {(PowerSeries.X : PowerSeries A) ^ k} := by
  intro k
  induction k with
  | zero =>
    intro f _
    simp
  | succ k ih =>
    intro f hf
    have hf0 : PowerSeries.constantCoeff f = 0 := by
      have := hf 0 (Nat.succ_pos k)
      simpa using this
    let g : PowerSeries A := PowerSeries.mk fun i => PowerSeries.coeff (i + 1) f
    have hfg : f = PowerSeries.X * g := by
      ext i
      cases i with
      | zero => simpa using hf0
      | succ i =>
        rw [PowerSeries.coeff_succ_X_mul]
        simp [g]
    have hg : ∀ i < k, PowerSeries.coeff i g = 0 := fun i hi => by
      simp only [g, PowerSeries.coeff_mk]
      exact hf (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (ih g hg)
    rw [Ideal.mem_span_singleton]
    refine ⟨q, ?_⟩
    rw [hfg, hq, pow_succ']
    ring

lemma ideal_pow_mono_left {A : Type*} [CommRing A] {I J : Ideal A} (h : I ≤ J) (k : ℕ) :
    I ^ k ≤ J ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih h

lemma powerSeries_mem_maximalIdeal_pow_iff {A : Type*} [CommRing A] [IsLocalRing A] :
    ∀ (k : ℕ) (f : PowerSeries A),
      f ∈ maximalIdeal (PowerSeries A) ^ k ↔
        ∀ i < k, PowerSeries.coeff i f ∈ maximalIdeal A ^ (k - i) := by
  intro k
  induction k with
  | zero =>
    intro f
    simp
  | succ k ih =>
    intro f
    constructor
    · intro hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro a ha b hb i hi
        rw [PowerSeries.coeff_mul]
        refine Ideal.sum_mem _ fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        by_cases hp2 : p.2 = 0
        · have hp1 : p.1 = i := by omega
          rw [hp1, hp2]
          have hb0 : PowerSeries.coeff 0 b ∈ maximalIdeal A := by
            have := (powerSeries_mem_maximalIdeal_iff b).mp hb
            simpa using this
          by_cases hik : i < k
          · have ha1 : PowerSeries.coeff i a ∈ maximalIdeal A ^ (k - i) := (ih a).mp ha i hik
            have hmul := Ideal.mul_mem_mul ha1 hb0
            have hsub : k + 1 - i = (k - i) + 1 := by omega
            rw [hsub, pow_succ]
            exact hmul
          · have hik_eq : i = k := by omega
            rw [hik_eq]
            have hsub : k + 1 - k = 1 := by omega
            rw [hsub, pow_one]
            exact (maximalIdeal A).mul_mem_left _ hb0
        · have hp1_lt : p.1 < k := by omega
          have ha1 : PowerSeries.coeff p.1 a ∈ maximalIdeal A ^ (k - p.1) := (ih a).mp ha p.1 hp1_lt
          have hle : k + 1 - i ≤ k - p.1 := by omega
          exact (maximalIdeal A ^ (k + 1 - i)).mul_mem_right _ (Ideal.pow_le_pow_right hle ha1)
      · intro a b ha hb i hi
        rw [map_add]
        exact Ideal.add_mem _ (ha i hi) (hb i hi)
    · intro hf
      let poly : PowerSeries A :=
        ∑ i ∈ Finset.range (k + 1), PowerSeries.C (PowerSeries.coeff i f) * PowerSeries.X ^ i
      have hpoly_mem : poly ∈ maximalIdeal (PowerSeries A) ^ (k + 1) := by
        refine Ideal.sum_mem _ fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hci : PowerSeries.coeff i f ∈ maximalIdeal A ^ (k + 1 - i) := hf i hi
        have hC_mem : PowerSeries.C (PowerSeries.coeff i f) ∈
            maximalIdeal (PowerSeries A) ^ (k + 1 - i) := by
          have hle : (maximalIdeal A).map PowerSeries.C ≤ maximalIdeal (PowerSeries A) := by
            rw [Ideal.map_le_iff_le_comap]
            intro a ha
            rw [Ideal.mem_comap, powerSeries_mem_maximalIdeal_iff, PowerSeries.constantCoeff_C]
            exact ha
          have hpow_le : ((maximalIdeal A).map PowerSeries.C) ^ (k + 1 - i) ≤
              maximalIdeal (PowerSeries A) ^ (k + 1 - i) := ideal_pow_mono_left hle _
          rw [← Ideal.map_pow] at hpow_le
          exact hpow_le (Ideal.mem_map_of_mem PowerSeries.C hci)
        have hX_mem : (PowerSeries.X : PowerSeries A) ^ i ∈ maximalIdeal (PowerSeries A) ^ i :=
          Ideal.pow_mem_pow powerSeries_X_mem_maximalIdeal i
        have hmul := Ideal.mul_mem_mul hC_mem hX_mem
        rw [← pow_add, Nat.sub_add_cancel (by omega)] at hmul
        exact hmul
      have hrem_zero : ∀ i < k + 1, PowerSeries.coeff i (f - poly) = 0 := fun i hi => by
        rw [map_sub, map_sum]
        have hsum : ∑ j ∈ Finset.range (k + 1),
            PowerSeries.coeff i (PowerSeries.C (PowerSeries.coeff j f) * PowerSeries.X ^ j) =
            PowerSeries.coeff i f := by
          rw [Finset.sum_eq_single i]
          · rw [PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
          · intro j _ hji
            rw [PowerSeries.coeff_C_mul_X_pow, if_neg (Ne.symm hji)]
          · intro hni
            exact absurd (Finset.mem_range.mpr hi) hni
        rw [hsum, sub_self]
      have hrem_mem : f - poly ∈ maximalIdeal (PowerSeries A) ^ (k + 1) := by
        have hspan := powerSeries_mem_span_X_pow_of_coeff_zero (k + 1) (f - poly) hrem_zero
        have hle : Ideal.span {(PowerSeries.X : PowerSeries A) ^ (k + 1)} ≤
            maximalIdeal (PowerSeries A) ^ (k + 1) := by
          rw [Ideal.span_singleton_le_iff_mem]
          exact Ideal.pow_mem_pow powerSeries_X_mem_maximalIdeal (k + 1)
        exact hle hspan
      have hf_eq : f = poly + (f - poly) := by ring
      rw [hf_eq]
      exact Ideal.add_mem _ hpoly_mem hrem_mem

lemma powerSeries_isAdicComplete_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] :
    IsAdicComplete (maximalIdeal (PowerSeries A)) (PowerSeries A) := by
  refine { haus' := ?_, prec' := ?_ }
  · intro f hf
    ext i
    refine IsHausdorff.haus' (I := maximalIdeal A) (M := A) (PowerSeries.coeff i f) fun r => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have hfi := hf (i + r + 1)
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at hfi
    have hcoeff := (powerSeries_mem_maximalIdeal_pow_iff (i + r + 1) f).mp hfi i (by omega)
    have hle : r ≤ i + r + 1 - i := by omega
    exact Ideal.pow_le_pow_right hle hcoeff
  · intro seq hseq
    have hcauchy_coeff : ∀ (i : ℕ) {a b : ℕ}, a ≤ b →
        PowerSeries.coeff i (seq (a + i + 1)) ≡ PowerSeries.coeff i (seq (b + i + 1))
          [SMOD (maximalIdeal A ^ a • (⊤ : Submodule A A))] := by
      intro i a b hab
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub]
      have h1 := hseq (show a + i + 1 ≤ b + i + 1 by omega)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
      have h2 := (powerSeries_mem_maximalIdeal_pow_iff (a + i + 1) _).mp h1 i (by omega)
      have hle : a ≤ a + i + 1 - i := by omega
      exact Ideal.pow_le_pow_right hle h2
    let limCoeff : ℕ → A := fun i =>
      (IsPrecomplete.prec' (I := maximalIdeal A) (M := A)
        (fun a => PowerSeries.coeff i (seq (a + i + 1))) (hcauchy_coeff i)).choose
    have hlimCoeff : ∀ i a, PowerSeries.coeff i (seq (a + i + 1)) - limCoeff i ∈ maximalIdeal A ^ a := fun i a => by
      have h := (IsPrecomplete.prec' (I := maximalIdeal A) (M := A)
        (fun a => PowerSeries.coeff i (seq (a + i + 1))) (hcauchy_coeff i)).choose_spec a
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
      exact h
    let L : PowerSeries A := PowerSeries.mk limCoeff
    refine ⟨L, fun k => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, powerSeries_mem_maximalIdeal_pow_iff]
    intro i hi
    rw [map_sub]
    have h1 : PowerSeries.coeff i (seq k) - PowerSeries.coeff i (seq (k + i + 1)) ∈ maximalIdeal A ^ (k - i) := by
      rw [← map_sub]
      have hk := hseq (show k ≤ k + i + 1 by omega)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hk
      exact (powerSeries_mem_maximalIdeal_pow_iff k _).mp hk i hi
    have h2 : PowerSeries.coeff i (seq (k + i + 1)) - PowerSeries.coeff i L ∈ maximalIdeal A ^ (k - i) := by
      simp only [L, PowerSeries.coeff_mk]
      exact Ideal.pow_le_pow_right (Nat.sub_le k i) (hlimCoeff i k)
    have hsplit : PowerSeries.coeff i (seq k) - PowerSeries.coeff i L =
        (PowerSeries.coeff i (seq k) - PowerSeries.coeff i (seq (k + i + 1))) +
        (PowerSeries.coeff i (seq (k + i + 1)) - PowerSeries.coeff i L) := by ring
    rw [hsplit]
    exact Ideal.add_mem _ h1 h2

end IteratedPowerSeries

end OMA.H3Proof

namespace CohenNormalization

open IsLocalRing

end CohenNormalization

namespace CohenNormalization

open IsLocalRing

theorem mvPowerSeries_isAdicComplete_maximalIdeal {V : Type*} [CommRing V] [IsLocalRing V]
    [IsAdicComplete (maximalIdeal V) V] (m : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin m) V)) (MvPowerSeries (Fin m) V) := by
  induction m with
  | zero =>
    let e := (MvPowerSeries.isEmptyEquiv (Fin 0) V).toRingEquiv
    apply (IsAdicComplete.congr_ringEquiv (maximalIdeal _) e).mp
    rw [map_ringEquiv_maximalIdeal]
    infer_instance
  | succ m ih =>
    let e := (MvPowerSeries.finSuccEquiv V m).toRingEquiv
    let := ih
    apply (IsAdicComplete.congr_ringEquiv (maximalIdeal _) e).mp
    rw [map_ringEquiv_maximalIdeal]
    exact OMA.H3Proof.powerSeries_isAdicComplete_maximalIdeal

theorem mvPowerSeries_maximalIdeal_eq_span {V : Type*} [CommRing V] [IsLocalRing V]
    (p m : ℕ) (hp : maximalIdeal V = Ideal.span {(p : V)}) :
    maximalIdeal (MvPowerSeries (Fin m) V) =
      Ideal.span {(p : MvPowerSeries (Fin m) V)} ⊔
        Ideal.span (Set.range (MvPowerSeries.X : Fin m → MvPowerSeries (Fin m) V)) := by
  induction m with
  | zero =>
    let e := (MvPowerSeries.isEmptyEquiv (Fin 0) V).toRingEquiv
    rw [← map_ringEquiv_maximalIdeal e.symm, hp, Ideal.map_span, Set.image_singleton]
    simp only [map_natCast, Set.range_eq_empty, Ideal.span_empty, sup_bot_eq]
  | succ m ih =>
    let e := (MvPowerSeries.finSuccEquiv V m).toRingEquiv
    have hmax : maximalIdeal (PowerSeries (MvPowerSeries (Fin m) V)) =
        Ideal.span {PowerSeries.X} ⊔
          (maximalIdeal (MvPowerSeries (Fin m) V)).map PowerSeries.C := by
      have h := PowerSeries.eq_span_insert_X_of_X_mem_of_span_eq
        (R := MvPowerSeries (Fin m) V)
        OMA.H3Proof.powerSeries_X_mem_maximalIdeal
        (S := (maximalIdeal (MvPowerSeries (Fin m) V) : Set _))
        (by rw [Ideal.span_eq, OMA.H3Proof.powerSeries_map_constantCoeff_maximalIdeal])
      rwa [Ideal.span_insert, ← Ideal.map_span, Ideal.span_eq] at h
    have hzero : e.symm PowerSeries.X = MvPowerSeries.X 0 :=
      e.symm_apply_eq.mpr (by simp [e])
    have hsucc (i : Fin m) :
        e.symm (PowerSeries.C (MvPowerSeries.X i)) = MvPowerSeries.X i.succ :=
      e.symm_apply_eq.mpr (by simp [e])
    rw [← map_ringEquiv_maximalIdeal e.symm, hmax, ih]
    simp only [Ideal.map_sup, Ideal.map_span, Set.image_singleton,
      map_natCast, hzero, ← Set.range_comp', hsucc]
    rw [Fin.range_fin_succ (MvPowerSeries.X : Fin (m + 1) → _), Ideal.span_insert]
    simp only [Fin.tail_def, sup_left_comm]

end CohenNormalization

namespace CohenNormalization

/-- Evaluation of multivariate power series at elements of an adically complete local ring's
maximal ideal, with coefficients sent along the given ring homomorphism. -/
theorem exists_seriesMap {V B : Type*} [CommRing V] [CommRing B] [IsLocalRing B]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B] (φ : V →+* B) {m : ℕ}
    (x : Fin m → B) (hx : ∀ i, x i ∈ IsLocalRing.maximalIdeal B) :
    ∃ f : MvPowerSeries (Fin m) V →+* B,
      (∀ a : V, f (MvPowerSeries.C a) = φ a) ∧ ∀ i, f (MvPowerSeries.X i) = x i := by
  let I := IsLocalRing.maximalIdeal B
  let J := MvPolynomial.idealOfVars (Fin m) V
  let e := MvPolynomial.eval₂Hom φ x
  have hJ : J.map e ≤ I := by
    apply Ideal.map_le_iff_le_comap.mpr
    change Ideal.span (Set.range MvPolynomial.X) ≤ I.comap e
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change e (MvPolynomial.X i) ∈ I
    simpa only [e, MvPolynomial.eval₂Hom_X'] using hx i
  have hpow (n : ℕ) : J ^ n ≤ (I ^ n).comap e := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono hJ n
  let q (n : ℕ) : MvPolynomial (Fin m) V ⧸ J ^ n →+* B ⧸ I ^ n :=
    Ideal.quotientMap (I ^ n) e (hpow n)
  let g (n : ℕ) : MvPowerSeries (Fin m) V →+* B ⧸ I ^ n :=
    (q n).comp (MvPowerSeries.truncTotalAlgHom (Fin m) V n).toRingHom
  have hg : ∀ {k n : ℕ} (hle : k ≤ n), (Ideal.Quotient.factorPow I hle).comp (g n) = g k := by
    intro k n hle
    apply RingHom.ext
    intro s
    change Ideal.Quotient.mk (I ^ k) (e (s.truncTotal n)) =
      Ideal.Quotient.mk (I ^ k) (e (s.truncTotal k))
    rw [Ideal.Quotient.eq, ← map_sub]
    exact hpow k (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl s)
  let f := IsAdicComplete.liftRingHom I g hg
  have he : (fun p : MvPolynomial (Fin m) V => f (p : MvPowerSeries (Fin m) V)) = e := by
    apply IsHausdorff.funext' I
    intro n p
    rw [IsAdicComplete.mk_liftRingHom]
    have h := (MvPowerSeries.truncTotalAlgHom (Fin m) V n).commutes p
    have hp : (MvPowerSeries.truncTotalAlgHom (Fin m) V n) (p : MvPowerSeries (Fin m) V) =
        Ideal.Quotient.mk (J ^ n) p := by
      simpa [MvPowerSeries.algebraMap_apply', MvPowerSeries.map_id] using h
    change q n ((MvPowerSeries.truncTotalAlgHom (Fin m) V n) ↑p) = _
    rw [hp]
    rfl
  refine ⟨f, ?_, ?_⟩
  · intro a
    simpa [e] using congrFun he (MvPolynomial.C a)
  · intro i
    simpa [e] using congrFun he (MvPolynomial.X i)

end CohenNormalization

namespace CohenNormalization

open IsLocalRing Submodule
open scoped Pointwise nonZeroDivisors

end CohenNormalization


namespace OMA.P_mo_243113_R3_H4
open IsLocalRing
section Adic
variable {σ : Type} {Λ : Type} [CommRing Λ]

/-- Series whose coefficient of total degree `e` lies in the power `k - e` of `m`. -/
def filt (σ : Type) (m : Ideal Λ) (k : ℕ) : Ideal (MvPowerSeries σ Λ) where
  carrier := {x | ∀ d, MvPowerSeries.coeff d x ∈ m ^ (k - Finsupp.degree d)}
  zero_mem' := by intro d; simp
  add_mem' ha hb d := by rw [map_add]; exact add_mem (ha d) (hb d)
  smul_mem' c x hx d := by
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ ?_
    exact Ideal.pow_le_pow_right (by
      have : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [← this, map_add]; omega) (hx p.2)

lemma mem_filt {m : Ideal Λ} {k : ℕ} {x : MvPowerSeries σ Λ} :
    x ∈ filt σ m k ↔ ∀ d, MvPowerSeries.coeff d x ∈ m ^ (k - Finsupp.degree d) := Iff.rfl

lemma filt_mul {m : Ideal Λ} {j k : ℕ} {a b : MvPowerSeries σ Λ} (ha : a ∈ filt σ m j)
    (hb : b ∈ filt σ m k) : a * b ∈ filt σ m (j + k) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_mul]
  refine Ideal.sum_mem _ fun p hp => ?_
  have hd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h := Ideal.mul_mem_mul (ha p.1) (hb p.2)
  rw [← pow_add] at h
  exact Ideal.pow_le_pow_right (by rw [← hd, map_add]; omega) h

lemma filt_anti {m : Ideal Λ} {j k : ℕ} (h : j ≤ k) : filt σ m k ≤ filt σ m j :=
  fun _ hx d => Ideal.pow_le_pow_right (by omega) (hx d)

lemma pow_le_filt {m : Ideal Λ} {I : Ideal (MvPowerSeries σ Λ)} (hI : I ≤ filt σ m 1) (k : ℕ) :
    I ^ k ≤ filt σ m k := by
  induction k with
  | zero => intro x _ d; simp
  | succ k ih =>
    rw [pow_succ]
    exact Ideal.mul_le.mpr fun a ha b hb => filt_mul (ih ha) (hI hb)

lemma filt_haus {m : Ideal Λ} [IsHausdorff m Λ] {x : MvPowerSeries σ Λ}
    (h : ∀ k, x ∈ filt σ m k) : x = 0 := by
  ext d
  rw [map_zero]
  refine IsHausdorff.haus' (I := m) _ fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  simpa using h (n + Finsupp.degree d) d

lemma filt_sum {m : Ideal Λ} [IsPrecomplete m Λ] (g : ℕ → MvPowerSeries σ Λ)
    (hg : ∀ k, g k ∈ filt σ m k) :
    ∃ s, ∀ k, s - ∑ j ∈ Finset.range k, g j ∈ filt σ m k := by
  have key : ∀ d : σ →₀ ℕ, ∃ L : Λ, ∀ n,
      (∑ j ∈ Finset.range (n + Finsupp.degree d), MvPowerSeries.coeff d (g j)) - L ∈ m ^ n := by
    intro d
    let f : ℕ → Λ := fun n =>
      ∑ j ∈ Finset.range (n + Finsupp.degree d), MvPowerSeries.coeff d (g j)
    have hf : ∀ {a b : ℕ}, a ≤ b → f a ≡ f b [SMOD (m ^ a • ⊤ : Submodule Λ Λ)] := by
      intro a b hab
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        have e : f a - f (b+1) = (f a - f b) - MvPowerSeries.coeff d (g (b + Finsupp.degree d)) := by
          simp only [f]
          rw [show b + 1 + Finsupp.degree d = (b + Finsupp.degree d) + 1 by omega,
            Finset.sum_range_succ]
          ring
        rw [e]
        refine Ideal.sub_mem _ ih (Ideal.pow_le_pow_right ?_ (hg (b + Finsupp.degree d) d))
        omega
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' f hf
    refine ⟨L, fun n => ?_⟩
    have := hL n
    rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
  choose L hL using key
  let s : MvPowerSeries σ Λ := fun d => L d
  have hs : ∀ d, MvPowerSeries.coeff d s = L d := fun d => rfl
  refine ⟨s, fun k d => ?_⟩
  rw [map_sub, map_sum, hs]
  rcases le_total (Finsupp.degree d) k with h | h
  · have := hL d (k - Finsupp.degree d)
    rw [Nat.sub_add_cancel h] at this
    rw [← neg_sub]
    exact neg_mem this
  · rw [Nat.sub_eq_zero_of_le h]; simp

/-- Completeness for a finitely generated ideal from a finer complete filtration. -/
lemma adic_of_filtration {A : Type} [CommRing A] (F : ℕ → Ideal A)
    (hanti : ∀ {j k}, j ≤ k → F k ≤ F j) (haus : ∀ {x}, (∀ k, x ∈ F k) → x = 0)
    (hsum : ∀ g : ℕ → A, (∀ k, g k ∈ F k) →
      ∃ s, ∀ k, s - ∑ j ∈ Finset.range k, g j ∈ F k)
    {I : Ideal A} (hfg : I.FG) (hle : ∀ k, I ^ k ≤ F k) : IsAdicComplete I A := by
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · refine haus fun k => hle k ?_
    have := hx k
    rwa [SModEq.zero, smul_eq_mul, Ideal.mul_top] at this
  · have hf' : ∀ {a b}, a ≤ b → f b - f a ∈ I ^ a := by
      intro a b hab
      have := (hf hab).symm
      rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
    let e : ℕ → A := fun k => f (k+1) - f k
    have he : ∀ k, e k ∈ I ^ k := fun k => hf' (Nat.le_succ k)
    obtain ⟨L', hL'⟩ := hsum e fun k => hle k (he k)
    have tel : ∀ K k, ∑ j ∈ Finset.range k, e (K + j) = f (K + k) - f K := by
      intro K k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; simp only [e]; rw [← add_assoc]; ring
    refine ⟨L' + f 0, fun K => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    obtain ⟨t, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (hfg.pow (n := K))
    have hdec : ∀ j, ∃ c : Fin t → A, (∀ i, c i ∈ I ^ j) ∧
        e (K + j) = ∑ i, c i * b i := by
      intro j
      have h1 : e (K + j) ∈ I ^ j • Submodule.span (A) (Set.range b) := by
        rw [hb, smul_eq_mul, ← pow_add, add_comm j K]; exact he _
      obtain ⟨a, ha, hs⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).mp h1
      refine ⟨a, ha, ?_⟩
      rw [← hs, Finsupp.sum_fintype _ _ (by simp)]
      simp [smul_eq_mul]
    choose c hc hce using hdec
    choose s hs using fun i => hsum (fun j => c j i) fun j => hle j (hc j i)
    have heq : (L' + f 0) - f K - ∑ i, s i * b i = 0 := by
      refine haus fun k => ?_
      have h1 : (L' + f 0) - f (K + k) ∈ F k := by
        have h := hL' (K + k)
        have h2 := tel 0 (K + k)
        simp only [zero_add] at h2
        rw [h2] at h
        refine hanti (Nat.le_add_left k K) ?_
        convert h using 1; ring
      have h2 : f (K + k) - f K = ∑ i, (∑ j ∈ Finset.range k, c j i) * b i := by
        rw [← tel K k, Finset.sum_congr rfl fun j _ => hce j, Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      have h3 : ∑ i, (s i - ∑ j ∈ Finset.range k, c j i) * b i ∈ F k :=
        Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hs i k)
      have h4 : (L' + f 0) - f K - ∑ i, s i * b i = ((L' + f 0) - f (K + k)) -
          ∑ i, (s i - ∑ j ∈ Finset.range k, c j i) * b i := by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← h2]; ring
      rw [h4]; exact Ideal.sub_mem _ h1 h3
    have : f K - (L' + f 0) = - ∑ i, s i * b i := by linear_combination -heq
    rw [this]
    refine neg_mem (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ ?_)
    have : b i ∈ Submodule.span (A) (Set.range b) := Submodule.subset_span ⟨i, rfl⟩
    rwa [hb] at this

/-- Series over a complete ring are complete for each finitely generated ideal
in the first step of the filtration. The number of variables is arbitrary. -/
lemma adic_fg {m : Ideal Λ} [IsAdicComplete m Λ] {I : Ideal (MvPowerSeries σ Λ)} (hfg : I.FG)
    (hI : I ≤ filt σ m 1) : IsAdicComplete I (MvPowerSeries σ Λ) :=
  adic_of_filtration (filt σ m) filt_anti filt_haus filt_sum hfg (pow_le_filt hI)

/-- A finitely generated smaller ideal inherits completeness. -/
lemma adic_mono {A : Type} [CommRing A] {I m : Ideal A} [IsAdicComplete m A] (hfg : I.FG)
    (hI : I ≤ m) : IsAdicComplete I A := by
  refine adic_of_filtration (fun k => m ^ k) (fun h => Ideal.pow_le_pow_right h) (fun {x} h => ?_)
    (fun g hg => ?_) hfg (fun k => Ideal.pow_right_mono hI k)
  · refine IsHausdorff.haus' (I := m) x fun n => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]; exact h n
  · obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := m) (fun n => ∑ j ∈ Finset.range n, g j) (by
      intro a b hab
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [Finset.sum_range_succ, ← sub_sub]
        exact Ideal.sub_mem _ ih (Ideal.pow_le_pow_right hb (hg b)))
    refine ⟨L, fun k => ?_⟩
    have := hL k
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
    rw [← neg_sub]; exact neg_mem this

end Adic

section Prep
open PowerSeries
variable {σ : Type} {Λ : Type} [CommRing Λ] [IsLocalRing Λ]

lemma max_eq_filt : maximalIdeal (MvPowerSeries σ Λ) ≤ filt σ (maximalIdeal Λ) 1 := by
  intro x hx d
  by_cases hd : d = 0
  · subst hd
    simp only [map_zero, Nat.sub_zero, pow_one]
    rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    rwa [MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at hx
  · have : 1 - Finsupp.degree d = 0 := by
      have : Finsupp.degree d ≠ 0 := by simpa [Finsupp.degree_eq_zero_iff] using hd
      omega
    rw [this]; simp

/-- Weierstrass preparation over a series ring with any number of variables. -/
lemma wprep [IsAdicComplete (maximalIdeal Λ) Λ] (g : (MvPowerSeries σ Λ)⟦X⟧) (n : ℕ)
    (hn : IsUnit (coeff n g)) (hlt : ∀ i < n, coeff i g ∈ maximalIdeal (MvPowerSeries σ Λ)) :
    ∃ (f : Polynomial (MvPowerSeries σ Λ)) (q : (MvPowerSeries σ Λ)⟦X⟧), IsUnit q ∧ f.Monic ∧
      (f : (MvPowerSeries σ Λ)⟦X⟧) = g * q ∧
      f.IsDistinguishedAt (maximalIdeal (MvPowerSeries σ Λ)) ∧
      (∀ t : (MvPowerSeries σ Λ)⟦X⟧, ∃ (q : (MvPowerSeries σ Λ)⟦X⟧)
        (r : Polynomial (MvPowerSeries σ Λ)), r.degree < f.degree ∧ t = f * q + r) ∧
      (∀ p : Polynomial (MvPowerSeries σ Λ), (f : (MvPowerSeries σ Λ)⟦X⟧) ∣ p → f ∣ p) := by
  let A := MvPowerSeries σ Λ
  let I : Ideal A := Ideal.span (Set.range fun i : Fin n => coeff i.1 g)
  have hIm : I ≤ maximalIdeal A := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hlt i i.2)
  have hIt : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal A).ne_top (top_unique (h ▸ hIm))
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIt
  have : IsAdicComplete I A := adic_fg (m := maximalIdeal Λ)
    (Submodule.fg_span (Set.finite_range _)) (hIm.trans max_eq_filt)
  have ho : (g.map (Ideal.Quotient.mk I)).order.toNat = n := by
    rw [(PowerSeries.order_eq_nat (n := n)).mpr]
    · rfl
    · refine ⟨?_, fun i hi => ?_⟩
      · rw [coeff_map]; exact (hn.map _).ne_zero
      · rw [coeff_map, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩
  have H : g.IsWeierstrassDivisorAt I := by unfold IsWeierstrassDivisorAt; rwa [ho]
  have hd := H.isWeierstrassDivisionAt_div_mod (X ^ n)
  set q := H.div (X ^ n) with hq
  set r := H.mod (X ^ n) with hr
  have hrdeg : r.degree < n := by simpa [ho] using hd.degree_lt
  have hrI : ∀ i, r.coeff i ∈ I := by
    intro i
    by_cases hi : i < n
    · have := hd.coeff_f_sub_r_mem (i := i) (by rwa [ho])
      rw [map_sub, coeff_X_pow, if_neg hi.ne, zero_sub, Polynomial.coeff_coe] at this
      simpa using neg_mem this
    · rw [Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hrdeg (by exact_mod_cast not_lt.mp hi))]
      exact zero_mem _
  let f : Polynomial A := Polynomial.X ^ n - r
  have hfm : f.Monic := (Polynomial.monic_X_pow n).sub_of_left (by rwa [Polynomial.degree_X_pow])
  have hfd : f.degree = n := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow]
  have hfn : f.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hfd
  have hfg : (f : A⟦X⟧) = g * q := by
    have := hd.eq_mul_add
    simp only [f, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X]
    rw [this]; ring
  have hfI : f.IsDistinguishedAt I := by
    refine ⟨⟨fun {i} hi => ?_⟩, hfm⟩
    rw [hfn] at hi
    simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg hi.ne, zero_sub]
    exact neg_mem (hrI i)
  have hqu : IsUnit q := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h1 : (1 : A) = coeff n (g * q) := by
      rw [← hfg, Polynomial.coeff_coe, ← hfn]; exact hfm.coeff_natDegree.symm
    rw [coeff_mul, ← Finset.add_sum_erase _ _
      (show (n, 0) ∈ Finset.HasAntidiagonal.antidiagonal n by simp)] at h1
    have h2 : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (n, 0), coeff x.1 g * coeff x.2 q ∈
        maximalIdeal A := by
      refine Ideal.sum_mem _ fun x hx => Ideal.mul_mem_right _ _ (hlt _ ?_)
      obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rcases Nat.lt_or_ge x.1 n with h | h
      · exact h
      · exact absurd (Prod.ext (by simp; omega) (by simp; omega)) hne
    have h3 : IsUnit (coeff n g * coeff 0 q) := by
      by_contra hc
      have := Ideal.add_mem _ ((mem_maximalIdeal _).mpr hc) h2
      rw [← h1] at this
      exact (mem_maximalIdeal _).mp this isUnit_one
    simpa using isUnit_of_mul_isUnit_right h3
  have hfm' : f.IsDistinguishedAt (maximalIdeal A) := ⟨⟨fun {i} hi => hIm (hfI.mem hi)⟩, hfm⟩
  refine ⟨f, q, hqu, hfm, hfg, hfm', fun t => ?_, fun p hp => ?_⟩
  · have h := H.isWeierstrassDivisionAt_div_mod t
    obtain ⟨u, hu⟩ := hqu
    refine ⟨(↑u⁻¹ : A⟦X⟧) * H.div t, H.mod t, by rw [hfd]; simpa [ho] using h.degree_lt, ?_⟩
    rw [hfg, ← hu]
    have := h.eq_mul_add
    calc t = _ := this
      _ = _ := by
        have hh : (u : A⟦X⟧) * (↑u⁻¹ : A⟦X⟧) = 1 := u.mul_inv
        linear_combination (- g * H.div t) * hh
  · have hi := hfI.algEquivQuotient.injective
    have h0 : hfI.algEquivQuotient (Ideal.Quotient.mk _ p) = hfI.algEquivQuotient 0 := by
      rw [map_zero, Polynomial.IsDistinguishedAt.algEquivQuotient_apply]
      change Ideal.Quotient.mk _ (Polynomial.coeToPowerSeries.algHom A p) = 0
      have e : Polynomial.coeToPowerSeries.algHom A p = (p : A⟦X⟧) := by
        rw [Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self, PowerSeries.map_id]
        rfl
      rw [e, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact hp
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hi h0))

/-- Uniqueness of the remainder over a Noetherian local ring. -/
lemma wuniq {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] (f : Polynomial B)
    (hf : f.IsDistinguishedAt (maximalIdeal B)) (q : B⟦X⟧) (r : Polynomial B)
    (hr : r.degree < f.degree) (h : (f : B⟦X⟧) * q + r = 0) : r = 0 := by
  have hI : maximalIdeal B ≠ ⊤ := (maximalIdeal.isMaximal B).ne_top
  have H := hf.isWeierstrassDivisorAt hI
  have hn := hf.degree_eq_coe_lift_order_map (f : B⟦X⟧) 1 (by
    rwa [constantCoeff_one, ← Ideal.ne_top_iff_one]) (by simp)
  have e : (f : B⟦X⟧) * (-q) = (r : B⟦X⟧) := by linear_combination -h
  refine (H.eq_zero_of_mul_eq ?_ e).2
  rw [hn, ENat.lift_eq_toNat_of_lt_top] at hr
  exact hr

end Prep
end OMA.P_mo_243113_R3_H4

namespace OMA.P_mo_243113_R3_H4
open IsLocalRing
section Shear
open MvPowerSeries
variable {Λ : Type} [CommRing Λ]

/-- The substitution `X_j ↦ X_j + c * X_0 ^ (e+1)`. -/
noncomputable def shearVar (Λ : Type) [CommRing Λ] (j e : ℕ) (c : Λ) (i : ℕ) : MvPowerSeries ℕ Λ :=
  if i = j then X j + C c * X 0 ^ (e+1) else X i

lemma shear_const (j e : ℕ) (c : Λ) (i : ℕ) : constantCoeff (shearVar Λ j e c i) = 0 := by
  unfold shearVar; split_ifs <;> simp

lemma shear_has (j e : ℕ) (c : Λ) : HasSubst (shearVar Λ j e c) where
  const_coeff i := by rw [shear_const]; exact IsNilpotent.zero
  coeff_zero d := by
    refine ((HasSubst.X (σ := ℕ) (S := Λ)).coeff_zero d |>.union (Set.finite_singleton j)).subset ?_
    intro i hi
    by_cases h : i = j
    · exact Or.inr h
    · left
      simpa [shearVar, h] using hi

lemma shear_comp (j e : ℕ) (hj : j ≠ 0) (c c' : Λ) (h : c + c' = 0) (x : MvPowerSeries ℕ Λ) :
    substAlgHom (R := Λ) (shear_has j e c') (substAlgHom (R := Λ) (shear_has j e c) x) = x := by
  rw [substAlgHom_comp_substAlgHom_apply, substAlgHom_apply]
  have : (fun s => substAlgHom (R := Λ) (shear_has j e c') (shearVar Λ j e c s)) = X := by
    funext s
    by_cases hs : s = j
    · subst hs
      have e1 : shearVar Λ s e c s = X s + C c * X 0 ^ (e+1) := if_pos rfl
      rw [e1]
      have hC : substAlgHom (R := Λ) (shear_has s e c') (C c) = C c :=
        (substAlgHom (R := Λ) (shear_has s e c')).commutes c
      rw [map_add, map_mul, map_pow, substAlgHom_X, substAlgHom_X, hC]
      simp only [shearVar, if_neg (Ne.symm hj)]
      have : (C c + C c' : MvPowerSeries ℕ Λ) = 0 := by rw [← map_add, h, map_zero]
      simp only [if_true]
      linear_combination (X 0 ^ (e+1)) * this
    · rw [show shearVar Λ j e c s = X s from if_neg hs, substAlgHom_X]; simp [shearVar, hs]
  rw [this, subst_self]; rfl

noncomputable def shear (Λ : Type) [CommRing Λ] (j e : ℕ) (hj : j ≠ 0) :
    MvPowerSeries ℕ Λ ≃ₐ[Λ] MvPowerSeries ℕ Λ :=
  AlgEquiv.ofAlgHom (substAlgHom (shear_has j e 1)) (substAlgHom (shear_has j e (-1)))
    (AlgHom.ext fun x => shear_comp j e hj (-1) 1 (by ring) x)
    (AlgHom.ext fun x => shear_comp j e hj 1 (-1) (by ring) x)

lemma shear_apply (j e : ℕ) (hj : j ≠ 0) (x : MvPowerSeries ℕ Λ) :
    shear Λ j e hj x = subst (shearVar Λ j e 1) x := by
  change substAlgHom (R := Λ) (shear_has j e 1) x = _
  rw [substAlgHom_apply]

lemma shear_constantCoeff (j e : ℕ) (hj : j ≠ 0) (x : MvPowerSeries ℕ Λ) :
    constantCoeff (shear Λ j e hj x) = constantCoeff x := by
  have h : constantCoeff (shear Λ j e hj (x - C (constantCoeff x))) = 0 := by
    rw [shear_apply]
    exact constantCoeff_subst_eq_zero (shear_has j e 1) (shear_const j e 1) (by simp)
  have hC : shear Λ j e hj (C (constantCoeff x)) = C (constantCoeff x) :=
    (shear Λ j e hj).commutes _
  rw [map_sub, map_sub, hC] at h
  simpa [sub_eq_zero] using h

lemma shear_map {K : Type} [CommRing K] (φ : Λ →+* K) (j e : ℕ) (hj : j ≠ 0) (x : MvPowerSeries ℕ Λ) :
    map φ (shear Λ j e hj x) = shear K j e hj (map φ x) := by
  rw [shear_apply, shear_apply, map_subst (shear_has j e 1)]
  congr 1
  funext i
  unfold shearVar
  split_ifs <;> simp

/-- The coefficient which survives a shear with a large exponent. -/
lemma shear_coeff {K : Type} [Field K] (j : ℕ) (hj : j ≠ 0) (x : MvPowerSeries ℕ K)
    (h : ∃ d : ℕ →₀ ℕ, (∀ i, j < i → d i = 0) ∧ coeff d x ≠ 0) :
    ∃ e, ∃ d : ℕ →₀ ℕ, (∀ i, j ≤ i → d i = 0) ∧ coeff d (shear K j e hj x) ≠ 0 := by
  classical
  let Q : ℕ → Prop := fun k => ∃ d : ℕ →₀ ℕ, (∀ i, j < i → d i = 0) ∧ d j = k ∧ coeff d x ≠ 0
  have hQ : ∃ k, Q k := by obtain ⟨d, h1, h2⟩ := h; exact ⟨d j, d, h1, rfl, h2⟩
  obtain ⟨c0, hc0, hck, hcx⟩ := Nat.find_spec hQ
  set k0 := Nat.find hQ with hk0
  let e := c0 0
  let d : ℕ →₀ ℕ := c0.erase j + Finsupp.single 0 (k0 * (e+1))
  have hdj : ∀ i, j ≤ i → d i = 0 := by
    intro i hi
    have hi0 : 0 ≠ i := by omega
    simp only [d, Finsupp.add_apply, Finsupp.single_apply, if_neg hi0, add_zero]
    by_cases h : i = j
    · subst h; simp
    · rw [Finsupp.erase_ne h]; exact hc0 i (by omega)
  refine ⟨e, d, hdj, ?_⟩
  have prodEq : ∀ c : ℕ →₀ ℕ, coeff d (c.prod fun s n => shearVar K j e 1 s ^ n) =
      if d = c.erase j + Finsupp.single 0 (c j * (e+1)) then 1 else 0 := by
    intro c
    have h1 : (c.prod fun s n => shearVar K j e 1 s ^ n) =
        (X j + X 0 ^ (e+1)) ^ (c j) * monomial (c.erase j) 1 := by
      rw [← Finsupp.mul_prod_erase' c j _ (by intros; simp)]
      congr 1
      · simp [shearVar]
      · have : ((c.erase j).prod fun s n => shearVar K j e 1 s ^ n) =
            (c.erase j).prod fun s n => (X s : MvPowerSeries ℕ K) ^ n := by
          refine Finsupp.prod_congr fun s hs => ?_
          have : s ≠ j := by rintro rfl; simp at hs
          simp [shearVar, this]
        rw [this]
        have := MvPolynomial.monomial_eq (R := K) (s := c.erase j) (a := 1)
        have h2 := congrArg (MvPolynomial.coeToMvPowerSeries.ringHom (R := K) (σ := ℕ)) this
        simp only [map_mul, Finsupp.prod, map_prod, map_pow] at h2
        simpa [Finsupp.prod] using h2.symm
    obtain ⟨w, hw⟩ : (X j : MvPowerSeries ℕ K) ∣
        (X j + X 0 ^ (e+1)) ^ (c j) - (X 0 ^ (e+1)) ^ (c j) := by
      refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ _)
      simp
    have h3 : (c.prod fun s n => shearVar K j e 1 s ^ n) =
        X j * (w * monomial (c.erase j) 1) + monomial (c.erase j + Finsupp.single 0 (c j * (e+1))) 1 := by
      rw [h1, add_comm (c.erase j), ← one_mul (1 : K), ← monomial_mul_monomial, one_mul,
        ← X_pow_eq, mul_comm (c j), pow_mul]
      linear_combination hw * monomial (c.erase j) 1
    have h4 : coeff d (X j * (w * monomial (c.erase j) (1 : K))) = 0 :=
      X_dvd_iff.mp (Dvd.intro _ rfl) d (hdj j le_rfl)
    rw [h3, map_add, h4, zero_add, coeff_monomial]
  rw [shear_apply, coeff_subst (shear_has j e 1), finsum_eq_single _ c0]
  · rw [prodEq, hck, if_pos rfl]; simpa using hcx
  · intro c hc
    rw [prodEq]
    split_ifs with hd
    · have h0 := DFunLike.congr_fun hd
      have hz : e + k0 * (e+1) = c 0 + c j * (e+1) := by
        have := h0 0
        simpa [d, Finsupp.erase_ne (Ne.symm hj)] using this
      have hle : c j ≤ k0 := by
        by_contra hlt
        have : (k0+1) * (e+1) ≤ c j * (e+1) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      rcases hle.lt_or_eq with hlt | heq
      · have hn := Nat.find_min hQ hlt
        have : coeff c x = 0 := by
          by_contra hne
          refine hn ⟨c, fun i hi => ?_, rfl, hne⟩
          have := h0 i
          rw [hdj i hi.le] at this
          simp only [Finsupp.add_apply, Finsupp.erase_ne (show i ≠ j by omega)] at this
          omega
        simp [this]
      · exfalso; apply hc
        ext i
        by_cases hi : i = j
        · rw [hi, heq, hck]
        · have := h0 i
          simp only [d, heq, Finsupp.add_apply, Finsupp.erase_ne hi] at this
          omega
    · simp

/-- A formal coordinate change makes a chosen series regular in the first variable. -/
lemma straighten [IsLocalRing Λ] (x : MvPowerSeries ℕ Λ) (h : ∃ d, IsUnit (coeff d x)) :
    ∃ s : MvPowerSeries ℕ Λ ≃ₐ[Λ] MvPowerSeries ℕ Λ,
      (∀ y, constantCoeff (s y) = constantCoeff y) ∧
      ∃ n, IsUnit (coeff (Finsupp.single 0 n) (s x)) := by
  have res (a : Λ) : IsUnit a ↔ residue Λ a ≠ 0 := by
    rw [ne_eq, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, not_not]
  have key : ∀ j : ℕ, ∀ x : MvPowerSeries ℕ Λ,
      (∃ d : ℕ →₀ ℕ, (∀ i, j < i → d i = 0) ∧ IsUnit (coeff d x)) →
      ∃ s : MvPowerSeries ℕ Λ ≃ₐ[Λ] MvPowerSeries ℕ Λ,
      (∀ y, constantCoeff (s y) = constantCoeff y) ∧
      ∃ n, IsUnit (coeff (Finsupp.single 0 n) (s x)) := by
    intro j
    induction j with
    | zero =>
      rintro x ⟨d, hd, hu⟩
      refine ⟨AlgEquiv.refl, fun _ => rfl, d 0, ?_⟩
      have : d = Finsupp.single 0 (d 0) := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp
        · rw [hd i (by omega), Finsupp.single_eq_of_ne hi]
      rw [← this]; exact hu
    | succ j ih =>
      rintro x ⟨d, hd, hu⟩
      obtain ⟨e, d', hd', hu'⟩ := shear_coeff (j+1) (Nat.succ_ne_zero j) (map (residue Λ) x)
        ⟨d, hd, by rw [coeff_map]; exact (res _).mp hu⟩
      rw [← shear_map, coeff_map] at hu'
      obtain ⟨s, h1, n, hn⟩ := ih (shear Λ (j+1) e (Nat.succ_ne_zero j) x)
        ⟨d', fun i hi => hd' i hi, (res _).mpr hu'⟩
      exact ⟨(shear Λ (j+1) e (Nat.succ_ne_zero j)).trans s,
        fun y => by rw [AlgEquiv.trans_apply, h1, shear_constantCoeff], n, hn⟩
  obtain ⟨d, hd⟩ := h
  refine key (d.support.sup id) x ⟨d, fun i hi => ?_, hd⟩
  by_contra hne
  exact absurd (Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)) (not_le.mpr hi)

end Shear
end OMA.P_mo_243113_R3_H4

namespace OMA.P_mo_243113_R3_H4
open IsLocalRing OMA.R_mo_243113_R3
section Cuts

lemma noeth_congr {B : Type} [CommRing B] {p q : Ideal B} [p.IsPrime] [q.IsPrime] (h : p = q)
    (hp : IsNoetherianRing (Localization.AtPrime p)) :
    IsNoetherianRing (Localization.AtPrime q) := by
  subst h; exact hp

lemma reg_congr {B : Type} [CommRing B] {p q : Ideal B} [p.IsPrime] [q.IsPrime] (h : p = q)
    (hp : IsRegularLocalRing (Localization.AtPrime p)) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  subst h; exact hp

theorem noeth_loc_finite {B C : Type} [CommRing B] [CommRing C]
    [Algebra B C] [Module.Finite B C] (P : Ideal C) [P.IsPrime]
    (h : IsNoetherianRing (Localization.AtPrime (P.comap (algebraMap B C)))) :
    IsNoetherianRing (Localization.AtPrime P) := by
  let Q := P.comap (algebraMap B C)
  let Bq := Localization.AtPrime Q
  let U := Algebra.algebraMapSubmonoid C Q.primeCompl
  let Cq := Localization U
  let Cp := Localization.AtPrime P
  let : IsNoetherianRing Bq := h
  let : Module.Finite Bq Cq := Module.Finite.of_isLocalization B C Q.primeCompl
  let : IsNoetherianRing Cq := IsNoetherianRing.of_finite Bq Cq
  have hUP : U ≤ P.primeCompl :=
    Submonoid.map_le_of_le_comap _ (fun _ h => h)
  let : Algebra Cq Cp := IsLocalization.localizationAlgebraOfSubmonoidLe Cq Cp U P.primeCompl hUP
  let : IsScalarTower C Cq Cp :=
    IsLocalization.localization_isScalarTower_of_submonoid_le Cq Cp U P.primeCompl hUP
  let : IsLocalization (P.primeCompl.map (algebraMap C Cq)) Cp :=
    IsLocalization.isLocalization_of_submonoid_le Cq Cp U P.primeCompl hUP
  exact IsLocalization.isNoetherianRing (P.primeCompl.map (algebraMap C Cq)) Cp inferInstance

theorem height_down {B C : Type} [CommRing B] [CommRing C]
    [Algebra B C] [Algebra.HasGoingDown B C] (P : Ideal C) [P.IsPrime] :
    (P.comap (algebraMap B C)).height ≤ P.height := by
  let p : PrimeSpectrum C := ⟨P, inferInstance⟩
  let q := PrimeSpectrum.comap (algebraMap B C) p
  change q.asIdeal.height ≤ p.asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight]
  apply Order.height_le_iff'.mpr
  intro l hl
  have : P.LiesOver l.last.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hl⟩
  obtain ⟨L, hL, hlast, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown l P
  exact hL ▸ Order.length_le_height (p := L) (show L.last ≤ p from hlast.le)

theorem height_surj {A C : Type} [CommRing A] [IsDomain A] [CommRing C] (g : A →+* C)
    (hg : Function.Surjective g) (hk : RingHom.ker g ≠ ⊥) (P : Ideal C) [P.IsPrime] :
    P.height + 1 ≤ (P.comap g).height := by
  let p : PrimeSpectrum C := ⟨P, inferInstance⟩
  let f : PrimeSpectrum C → PrimeSpectrum A := PrimeSpectrum.comap g
  have hf : StrictMono f := by
    intro a b hab
    refine lt_of_le_of_ne (Ideal.comap_mono hab.le) fun h => hab.ne ?_
    exact PrimeSpectrum.ext (Ideal.comap_injective_of_surjective g hg
      (congrArg PrimeSpectrum.asIdeal h))
  change (p.asIdeal.height + 1) ≤ (f p).asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight,
    Order.height_eq_iSup_last_eq]
  have : Nonempty {L : LTSeries (PrimeSpectrum C) // L.last = p} :=
    ⟨RelSeries.singleton _ p, rfl⟩
  rw [iSup_subtype', ENat.iSup_add]
  apply iSup_le
  rintro ⟨L, hlast⟩
  let M := L.map f hf
  have hm : (⊥ : PrimeSpectrum A) < M.head := by
    apply bot_lt_iff_ne_bot.mpr
    intro hbot
    have hi : RingHom.ker g ≤ M.head.asIdeal := by
      intro x hx
      change g x ∈ L.head.asIdeal
      rw [(RingHom.mem_ker).mp hx]; exact zero_mem _
    rw [hbot] at hi
    exact hk (le_bot_iff.mp hi)
  have hk : (M.cons ⊥ hm).last ≤ f p := by
    simp [M, hlast]
  simpa [M] using Order.length_le_height (p := M.cons ⊥ hm) hk

/-- Localize a surjection with principal kernel. -/
lemma loc_surj {A C : Type} [CommRing A] [CommRing C] (g : A →+* C)
    (hg : Function.Surjective g) (w : A) (hk : RingHom.ker g = Ideal.span {w})
    (Q : Ideal A) [Q.IsPrime] (P : Ideal C) [P.IsPrime] (h : Q = P.comap g) :
    Function.Surjective (Localization.localRingHom Q P g h) ∧
    RingHom.ker (Localization.localRingHom Q P g h) =
      Ideal.span {algebraMap A (Localization.AtPrime Q) w} := by
  constructor
  · intro y
    obtain ⟨c, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl y
    obtain ⟨a, rfl⟩ := hg c
    obtain ⟨t, ht⟩ := hg s
    have htQ : t ∈ Q.primeCompl := by
      intro hh; rw [h] at hh
      exact s.2 (by rw [← ht]; exact hh)
    refine ⟨IsLocalization.mk' _ a (⟨t, htQ⟩ : Q.primeCompl), ?_⟩
    rw [Localization.localRingHom_mk']
    congr 1
    exact Subtype.ext ht
  · apply le_antisymm
    · intro x hx
      obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl x
      rw [RingHom.mem_ker, Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hx
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hg u
      have hvQ : v ∈ Q.primeCompl := by
        intro hh; rw [h] at hh
        exact u.2 (by rw [← hv]; exact hh)
      have h1 : v * a ∈ RingHom.ker g := by rw [RingHom.mem_ker, map_mul, hv, hu]
      rw [hk, Ideal.mem_span_singleton] at h1
      obtain ⟨c, hc⟩ := h1
      rw [Ideal.mem_span_singleton]
      refine ⟨IsLocalization.mk' _ c ((⟨v, hvQ⟩ : Q.primeCompl) * s), ?_⟩
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq]
      congr 1
      rw [Submonoid.coe_mul]
      linear_combination (s : A) * hc
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, Localization.localRingHom_to_map]
      have : w ∈ RingHom.ker g := by rw [hk]; exact Ideal.mem_span_singleton_self w
      rw [(RingHom.mem_ker).mp this, map_zero]

lemma ringEquiv_of_surj {D E : Type} [CommRing D] [CommRing E] (g : D →+* E)
    (hg : Function.Surjective g) (w : D) (hk : RingHom.ker g = Ideal.span {w}) :
    Nonempty ((D ⧸ Ideal.span {w}) ≃+* E) :=
  ⟨(Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hg)⟩

lemma dim_surj {D E : Type} [CommRing D] [IsDomain D] [IsLocalRing D] [IsNoetherianRing D]
    [CommRing E] (g : D →+* E) (hg : Function.Surjective g) (w : D) (h0 : w ≠ 0)
    (hw : w ∈ maximalIdeal D) (hk : RingHom.ker g = Ideal.span {w}) :
    ringKrullDim E + 1 = ringKrullDim D := by
  obtain ⟨e⟩ := ringEquiv_of_surj g hg w hk
  rw [← ringKrullDim_eq_of_ringEquiv e]
  exact Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero h0) maximalIdeal_height_eq_ringKrullDim hw

/-- If the kernel lies in the square, embedding dimension does not drop. -/
lemma embdim_surj {D E : Type} [CommRing D] [IsLocalRing D] [IsNoetherianRing D]
    [CommRing E] [IsLocalRing E] [IsNoetherianRing E] (g : D →+* E) (hg : Function.Surjective g)
    (hk : RingHom.ker g ≤ maximalIdeal D ^ 2) :
    (maximalIdeal D).spanFinrank ≤ (maximalIdeal E).spanFinrank := by
  classical
  let m := maximalIdeal D
  let n := maximalIdeal E
  have hfg : n.FG := Ideal.fg_of_isNoetherianRing n
  let e := Function.surjInv hg
  have he : Function.RightInverse e g := Function.rightInverse_surjInv hg
  let U := e '' n.generators
  have hU : U.Finite := (Submodule.FG.finite_generators hfg).image e
  have hmap : (Ideal.span U).map g = n := by
    rw [Ideal.map_span, Set.image_image]
    change Ideal.span ((g ∘ e) '' n.generators) = n
    rw [show g ∘ e = id from funext he, Set.image_id]
    exact n.span_generators
  have hmn : m.map g = n := map_maximalIdeal_of_surjective g hg
  have hUm : Ideal.span U ≤ m := by
    rintro x hx
    by_contra hc
    have hu : IsUnit x := by
      by_contra h2; exact hc ((mem_maximalIdeal _).mpr h2)
    have : g x ∈ n := hmap ▸ Ideal.mem_map_of_mem g hx
    exact (mem_maximalIdeal _).mp this (hu.map g)
  have hle : m ≤ Ideal.span U ⊔ m • m := by
    intro x hx
    have h1 : g x ∈ (Ideal.span U).map g := by rw [hmap, ← hmn]; exact Ideal.mem_map_of_mem g hx
    obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective g hg).mp h1
    have h2 : x - y ∈ m • m := by
      rw [smul_eq_mul, ← sq]
      exact hk (by rw [RingHom.mem_ker, map_sub, hxy, sub_self])
    rw [show x = y + (x - y) by ring]
    exact Submodule.add_mem_sup hy h2
  have hs : Ideal.span U = m := le_antisymm hUm
    (Submodule.le_of_le_smul_of_le_jacobson_bot (Ideal.fg_of_isNoetherianRing m)
      (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge hle)
  change m.spanFinrank ≤ n.spanFinrank
  rw [← hs]
  exact (Submodule.spanFinrank_span_le_ncard_of_finite hU).trans
    ((Set.ncard_image_le (Submodule.FG.finite_generators hfg)).trans
      (Submodule.FG.generators_ncard hfg).le)

/-- A regular parameter stays outside the square of each prime containing it. -/
lemma parameter_at_prime {B : Type} [CommRing B] [IsRegularLocalRing B] (w : B)
    (hw : w ∈ maximalIdeal B) (hw2 : w ∉ maximalIdeal B ^ 2) (q : Ideal B) [q.IsPrime]
    (hq : w ∈ q) (s : B) (hs : s ∉ q) : s * w ∉ q ^ 2 := by
  intro hc
  have := AuslanderBuchsbaum.isDomain_of_isRegularLocalRing B
  obtain ⟨_, _⟩ := OMA.P420702.regular_quotient_parameter hw hw2
  let g := Ideal.Quotient.mk (Ideal.span {w})
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective
  have hk : RingHom.ker g = Ideal.span {w} := Ideal.mk_ker
  have hkq : RingHom.ker g ≤ q := by rw [hk]; exact (Ideal.span_singleton_le_iff_mem _).mpr hq
  let P := q.map g
  have : P.IsPrime := Ideal.map_isPrime_of_surjective hg hkq
  have hP : q = P.comap g := by
    rw [Ideal.comap_map_of_surjective' g hg, sup_eq_left.mpr hkq]
  let D := Localization.AtPrime q
  let E := Localization.AtPrime P
  have : IsRegularLocalRing D := AuslanderBuchsbaum.isRegularLocalRing_localization_atPrime q
  have : IsRegularLocalRing E := AuslanderBuchsbaum.isRegularLocalRing_localization_atPrime P
  have : IsDomain D := AuslanderBuchsbaum.isDomain_of_isRegularLocalRing D
  obtain ⟨h1, h2⟩ := loc_surj g hg w hk q P hP
  have h0 : w ≠ 0 := by rintro rfl; exact hw2 (zero_mem _)
  have h0' : algebraMap B D w ≠ 0 := by
    rw [ne_eq, IsLocalization.to_map_eq_zero_iff D q.primeCompl_le_nonZeroDivisors]; exact h0
  have hm : maximalIdeal D = q.map (algebraMap B D) := (Localization.AtPrime.map_eq_maximalIdeal).symm
  have hwD : algebraMap B D w ∈ maximalIdeal D := by rw [hm]; exact Ideal.mem_map_of_mem _ hq
  have hd := dim_surj _ h1 _ h0' hwD h2
  have hsq : algebraMap B D w ∈ maximalIdeal D ^ 2 := by
    have h3 : algebraMap B D (s * w) ∈ maximalIdeal D ^ 2 := by
      rw [hm, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hc
    rw [map_mul] at h3
    exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units D (⟨s, hs⟩ : q.primeCompl))).mp h3
  have hle : (maximalIdeal D).spanFinrank ≤ (maximalIdeal E).spanFinrank :=
    embdim_surj _ h1 (by rw [h2]; exact (Ideal.span_singleton_le_iff_mem _).mpr hsq)
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := D),
    ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := E)] at hd
  have : (maximalIdeal E).spanFinrank + 1 = (maximalIdeal D).spanFinrank := by exact_mod_cast hd
  omega

/-- A monic polynomial whose quotient presents a principal quotient of `T`. -/
structure Cut {A T : Type} [CommRing A] [CommRing T] (i : Polynomial A →+* T) (f : Polynomial A) :
    Prop where
  monic : f.Monic
  surj : ∀ t : T, ∃ (q : T) (r : Polynomial A), t = i f * q + i r
  inj : ∀ p : Polynomial A, i f ∣ i p → f ∣ p

variable {A T : Type} [CommRing A] [CommRing T] {i : Polynomial A →+* T} {f : Polynomial A}

lemma Cut.quot (h : Cut i f) : ∃ b : T →+* AdjoinRoot f, Function.Surjective b ∧
    RingHom.ker b = Ideal.span {i f} ∧ ∀ p, b (i p) = AdjoinRoot.mk f p := by
  let g : AdjoinRoot f →+* T ⧸ Ideal.span {i f} :=
    Ideal.quotientMap _ i (by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]; exact Ideal.mem_span_singleton_self _)
  have hg : ∀ p, g (AdjoinRoot.mk f p) = Ideal.Quotient.mk _ (i p) := fun p => rfl
  have hb : Function.Bijective g := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [hg, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
      exact AdjoinRoot.mk_eq_zero.mpr (h.inj p hx)
    · intro y
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨q, r, rfl⟩ := h.surj t
      refine ⟨AdjoinRoot.mk f r, ?_⟩
      rw [hg, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), zero_add]
  let e := RingEquiv.ofBijective g hb
  refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk _), e.symm.surjective.comp
    Ideal.Quotient.mk_surjective, ?_, fun p => ?_⟩
  · ext x
    rw [RingHom.mem_ker]
    change e.symm (Ideal.Quotient.mk _ x) = 0 ↔ _
    rw [EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  · change e.symm (Ideal.Quotient.mk _ (i p)) = _
    rw [RingEquiv.symm_apply_eq]; rfl

/-- Primes over a cut. -/
lemma Cut.primes (h : Cut i f) (P : Ideal T) [P.IsPrime] (hP : i f ∈ P) :
    ∃ (b : T →+* AdjoinRoot f) (Q : Ideal (AdjoinRoot f)) (_ : Q.IsPrime),
      Function.Surjective b ∧ RingHom.ker b = Ideal.span {i f} ∧
      (∀ p, b (i p) = AdjoinRoot.mk f p) ∧ P = Q.comap b ∧
      P.comap (i.comp Polynomial.C) = Q.comap (algebraMap A (AdjoinRoot f)) ∧
      P.comap i = Q.comap (AdjoinRoot.mk f) := by
  obtain ⟨b, h1, h2, h3⟩ := h.quot
  have hk : RingHom.ker b ≤ P := by rw [h2]; exact (Ideal.span_singleton_le_iff_mem _).mpr hP
  have hQ : P = (P.map b).comap b := by
    rw [Ideal.comap_map_of_surjective' b h1, sup_eq_left.mpr hk]
  have h4 : P.comap i = (P.map b).comap (AdjoinRoot.mk f) := by
    conv_lhs => rw [hQ]
    ext p
    simp only [Ideal.mem_comap, h3]
  refine ⟨b, P.map b, Ideal.map_isPrime_of_surjective h1 hk, h1, h2, h3, hQ, ?_, h4⟩
  rw [← Ideal.comap_comap, h4]; rfl

lemma Cut.height [IsDomain T] (h : Cut i f) (h0 : i f ≠ 0) (P : Ideal T) [P.IsPrime]
    (hP : i f ∈ P) : (P.comap (i.comp Polynomial.C)).height + 1 ≤ P.height := by
  obtain ⟨b, Q, _, h1, h2, h3, h4, h5, h6⟩ := h.primes P hP
  have := h.monic.free_adjoinRoot
  have hk : RingHom.ker b ≠ ⊥ := by rw [h2, ne_eq, Ideal.span_singleton_eq_bot]; exact h0
  have a1 := height_surj b h1 hk Q
  rw [← h4] at a1
  rw [h5]
  exact (add_le_add_left (height_down (B := A) Q) 1).trans a1

/-- Noetherianity passes from the coefficients to the localized cut. -/
lemma Cut.fg (h : Cut i f) (P : Ideal T) [P.IsPrime] (hP : i f ∈ P)
    (hN : IsNoetherianRing (Localization.AtPrime (P.comap (i.comp Polynomial.C))))
    (J : Ideal (Localization.AtPrime P)) (hJ : algebraMap T (Localization.AtPrime P) (i f) ∈ J) :
    J.FG := by
  obtain ⟨b, Q, _, h1, h2, h3, h4, h5, h6⟩ := h.primes P hP
  have := h.monic.finite_adjoinRoot
  have hNQ : IsNoetherianRing (Localization.AtPrime Q) := by
    apply noeth_loc_finite (B := A) Q
    exact noeth_congr h5 hN
  obtain ⟨a1, a2⟩ := loc_surj b h1 _ h2 P Q h4
  apply Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective
    (f := Localization.localRingHom P Q b h4) (Ideal.fg_of_isNoetherianRing _) _ a1
  rw [a2, inf_eq_right.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hJ)]
  exact Submodule.fg_span_singleton _

open Polynomial in
lemma poly_regular {R : Type} [CommRing R] (p : Ideal (Polynomial R)) [p.IsPrime] 
    (hq : IsRegularLocalRing (Localization.AtPrime (p.comap (Polynomial.C : R →+* Polynomial R)))) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  let q := p.comap C
  let S := (Localization.AtPrime q)[X]
  let pc := Submonoid.map Polynomial.C.toMonoidHom q.primeCompl
  let : Algebra R[X] S := algebra R (Localization.AtPrime q)
  have : IsLocalization pc S := Polynomial.isLocalization _ _
  let pS := p.map (algebraMap R[X] S)
  have disj : Disjoint (pc : Set R[X]) (p : Set R[X]) := by
    simpa [pc, q] using! Set.disjoint_image_left.mpr
      (Set.disjoint_compl_left_iff_subset.mpr (fun _ a ↦ a))
  have : pS.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint pc _ _ ‹_› disj
  have : IsLocalization.AtPrime (Localization.AtPrime pS) p := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization pc
      (Localization.AtPrime pS) pS
    exact (IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj).symm
  have : IsRegularLocalRing (Localization.AtPrime q) := hq
  have eq : Ideal.comap C pS = maximalIdeal (Localization.AtPrime q) := by
    rw [← IsLocalization.map_under q.primeCompl _ (Ideal.comap C pS),
      ← IsLocalization.map_under q.primeCompl _ (maximalIdeal (Localization.AtPrime q))]
    simp only [Ideal.comap_comap, S, pS]
    rw [← Polynomial.algebraMap_eq (R := Localization.AtPrime q),
      ← IsScalarTower.algebraMap_eq R (Localization.AtPrime q) (Localization.AtPrime q)[X],
      IsScalarTower.algebraMap_eq R R[X] (Localization.AtPrime q)[X], ← Ideal.comap_comap,
      ← Ideal.under_def R[X], IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj]
    simp [q, IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime q) q]
  have := Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal _ pS eq
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime pS) (IsLocalization.algEquiv p.primeCompl
    (Localization.AtPrime pS) (Localization.AtPrime p)).toRingEquiv

/-- Regularity of the coefficients at the contraction gives regularity of `T`,
once the localization of `T` is known to be Noetherian. -/
lemma Cut.regular [IsDomain A] [IsDomain T] (h : Cut i f) (h0 : i f ≠ 0) (P : Ideal T) [P.IsPrime]
    (hP : i f ∈ P)
    (hR : IsRegularLocalRing (Localization.AtPrime (P.comap (i.comp Polynomial.C))))
    (hN : IsNoetherianRing (Localization.AtPrime P)) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  obtain ⟨b, Q, _, h1, h2, h3, h4, h5, h6⟩ := h.primes P hP
  let P' := P.comap i
  let D := Localization.AtPrime P'
  let L := Localization.AtPrime P
  have hD : IsRegularLocalRing D := by
    apply poly_regular P'
    simp only [P', Ideal.comap_comap]; exact hR
  have : IsDomain D := AuslanderBuchsbaum.isDomain_of_isRegularLocalRing D
  have : IsDomain L := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  obtain ⟨a1, a2⟩ := loc_surj b h1 _ h2 P Q h4
  obtain ⟨c1, c2⟩ := loc_surj (AdjoinRoot.mk f) AdjoinRoot.mk_surjective f (Ideal.mk_ker) P' Q h6
  have hfP : f ∈ P' := hP
  have hf0 : f ≠ 0 := h.monic.ne_zero
  have d1 := dim_surj _ a1 _ (by
      rw [ne_eq, IsLocalization.to_map_eq_zero_iff L P.primeCompl_le_nonZeroDivisors]; exact h0)
    (by rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hP) a2
  have d2 := dim_surj _ c1 _ (by
      rw [ne_eq, IsLocalization.to_map_eq_zero_iff D P'.primeCompl_le_nonZeroDivisors]; exact hf0)
    (by rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hfP) c2
  let l : D →+* L := Localization.localRingHom P' P i rfl
  have hl : (maximalIdeal D).map l = maximalIdeal L := by
    apply le_antisymm
    · exact ((local_hom_TFAE l).out 0 2).mp (Localization.isLocalHom_localRingHom P' P i rfl)
    · rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P), Ideal.map_le_iff_le_comap]
      intro t ht
      obtain ⟨q, r, rfl⟩ := h.surj t
      have hr : i r ∈ P := by
        have := P.sub_mem ht (P.mul_mem_right q hP)
        simpa using this
      have key : ∀ p ∈ P', algebraMap T L (i p) ∈ (maximalIdeal D).map l := by
        intro p hp
        rw [← Localization.localRingHom_to_map P' P i rfl p]
        apply Ideal.mem_map_of_mem
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ hp
      rw [Ideal.mem_comap, map_add, map_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (key f hfP)) (key r hr)
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← d1, d2, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := D), ← hl]
  exact_mod_cast Ideal.spanFinrank_map_le_of_fg l (Ideal.fg_of_isNoetherianRing _)

/-- The quotient by the cut is regular when the cut is a parameter at the prime. -/
lemma Cut.quotient_regular [IsDomain A] (h : Cut i f) (P : Ideal T) [P.IsPrime] (hP : i f ∈ P)
    (hR : IsRegularLocalRing (Localization.AtPrime (P.comap (i.comp Polynomial.C))))
    (hsq : ∀ s ∉ P.comap i, s * f ∉ (P.comap i) ^ 2)
    {C : Type} [CommRing C] (g : T →+* C) (hg : Function.Surjective g)
    (hk : RingHom.ker g = Ideal.span {i f}) (Q : Ideal C) [Q.IsPrime] (hQ : P = Q.comap g) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  let P' := P.comap i
  let D := Localization.AtPrime P'
  have hD : IsRegularLocalRing D := by
    apply poly_regular P'
    simp only [P', Ideal.comap_comap]; exact hR
  have hfP : f ∈ P' := hP
  have hc : Function.Surjective (g.comp i) := by
    intro y
    obtain ⟨t, rfl⟩ := hg y
    obtain ⟨q, r, rfl⟩ := h.surj t
    refine ⟨r, ?_⟩
    have : g (i f) = 0 := by
      rw [← RingHom.mem_ker, hk]; exact Ideal.mem_span_singleton_self _
    simp [this]
  have hck : RingHom.ker (g.comp i) = Ideal.span {f} := by
    ext p
    rw [Ideal.mem_span_singleton, RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, hk,
      Ideal.mem_span_singleton]
    exact ⟨h.inj p, fun hh => map_dvd i hh⟩
  obtain ⟨c1, c2⟩ := loc_surj (g.comp i) hc f hck P' Q (by
    rw [← Ideal.comap_comap, ← hQ])
  have hm : maximalIdeal D = P'.map (algebraMap _ D) := (Localization.AtPrime.map_eq_maximalIdeal).symm
  have hf1 : algebraMap _ D f ∈ maximalIdeal D := by rw [hm]; exact Ideal.mem_map_of_mem _ hfP
  have hf2 : algebraMap _ D f ∉ maximalIdeal D ^ 2 := by
    rw [hm, ← Ideal.map_pow]
    intro hh
    obtain ⟨⟨x, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff P'.primeCompl D).mp hh
    rw [← map_mul] at hs
    have := IsLocalization.injective D P'.primeCompl_le_nonZeroDivisors hs
    refine hsq s s.2 ?_
    rw [mul_comm, this]; exact x.2
  obtain ⟨_, _⟩ := OMA.P420702.regular_quotient_parameter hf1 hf2
  obtain ⟨e⟩ := ringEquiv_of_surj _ c1 _ c2
  exact IsRegularLocalRing.of_ringEquiv e

end Cuts
end OMA.P_mo_243113_R3_H4

namespace OMA.P_mo_243113_R3_H4
open IsLocalRing OMA.R_mo_243113_R3
section Series
variable {Λ : Type} [CommRing Λ]

instance seriesDomain {σ : Type} [IsDomain Λ] : IsDomain (MvPowerSeries σ Λ) :=
  NoZeroDivisors.to_isDomain _

def natOpt : ℕ ≃ Option ℕ where
  toFun n := Nat.casesOn n none some
  invFun o := o.elim 0 Nat.succ
  left_inv := by rintro (_ | n) <;> rfl
  right_inv := by rintro (_ | n) <;> rfl

/-- Separate the first variable from countably many variables. -/
noncomputable def sep (Λ : Type) [CommRing Λ] :
    MvPowerSeries ℕ Λ ≃ₐ[Λ] PowerSeries (MvPowerSeries ℕ Λ) :=
  (MvPowerSeries.renameEquiv Λ natOpt).trans (MvPowerSeries.optionEquivLeft ℕ Λ)

lemma sep_coeff (n : ℕ) (t : MvPowerSeries ℕ Λ) :
    MvPowerSeries.constantCoeff (PowerSeries.coeff n (sep Λ t)) =
      MvPowerSeries.coeff (Finsupp.single 0 n) t := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change MvPowerSeries.coeff 0 (PowerSeries.coeff n (MvPowerSeries.optionEquivLeft ℕ Λ
    (MvPowerSeries.rename natOpt t))) = _
  rw [MvPowerSeries.coeff_coeff_optionEquivLeft]
  have h : (Finsupp.optionElim n (0 : ℕ →₀ ℕ)) =
      Finsupp.embDomain natOpt.toEmbedding (Finsupp.single 0 n) := by
    rw [Finsupp.embDomain_single]
    ext o
    cases o with
    | none => simp [natOpt]
    | some k => simp [natOpt]
  rw [h]
  exact MvPowerSeries.coeff_embDomain_rename natOpt.toEmbedding t _

lemma unit_iff_const [IsLocalRing Λ] {σ : Type} (x : MvPowerSeries σ Λ) :
    x ∈ maximalIdeal (MvPowerSeries σ Λ) ↔ MvPowerSeries.constantCoeff x ∈ maximalIdeal Λ := by
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    MvPowerSeries.isUnit_iff_constantCoeff]

/-- A coordinate system in which `t` is distinguished. -/
structure Coord (t : MvPowerSeries ℕ Λ) (G : MvPowerSeries ℕ Λ ≃+* PowerSeries (MvPowerSeries ℕ Λ))
    (f : Polynomial (MvPowerSeries ℕ Λ)) : Prop where
  cut : Cut (G.symm.toRingHom.comp Polynomial.coeToPowerSeries.ringHom) f
  assoc : ∃ u, IsUnit u ∧ G.symm (f : PowerSeries (MvPowerSeries ℕ Λ)) = t * u
  scal : ∀ a, G (MvPowerSeries.C a) = PowerSeries.C (MvPowerSeries.C a)
  const : ∀ x, MvPowerSeries.constantCoeff (PowerSeries.constantCoeff (G x)) =
    MvPowerSeries.constantCoeff x
  low : ∀ i < f.natDegree, MvPowerSeries.constantCoeff (f.coeff i) ∈ nonunits Λ
  div : ∀ y : PowerSeries (MvPowerSeries ℕ Λ), ∃ (q : PowerSeries (MvPowerSeries ℕ Λ))
    (r : Polynomial (MvPowerSeries ℕ Λ)), r.degree < f.degree ∧ y = f * q + r

lemma exists_coord [IsLocalRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] (t : MvPowerSeries ℕ Λ)
    (h : ∃ d, IsUnit (MvPowerSeries.coeff d t)) : ∃ G f, Coord t G f := by
  classical
  obtain ⟨s, hs, n, hn⟩ := straighten t h
  obtain ⟨G, hG⟩ : ∃ G : MvPowerSeries ℕ Λ ≃+* PowerSeries (MvPowerSeries ℕ Λ),
      ∀ x, G x = sep Λ (s x) := ⟨(s.trans (sep Λ)).toRingEquiv, fun _ => rfl⟩
  have hex : ∃ n, IsUnit (PowerSeries.coeff n (G t)) :=
    ⟨n, by rw [hG, MvPowerSeries.isUnit_iff_constantCoeff, sep_coeff]; exact hn⟩
  obtain ⟨f, q, hq, hm, hfq, hfd, hdiv, hinj⟩ := wprep (G t) (Nat.find hex) (Nat.find_spec hex)
    (fun i hi => (mem_maximalIdeal _).mpr (Nat.find_min hex hi))
  refine ⟨G, f, ⟨hm, fun x => ?_, fun p hp => ?_⟩, ⟨G.symm q, hq.map G.symm, ?_⟩, fun a => ?_,
    fun x => ?_, fun i hi => ?_, hdiv⟩
  · obtain ⟨q', r, _, he⟩ := hdiv (G x)
    refine ⟨G.symm q', r, ?_⟩
    change x = G.symm (f : PowerSeries _) * G.symm q' + G.symm (r : PowerSeries _)
    rw [← map_mul, ← map_add, ← he, RingEquiv.symm_apply_apply]
  · apply hinj
    have := map_dvd G hp
    change G (G.symm (f : PowerSeries _)) ∣ G (G.symm (p : PowerSeries _)) at this
    simpa using this
  · rw [hfq, map_mul, RingEquiv.symm_apply_apply]
  · rw [hG, show s (MvPowerSeries.C a) = MvPowerSeries.C a from s.commutes a]
    simp [sep]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hG, sep_coeff]
    simp [hs]
  · exact (mem_maximalIdeal _).mp ((unit_iff_const _).mp (hfd.mem hi))

/-- A regular quotient ring at which a prime can be tested. -/
def Stage (w : Λ) (P : Ideal (MvPowerSeries ℕ Λ)) (a : MvPowerSeries ℕ Λ) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : IsRegularLocalRing B) (π : MvPowerSeries ℕ Λ →+* B)
    (q : Ideal B), q.IsPrime ∧ Function.Surjective π ∧
    (∀ g, MvPowerSeries.constantCoeff g = 0 → π (MvPowerSeries.C w - g) ∈ maximalIdeal B ∧
      π (MvPowerSeries.C w - g) ∉ maximalIdeal B ^ 2) ∧ P ≤ q.comap π ∧ a ∉ q.comap π

lemma stage_base [IsDomain Λ] [IsLocalRing Λ] [IsPrincipalIdealRing Λ] (w : Λ)
    (hw : maximalIdeal Λ = Ideal.span {w}) (h0 : w ≠ 0) (N : Ideal Λ) [N.IsPrime]
    (P : Ideal (MvPowerSeries ℕ Λ)) (hP : ∀ t ∈ P, ∀ d, MvPowerSeries.coeff d t ∈ N)
    (a : MvPowerSeries ℕ Λ) (d : ℕ →₀ ℕ) (ha : MvPowerSeries.coeff d a ∉ N) : Stage w P a := by
  classical
  let n := d.support.sup id + 1
  let e : Fin n ↪ ℕ := Fin.valEmbedding
  let π : MvPowerSeries ℕ Λ →+* MvPowerSeries (Fin n) Λ := (MvPowerSeries.killCompl (R := Λ) e).toRingHom
  have hπ : ∀ x d', MvPowerSeries.coeff d' (π x) = MvPowerSeries.coeff (Finsupp.embDomain e d') x :=
    fun x d' => MvPowerSeries.coeff_killCompl x d'
  let c : MvPowerSeries (Fin n) Λ →+* MvPowerSeries (Fin n) (Λ ⧸ N) :=
    MvPowerSeries.map (Ideal.Quotient.mk N)
  have hwm : w ∈ maximalIdeal Λ := hw ▸ Ideal.mem_span_singleton_self w
  have hconst : ∀ g, MvPowerSeries.constantCoeff g = 0 →
      MvPowerSeries.constantCoeff (π (MvPowerSeries.C w - g)) = w := by
    intro g hg
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hπ, Finsupp.embDomain_zero,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [hg]
  refine ⟨_, _, OMA.P420702.mvPowerSeries_regular n, π, RingHom.ker c, RingHom.ker_isPrime c,
    fun y => ⟨MvPowerSeries.rename e y, MvPowerSeries.killCompl_rename_app y⟩, fun g hg => ⟨?_, ?_⟩,
    fun t ht => ?_, fun hh => ?_⟩
  · rw [unit_iff_const, hconst g hg]; exact hwm
  · intro hh
    have h1 : MvPowerSeries.constantCoeff (π (MvPowerSeries.C w - g)) ∈ maximalIdeal Λ ^ 2 := by
      have h2 := Ideal.mem_map_of_mem (MvPowerSeries.constantCoeff (σ := Fin n) (R := Λ)) hh
      rw [Ideal.map_pow] at h2
      have h3 : (maximalIdeal (MvPowerSeries (Fin n) Λ)).map
          (MvPowerSeries.constantCoeff (σ := Fin n) (R := Λ)) ≤ maximalIdeal Λ :=
        Ideal.map_le_iff_le_comap.mpr fun x hx => Ideal.mem_comap.mpr ((unit_iff_const x).mp hx)
      exact Ideal.pow_right_mono h3 2 h2
    rw [hconst g hg, hw, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
    obtain ⟨z, hz⟩ := h1
    have : w * z = 1 := mul_left_cancel₀ h0 (by linear_combination -hz)
    exact (mem_maximalIdeal _).mp hwm (IsUnit.of_mul_eq_one z this)
  · change c (π t) = 0
    ext d'
    rw [MvPowerSeries.coeff_map, hπ, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact hP t ht _
  · obtain ⟨d', hd'⟩ : ∃ d', Finsupp.embDomain e d' = d := by
      refine ⟨d.comapDomain e e.injective.injOn, ?_⟩
      apply Finsupp.embDomain_comapDomain
      intro i hi
      have : i ≤ d.support.sup id := Finset.le_sup (f := id) hi
      exact ⟨⟨i, Nat.lt_succ_of_le this⟩, rfl⟩
    have h1 : MvPowerSeries.coeff d' (c (π a)) = 0 := by
      rw [show c (π a) = 0 from hh, map_zero]
    rw [MvPowerSeries.coeff_map, hπ, hd', Ideal.Quotient.eq_zero_iff_mem] at h1
    exact ha h1

/-- Lift a stage through a cut. -/
lemma stage_step [IsLocalRing Λ] (w : Λ) (t : MvPowerSeries ℕ Λ) {G f} (h : Coord t G f)
    (P : Ideal (MvPowerSeries ℕ Λ)) [P.IsPrime] (ht : t ∈ P)
    (hS : ∀ a ∉ P.comap ((G.symm.toRingHom.comp Polynomial.coeToPowerSeries.ringHom).comp
      Polynomial.C), Stage w (P.comap ((G.symm.toRingHom.comp
        Polynomial.coeToPowerSeries.ringHom).comp Polynomial.C)) a)
    (a : MvPowerSeries ℕ Λ) (ha : a ∉ P) : Stage w P a := by
  classical
  let A := MvPowerSeries ℕ Λ
  let i := G.symm.toRingHom.comp (Polynomial.coeToPowerSeries.ringHom (R := A))
  have hi : ∀ p : Polynomial A, i p = G.symm (p : PowerSeries A) := fun _ => rfl
  obtain ⟨u, hu, hfu⟩ := h.assoc
  have hfP : i f ∈ P := by rw [hi, hfu]; exact P.mul_mem_right _ ht
  obtain ⟨b, Q, _, h1, h2, h3, h4, h5, h6⟩ := h.cut.primes P hfP
  have := h.cut.monic.finite_adjoinRoot
  have hint : Algebra.IsIntegral A (AdjoinRoot f) := inferInstance
  have hbQ : b a ∉ Q := fun hh => ha (by rw [h4]; exact hh)
  obtain ⟨-, a', ha1, ha2⟩ := SetLike.lt_iff_le_and_exists.mp
    (Ideal.comap_lt_comap_of_integral_mem_sdiff (R := A) (I := Q) (J := Q ⊔ Ideal.span {b a})
      le_sup_left ⟨Ideal.mem_sup_right (Ideal.mem_span_singleton_self _), hbQ⟩
      (hint.isIntegral (b a)))
  rw [← h5] at ha2
  obtain ⟨B, _, _, π, q, hq, hπ, hpar, hle, ha'⟩ := hS a' ha2
  obtain ⟨Q', hQQ, _, hQ'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
    (q.comap π) Q (h5 ▸ hle)
  have hbQ' : b a ∉ Q' := by
    intro hh
    apply ha'
    rw [← hQ']
    exact (sup_le hQQ ((Ideal.span_singleton_le_iff_mem _).mpr hh)) ha1
  let P2 := Q'.comap b
  have hPP : P ≤ P2 := by rw [h4]; exact Ideal.comap_mono hQQ
  let π' : A →+* PowerSeries B := (PowerSeries.map π).comp G.toRingHom
  have hπ' : ∀ x, π' x = PowerSeries.map π (G x) := fun _ => rfl
  have hsurj : Function.Surjective π' := by
    intro y
    let z : PowerSeries A := PowerSeries.mk fun n => (hπ (PowerSeries.coeff n y)).choose
    refine ⟨G.symm z, ?_⟩
    rw [hπ', RingEquiv.apply_symm_apply]
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact (hπ (PowerSeries.coeff n y)).choose_spec
  have hloc : IsLocalHom π := IsLocalHom.of_surjective π hπ
  have hmon : (f.map π).Monic := h.cut.monic.map π
  have hdist : (f.map π).IsDistinguishedAt (maximalIdeal B) := by
    refine ⟨⟨fun {j} hj => ?_⟩, hmon⟩
    rw [h.cut.monic.natDegree_map] at hj
    rw [Polynomial.coeff_map]
    have h7 : f.coeff j ∈ maximalIdeal A := (unit_iff_const _).mpr ((mem_maximalIdeal _).mpr (h.low j hj))
    rw [mem_maximalIdeal, mem_nonunits_iff] at h7 ⊢
    exact fun hh => h7 (isUnit_of_map_unit π _ hh)
  have hker : RingHom.ker π' ≤ P2 := by
    intro x hx
    obtain ⟨q', r, hr, he⟩ := h.div (G x)
    have h7 : ((f.map π : Polynomial B) : PowerSeries B) * PowerSeries.map π q' +
        ((r.map π : Polynomial B) : PowerSeries B) = 0 := by
      have : PowerSeries.map π (G x) = 0 := hx
      rw [he, map_add, map_mul] at this
      simpa [Polynomial.polynomial_map_coe] using this
    have h8 := wuniq _ hdist _ _ (by
      rw [Polynomial.degree_map_eq_of_leadingCoeff_ne_zero (f := π) (p := f)
        (by rw [h.cut.monic.leadingCoeff, map_one]; exact one_ne_zero)]
      exact (Polynomial.degree_map_le).trans_lt hr) h7
    have h9 : x = i f * G.symm q' + i r := by
      rw [hi, hi, ← map_mul, ← map_add, ← he, RingEquiv.symm_apply_apply]
    change b x ∈ Q'
    have hbf : b (i f) = 0 := by
      rw [← RingHom.mem_ker, h2]; exact Ideal.mem_span_singleton_self _
    rw [h9, map_add, map_mul, hbf, zero_mul, zero_add, h3, r.as_sum_range_C_mul_X_pow, map_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [map_mul]
    refine Ideal.mul_mem_right _ _ ?_
    change algebraMap A (AdjoinRoot f) (r.coeff j) ∈ Q'
    rw [← Ideal.mem_comap, hQ', Ideal.mem_comap]
    have : (r.map π).coeff j = 0 := by rw [h8, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map] at this
    rw [this]; exact zero_mem _
  have hcomap : (P2.map π').comap π' = P2 := by
    rw [Ideal.comap_map_of_surjective' π' hsurj, sup_eq_left.mpr hker]
  have hBm : ∀ y ∈ maximalIdeal (PowerSeries B), PowerSeries.constantCoeff y ∈ maximalIdeal B := by
    intro y hy
    rw [mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
    rwa [PowerSeries.isUnit_iff_constantCoeff] at hy
  have hcc : ∀ x, PowerSeries.constantCoeff (π' x) = π (PowerSeries.constantCoeff (G x)) := by
    intro x
    rw [hπ', ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hcg : ∀ g : A, PowerSeries.constantCoeff (G (MvPowerSeries.C w - g)) =
      MvPowerSeries.C w - PowerSeries.constantCoeff (G g) := by
    intro g; rw [map_sub, h.scal, map_sub, PowerSeries.constantCoeff_C]
  refine ⟨PowerSeries B, _, OMA.P420702.powerSeries_regular, π', P2.map π',
    Ideal.map_isPrime_of_surjective hsurj hker, hsurj, fun g hg => ?_, by rw [hcomap]; exact hPP,
    by rw [hcomap]; exact hbQ'⟩
  obtain ⟨k1, k2⟩ := hpar (PowerSeries.constantCoeff (G g)) (by rw [h.const, hg])
  constructor
  · rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff, hcc, hcg]
    exact (mem_maximalIdeal _).mp k1
  · intro hh
    apply k2
    have h7 := Ideal.mem_map_of_mem (PowerSeries.constantCoeff (R := B)) hh
    rw [Ideal.map_pow, hcc, hcg] at h7
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hBm) 2 h7

lemma primitive_part [IsLocalRing Λ] [IsHausdorff (maximalIdeal Λ) Λ] (w : Λ)
    (hw : maximalIdeal Λ = Ideal.span {w}) (x : MvPowerSeries ℕ Λ) (hx : x ≠ 0) :
    ∃ (k : ℕ) (t : MvPowerSeries ℕ Λ), x = MvPowerSeries.C w ^ k * t ∧
      ∃ d, IsUnit (MvPowerSeries.coeff d t) := by
  classical
  have hex : ∃ k, ∃ d, ¬ w ^ k ∣ MvPowerSeries.coeff d x := by
    by_contra! hc
    apply hx
    ext d
    rw [map_zero]
    refine IsHausdorff.haus' (I := maximalIdeal Λ) _ fun k => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, hw, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact hc k d
  obtain ⟨d, hd⟩ := Nat.find_spec hex
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero (by
    intro h0; rw [h0] at hd; exact hd (by simp))
  rw [hk] at hd
  have hdiv : ∀ d, w ^ k ∣ MvPowerSeries.coeff d x := by
    have := Nat.find_min hex (show k < Nat.find hex by omega)
    push Not at this; exact this
  choose c hc using hdiv
  let t : MvPowerSeries ℕ Λ := c
  have ht : ∀ d, MvPowerSeries.coeff d t = c d := fun _ => rfl
  refine ⟨k, t, ?_, d, ?_⟩
  · ext d'
    rw [← map_pow, MvPowerSeries.coeff_C_mul, ht]; exact hc d'
  · by_contra hu
    have : c d ∈ maximalIdeal Λ := (mem_maximalIdeal _).mpr hu
    rw [hw, Ideal.mem_span_singleton] at this
    apply hd
    rw [hc d, pow_succ]
    exact mul_dvd_mul_left _ this

lemma regular_bot {A : Type} [CommRing A] (P : Ideal A) [P.IsPrime] (h : P = ⊥) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  let : Field (Localization.AtPrime P) := IsField.toField <| by
    simp [isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal, h]
  infer_instance

/-- The induction on height for series in countably many variables. -/
theorem series_core [IsDomain Λ] [IsLocalRing Λ] [IsPrincipalIdealRing Λ]
    [IsAdicComplete (maximalIdeal Λ) Λ] (w : Λ) (hw : maximalIdeal Λ = Ideal.span {w})
    (hres : w ≠ 0 → ∀ (P : Ideal (MvPowerSeries ℕ Λ)) [P.IsPrime], P.height < ⊤ →
      MvPowerSeries.C w ∈ P → ∀ J : Ideal (Localization.AtPrime P),
        algebraMap (MvPowerSeries ℕ Λ) (Localization.AtPrime P) (MvPowerSeries.C w) ∈ J → J.FG) (n : ℕ) :
    ∀ (P : Ideal (MvPowerSeries ℕ Λ)) [P.IsPrime], P.height ≤ n →
      IsRegularLocalRing (Localization.AtPrime P) ∧ (w ≠ 0 → ∀ a ∉ P, Stage w P a) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P _ hPn
  have hfin : P.height < ⊤ := lt_of_le_of_lt hPn (WithTop.coe_lt_top n)
  let L := Localization.AtPrime P
  have : IsDomain L := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  by_cases hbot : P = ⊥
  · refine ⟨regular_bot P hbot, fun h0 a ha => ?_⟩
    have ha0 : a ≠ 0 := by rintro rfl; exact ha (zero_mem _)
    obtain ⟨d, hd⟩ : ∃ d, MvPowerSeries.coeff d a ≠ 0 := by
      by_contra! hc; exact ha0 (MvPowerSeries.ext fun d => by rw [hc d, map_zero])
    refine stage_base w hw h0 ⊥ P (fun t ht d => ?_) a d (by simpa using hd)
    rw [hbot] at ht; simp [(Ideal.mem_bot).mp ht]
  -- information at one cut
  have cutInfo : ∀ t ∈ P, (∃ d, IsUnit (MvPowerSeries.coeff d t)) → ∃ G f, Coord t G f ∧
      G.symm.toRingHom.comp Polynomial.coeToPowerSeries.ringHom f ∈ P ∧
      G.symm.toRingHom.comp Polynomial.coeToPowerSeries.ringHom f ≠ 0 ∧
      (∃ u, IsUnit u ∧ G.symm.toRingHom.comp Polynomial.coeToPowerSeries.ringHom f = t * u) ∧
      IsRegularLocalRing (Localization.AtPrime (P.comap ((G.symm.toRingHom.comp
        Polynomial.coeToPowerSeries.ringHom).comp Polynomial.C))) ∧
      (w ≠ 0 → ∀ a ∉ P.comap ((G.symm.toRingHom.comp
        Polynomial.coeToPowerSeries.ringHom).comp Polynomial.C), Stage w (P.comap ((G.symm.toRingHom.comp
        Polynomial.coeToPowerSeries.ringHom).comp Polynomial.C)) a) := by
    intro t ht hu
    obtain ⟨G, f, h⟩ := exists_coord t hu
    obtain ⟨u, hu1, hu2⟩ := h.assoc
    have ht0 : t ≠ 0 := by
      rintro rfl
      obtain ⟨d, hd⟩ := hu
      rw [map_zero] at hd; exact not_isUnit_zero hd
    have hfP : G.symm.toRingHom.comp Polynomial.coeToPowerSeries.ringHom f ∈ P := by
      change G.symm (f : PowerSeries _) ∈ P
      rw [hu2]; exact P.mul_mem_right _ ht
    have hf0 : G.symm.toRingHom.comp Polynomial.coeToPowerSeries.ringHom f ≠ 0 := by
      change G.symm (f : PowerSeries _) ≠ 0
      rw [hu2]; exact mul_ne_zero ht0 hu1.ne_zero
    have hh := (h.cut.height hf0 P hfP).trans hPn
    have hn : n ≠ 0 := by
      rintro rfl
      have : (1 : ℕ∞) ≤ 0 := le_trans (by simp) hh
      simp at this
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hm : (P.comap ((G.symm.toRingHom.comp
        Polynomial.coeToPowerSeries.ringHom).comp Polynomial.C)).height ≤ m := by
      rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] at hh
      exact (ENat.add_le_add_iff_right (by simp)).mp hh
    obtain ⟨r1, r2⟩ := ih m (Nat.lt_succ_self m) _ hm
    exact ⟨G, f, h, hfP, hf0, ⟨u, hu1, hu2⟩, r1, r2⟩
  have hN : IsNoetherianRing L := by
    apply IsNoetherianRing.of_prime_ne_bot
    intro J hJ hJ0
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl y
    have hxJ : algebraMap (MvPowerSeries ℕ Λ) L x ∈ J := by
      have := J.mul_mem_right (algebraMap (MvPowerSeries ℕ Λ) L (s : MvPowerSeries ℕ Λ)) hy
      rwa [IsLocalization.mk'_spec] at this
    have hx0 : x ≠ 0 := by
      rintro rfl; exact hy0 (IsLocalization.mk'_zero s)
    have hle : J.comap (algebraMap _ L) ≤ P := by
      intro z hz
      by_contra hc
      exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem _ hz
        (IsLocalization.map_units L (⟨z, hc⟩ : P.primeCompl)))
    obtain ⟨k, t, hk, hu⟩ := primitive_part w hw x hx0
    rw [hk, map_mul, map_pow] at hxJ
    rcases hJ.mem_or_mem hxJ with h1 | h1
    · have h2 := hJ.mem_of_pow_mem _ h1
      have hw0 : w ≠ 0 := by
        rintro rfl
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · rw [pow_zero] at h1
          exact hJ.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
        · rw [map_zero, zero_pow hk0.ne', zero_mul] at hk; exact hx0 hk
      exact hres hw0 P hfin (hle h2) J h2
    · obtain ⟨G, f, h, a1, a2, ⟨u, hu1, hu2⟩, a3, a4⟩ := cutInfo t (hle h1) hu
      refine h.cut.fg P a1 (by have := a3; infer_instance) J ?_
      rw [hu2, map_mul]; exact J.mul_mem_right _ h1
  by_cases hreg : ∃ t ∈ P, ∃ d, IsUnit (MvPowerSeries.coeff d t)
  · obtain ⟨t, ht, hu⟩ := hreg
    obtain ⟨G, f, h, a1, a2, _, a3, a4⟩ := cutInfo t ht hu
    exact ⟨h.cut.regular a2 P a1 a3 hN, fun h0 a ha => stage_step w t h P ht (a4 h0) a ha⟩
  · push Not at hreg
    have hsub : ∀ t ∈ P, ∀ d, MvPowerSeries.coeff d t ∈ maximalIdeal Λ :=
      fun t ht d => (mem_maximalIdeal _).mpr (hreg t ht d)
    have hdvd : ∀ t : MvPowerSeries ℕ Λ, (∀ d, MvPowerSeries.coeff d t ∈ maximalIdeal Λ) →
        MvPowerSeries.C w ∣ t := by
      intro t ht
      have : ∀ d, ∃ c, MvPowerSeries.coeff d t = w * c := fun d => by
        have := ht d; rwa [hw, Ideal.mem_span_singleton] at this
      choose c hc using this
      let c' : MvPowerSeries ℕ Λ := c
      refine ⟨c', MvPowerSeries.ext fun d => ?_⟩
      rw [MvPowerSeries.coeff_C_mul]; exact hc d
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨k, t, hk, d, hu⟩ := primitive_part w hw x hx0
    have hwP : MvPowerSeries.C w ∈ P := by
      rw [hk] at hx
      rcases ‹P.IsPrime›.mem_or_mem hx with h1 | h1
      · exact ‹P.IsPrime›.mem_of_pow_mem _ h1
      · exact absurd hu (hreg t h1 d)
    have hPw : P = Ideal.span {MvPowerSeries.C w} := le_antisymm
      (fun t ht => Ideal.mem_span_singleton.mpr (hdvd t (hsub t ht)))
      ((Ideal.span_singleton_le_iff_mem _).mpr hwP)
    constructor
    · have hp : (maximalIdeal L).IsPrincipal := by
        have h := congrArg (Ideal.map (algebraMap (MvPowerSeries ℕ Λ) L)) hPw
        rw [Ideal.map_span, Set.image_singleton] at h
        exact ⟨⟨algebraMap (MvPowerSeries ℕ Λ) L (MvPowerSeries.C w),
          (Localization.AtPrime.map_eq_maximalIdeal (I := P)).symm.trans h⟩⟩
      have : IsPrincipalIdealRing L :=
        ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain L).out 0 4).mpr hp
      infer_instance
    · intro h0 a ha
      obtain ⟨d, hd⟩ : ∃ d, MvPowerSeries.coeff d a ∉ maximalIdeal Λ := by
        by_contra! hc
        exact ha (by rw [hPw]; exact Ideal.mem_span_singleton.mpr (hdvd a hc))
      exact stage_base w hw h0 (maximalIdeal Λ) P hsub a d hd

theorem series_field (K : Type) [Field K] (P : Ideal (MvPowerSeries ℕ K)) [P.IsPrime]
    (hP : P.height < ⊤) : IsRegularLocalRing (Localization.AtPrime P) := by
  have hm : maximalIdeal K = ⊥ := maximalIdeal_eq_bot
  have : IsAdicComplete (maximalIdeal K) K := by rw [hm]; infer_instance
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hP.ne
  exact (series_core (0 : K) (by rw [hm]; simp) (fun h => absurd rfl h) n P hn.symm.le).1

lemma residue_ker [IsLocalRing Λ] (w : Λ) (hw : maximalIdeal Λ = Ideal.span {w}) :
    Function.Surjective (MvPowerSeries.map (σ := ℕ) (residue Λ)) ∧
    RingHom.ker (MvPowerSeries.map (σ := ℕ) (residue Λ)) = Ideal.span {MvPowerSeries.C w} := by
  constructor
  · intro y
    choose c hc using fun d => residue_surjective (R := Λ) (MvPowerSeries.coeff d y)
    let c' : MvPowerSeries ℕ Λ := c
    refine ⟨c', MvPowerSeries.ext fun d => ?_⟩
    rw [MvPowerSeries.coeff_map]; exact hc d
  · ext t
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro h
      have : ∀ d, ∃ c, MvPowerSeries.coeff d t = w * c := fun d => by
        have h1 := congrArg (MvPowerSeries.coeff d) h
        rw [MvPowerSeries.coeff_map, map_zero, residue_eq_zero_iff, hw, Ideal.mem_span_singleton] at h1
        exact h1
      choose c hc using this
      let c' : MvPowerSeries ℕ Λ := c
      refine ⟨c', MvPowerSeries.ext fun d => ?_⟩
      rw [MvPowerSeries.coeff_C_mul]; exact hc d
    · rintro ⟨c, rfl⟩
      rw [map_mul, MvPowerSeries.map_C, (residue_eq_zero_iff w).mpr
        (hw ▸ Ideal.mem_span_singleton_self w), map_zero, zero_mul]

theorem series_dvr [IsDomain Λ] [IsLocalRing Λ] [IsPrincipalIdealRing Λ]
    [IsAdicComplete (maximalIdeal Λ) Λ] (w : Λ) (hw : maximalIdeal Λ = Ideal.span {w})
    (P : Ideal (MvPowerSeries ℕ Λ)) [P.IsPrime] (hP : P.height < ⊤) :
    IsRegularLocalRing (Localization.AtPrime P) ∧ (w ≠ 0 → ∀ a ∉ P, Stage w P a) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hP.ne
  refine series_core w hw ?_ n P hn.symm.le
  intro h0 P _ hP hwP J hJ
  obtain ⟨h1, h2⟩ := residue_ker w hw
  set g := MvPowerSeries.map (σ := ℕ) (residue Λ)
  have hk : RingHom.ker g ≤ P := by rw [h2]; exact (Ideal.span_singleton_le_iff_mem _).mpr hwP
  have : (P.map g).IsPrime := Ideal.map_isPrime_of_surjective h1 hk
  have hPQ : P = (P.map g).comap g := by
    rw [Ideal.comap_map_of_surjective' g h1, sup_eq_left.mpr hk]
  have hne : RingHom.ker g ≠ ⊥ := by
    rw [h2, ne_eq, Ideal.span_singleton_eq_bot]
    intro h; apply h0
    simpa using congrArg MvPowerSeries.constantCoeff h
  have hh := height_surj g h1 hne (P.map g)
  rw [← hPQ] at hh
  have := series_field _ (P.map g) (lt_of_le_of_lt (le_self_add.trans hh) hP)
  obtain ⟨a1, a2⟩ := loc_surj g h1 _ h2 P (P.map g) hPQ
  apply Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective
    (f := Localization.localRingHom P (P.map g) g hPQ) (Ideal.fg_of_isNoetherianRing _) _ a1
  rw [a2, inf_eq_right.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hJ)]
  exact Submodule.fg_span_singleton _

/-- Regularity at every prime of finite height. -/
def FinReg (R : Type) [CommRing R] : Prop :=
  ∀ (P : Ideal R) [P.IsPrime], P.height < ⊤ → IsRegularLocalRing (Localization.AtPrime P)

lemma FinReg.equiv {R R' : Type} [CommRing R] [CommRing R'] (e : R ≃+* R') (h : FinReg R) :
    FinReg R' := by
  intro P _ hP
  have hh : (P.comap e).height < ⊤ := by
    let : Algebra R R' := e.toRingHom.toAlgebra
    have : Module.Flat R R' := Module.Flat.of_linearEquiv
      (LinearEquiv.ofBijective (Algebra.linearMap R R') e.bijective).symm
    exact lt_of_le_of_lt (height_down (B := R) P) hP
  have := h (P.comap e) hh
  exact IsRegularLocalRing.of_ringEquiv <| IsLocalization.ringEquivOfRingEquiv
    (Localization.AtPrime (P.comap e)) (Localization.AtPrime P) e (e.map_primeCompl_comap_eq P)

/-- The complete hypersurface in countably many variables. -/
theorem hypersurface_finReg [IsDomain Λ] [IsLocalRing Λ] [IsPrincipalIdealRing Λ]
    [IsAdicComplete (maximalIdeal Λ) Λ] (w : Λ) (hw : maximalIdeal Λ = Ideal.span {w}) (h0 : w ≠ 0)
    (g : MvPowerSeries ℕ Λ) (hg : MvPowerSeries.constantCoeff g = 0) :
    FinReg (MvPowerSeries ℕ Λ ⧸ Ideal.span {MvPowerSeries.C w - g}) := by
  set F := MvPowerSeries.C w - g with hF
  by_cases hu : ∃ d, IsUnit (MvPowerSeries.coeff d F)
  · obtain ⟨G, f, h⟩ := exists_coord F hu
    obtain ⟨u, hu1, hu2⟩ := h.assoc
    let i := G.symm.toRingHom.comp (Polynomial.coeToPowerSeries.ringHom (R := MvPowerSeries ℕ Λ))
    have hif : i f = F * u := hu2
    obtain ⟨b, h1, h2, h3⟩ := h.cut.quot
    have h2' : RingHom.ker b = Ideal.span {F} := by
      rw [h2]; change Ideal.span {i f} = _
      rw [hif, Ideal.span_singleton_mul_right_unit hu1]
    obtain ⟨e⟩ := ringEquiv_of_surj b h1 F h2'
    refine FinReg.equiv e.symm ?_
    intro Q _ hQ
    let P := Q.comap b
    have hfP : i f ∈ P := by
      change b (i f) ∈ Q
      rw [h3, AdjoinRoot.mk_self]; exact zero_mem _
    have hFP : F ∈ P := by
      obtain ⟨v, rfl⟩ := hu1
      have := P.mul_mem_right (↑v⁻¹ : MvPowerSeries ℕ Λ) hfP
      rwa [hif, mul_assoc, Units.mul_inv, mul_one] at this
    have h5 : P.comap (i.comp Polynomial.C) = Q.comap (algebraMap _ (AdjoinRoot f)) := by
      ext a
      change b (i (Polynomial.C a)) ∈ Q ↔ _
      rw [h3]; rfl
    have hfree := h.cut.monic.free_adjoinRoot
    have hht : (P.comap (i.comp Polynomial.C)).height < ⊤ := by
      rw [h5]; exact lt_of_le_of_lt (height_down (B := MvPowerSeries ℕ Λ) Q) hQ
    obtain ⟨r1, r2⟩ := series_dvr w hw _ hht
    refine h.cut.quotient_regular P hfP r1 ?_ b h1 h2 Q rfl
    intro s hs hsf
    have hs' : i s * u ∉ P := by
      intro hh
      apply hs
      obtain ⟨v, rfl⟩ := hu1
      have := P.mul_mem_right (↑v⁻¹ : MvPowerSeries ℕ Λ) hh
      rwa [mul_assoc, Units.mul_inv, mul_one] at this
    obtain ⟨B, _, _, π, q, hq, hπ, hpar, hle, ha⟩ := stage_step w F h P hFP (r2 h0) _ hs'
    obtain ⟨k1, k2⟩ := hpar g hg
    refine parameter_at_prime (π F) k1 k2 q (hle hFP) (π (i s * u)) ha ?_
    have hm : i (s * f) ∈ P ^ 2 := by
      have := Ideal.mem_map_of_mem i hsf
      rw [Ideal.map_pow] at this
      exact Ideal.pow_right_mono Ideal.map_comap_le 2 this
    have hm2 : π (i (s * f)) ∈ q ^ 2 := by
      have := Ideal.mem_map_of_mem π hm
      rw [Ideal.map_pow] at this
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hle) 2 this
    rw [map_mul i, hif] at hm2
    rw [← map_mul]
    convert hm2 using 2; ring
  · push Not at hu
    have hdiv : ∀ d, ∃ c, MvPowerSeries.coeff d F = w * c := fun d => by
      have := (mem_maximalIdeal _).mpr (hu d)
      rwa [hw, Ideal.mem_span_singleton] at this
    choose c hc using hdiv
    let c' : MvPowerSeries ℕ Λ := c
    have hFc : F = MvPowerSeries.C w * c' := MvPowerSeries.ext fun d => by
      rw [MvPowerSeries.coeff_C_mul]; exact hc d
    have hc1 : MvPowerSeries.constantCoeff c' = 1 := by
      have h1 := congrArg MvPowerSeries.constantCoeff hFc
      rw [hF, map_sub, hg, sub_zero, map_mul, MvPowerSeries.constantCoeff_C] at h1
      exact mul_left_cancel₀ h0 (by rw [mul_one]; exact h1.symm)
    have hcu : IsUnit c' := by rw [MvPowerSeries.isUnit_iff_constantCoeff, hc1]; exact isUnit_one
    obtain ⟨h1, h2⟩ := residue_ker w hw
    have h2' : RingHom.ker (MvPowerSeries.map (σ := ℕ) (residue Λ)) = Ideal.span {F} := by
      rw [h2, hFc, Ideal.span_singleton_mul_right_unit hcu]
    obtain ⟨e⟩ := ringEquiv_of_surj _ h1 F h2'
    exact FinReg.equiv e.symm fun P _ hP => series_field _ P hP

end Series
end OMA.P_mo_243113_R3_H4

namespace OMA.P_mo_243113_R3_H4
open IsLocalRing OMA.R_mo_243113_R3
section Levels

/-- Parameters lift along a surjection of regular local rings and extend by
elements of the kernel. The index bound is the embedding dimension. -/
lemma extend_parameters (N : ℕ) : ∀ (S' S : Type) [CommRing S'] [CommRing S] [IsRegularLocalRing S']
    [IsRegularLocalRing S] (u : S' →+* S), Function.Surjective u →
    (maximalIdeal S').spanFinrank = N → ∀ X : ℕ → S,
    (∀ i, (maximalIdeal S).spanFinrank ≤ i → X i = 0) →
    Ideal.span (Set.range X) = maximalIdeal S →
    ∃ X' : ℕ → S', (∀ i, u (X' i) = X i) ∧ (∀ i, N ≤ i → X' i = 0) ∧
      Ideal.span (Set.range X') = maximalIdeal S' := by
  classical
  induction N with
  | zero =>
    intro S' S _ _ _ _ u hu hN X hX hs
    have hle : (maximalIdeal S).spanFinrank ≤ 0 := by
      rw [← hN, ← map_maximalIdeal_of_surjective u hu]
      exact Ideal.spanFinrank_map_le_of_fg u (Ideal.fg_of_isNoetherianRing _)
    refine ⟨fun _ => 0, fun i => by rw [map_zero, hX i (by omega)], fun _ _ => rfl, ?_⟩
    have : maximalIdeal S' = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (Ideal.fg_of_isNoetherianRing _)).mp hN
    rw [this]; simp
  | succ N ih =>
    intro S' S _ _ _ _ u hu hN X hX hs
    have hum : (maximalIdeal S').map u = maximalIdeal S := map_maximalIdeal_of_surjective u hu
    have hlt : ∀ x, u x ∈ maximalIdeal S → x ∈ maximalIdeal S' := by
      intro x hx
      rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
      exact fun h => hx (h.map u)
    have hSS : (maximalIdeal S).spanFinrank ≤ N + 1 := by
      rw [← hN, ← hum]
      exact Ideal.spanFinrank_map_le_of_fg u (Ideal.fg_of_isNoetherianRing _)
    by_cases hk : RingHom.ker u ≤ maximalIdeal S' ^ 2
    · have h1 := embdim_surj u hu hk
      choose l hl using hu
      let X' : ℕ → S' := fun i => if i < N+1 then l (X i) else 0
      have hX' : ∀ i, u (X' i) = X i := by
        intro i
        by_cases hi : i < N+1
        · dsimp only [X']; rw [if_pos hi, hl]
        · dsimp only [X']; rw [if_neg hi, map_zero, hX i (by omega)]
      refine ⟨X', hX', fun i hi => if_neg (not_lt.mpr hi), ?_⟩
      have hle : Ideal.span (Set.range X') ≤ maximalIdeal S' := by
        refine Ideal.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact hlt _ (by rw [hX', ← hs]; exact Ideal.subset_span ⟨i, rfl⟩)
      refine le_antisymm hle (Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal S')
        (Ideal.fg_of_isNoetherianRing _) (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_)
      intro x hx
      have h2 : u x ∈ (Ideal.span (Set.range X')).map u := by
        rw [Ideal.map_span, ← Set.range_comp, show (u ∘ X') = X from funext hX', hs, ← hum]
        exact Ideal.mem_map_of_mem u hx
      obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective u (fun y => ⟨l y, hl y⟩)).mp h2
      rw [show x = y + (x - y) by ring]
      refine Submodule.add_mem_sup hy ?_
      rw [smul_eq_mul, ← sq]
      exact hk (by rw [RingHom.mem_ker, map_sub, hxy, sub_self])
    · obtain ⟨z, hz, hz2⟩ := SetLike.not_le_iff_exists.mp hk
      have hzm : z ∈ maximalIdeal S' := hlt z (by
        rw [(RingHom.mem_ker).mp hz]; exact zero_mem _)
      obtain ⟨_, _⟩ := OMA.P420702.regular_quotient_parameter hzm hz2
      have hrank := AuslanderBuchsbaum.spanFinrank_maximalIdeal_quotient_span_singleton hzm hz2
      let g := Ideal.Quotient.mk (Ideal.span {z})
      have hg : Function.Surjective g := Ideal.Quotient.mk_surjective
      let v : S' ⧸ Ideal.span {z} →+* S := Ideal.Quotient.lift _ u (by
        intro a ha
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
        rw [map_mul, (RingHom.mem_ker).mp hz, zero_mul])
      have hv : ∀ x, v (g x) = u x := fun x => Ideal.Quotient.lift_mk _ _ _
      have hvs : Function.Surjective v := fun y => by
        obtain ⟨x, hx⟩ := hu y; exact ⟨g x, by rw [hv, hx]⟩
      obtain ⟨Y, hY1, hY2, hY3⟩ := ih (S' ⧸ Ideal.span {z}) S v hvs (by
        have h3 : (maximalIdeal (S' ⧸ Ideal.span {z})).spanFinrank + 1 =
          (maximalIdeal S').spanFinrank := hrank
        omega) X hX hs
      choose l hl using hg
      let X' : ℕ → S' := fun i => if i < N then l (Y i) else if i = N then z else 0
      have hgX : ∀ i, g (X' i) = Y i := by
        intro i
        by_cases hi : i < N
        · simp [X', hi, hl]
        · rw [hY2 i (by omega)]
          by_cases hi' : i = N
          · simp only [X', hi, hi', if_true, lt_irrefl, if_false]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self z)
          · simp [X', hi, hi']
      refine ⟨X', fun i => by rw [← hv, hgX, hY1], fun i hi => ?_, le_antisymm ?_ ?_⟩
      · simp [X', show ¬ i < N by omega, show i ≠ N by omega]
      · refine Ideal.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact hlt _ (by rw [← hv, hgX, hY1, ← hs]; exact Ideal.subset_span ⟨i, rfl⟩)
      · intro x hx
        have hgs : Function.Surjective g := fun y => ⟨l y, hl y⟩
        have h2 : g x ∈ (Ideal.span (Set.range X')).map g := by
          rw [Ideal.map_span, ← Set.range_comp, show (g ∘ X') = Y from funext hgX, hY3,
            ← map_maximalIdeal_of_surjective g hgs]
          exact Ideal.mem_map_of_mem g hx
        obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective g hgs).mp h2
        have h3 : x - y ∈ Ideal.span {z} := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          change g (x - y) = 0
          rw [map_sub, hxy, sub_self]
        rw [show x = y + (x - y) by ring]
        refine Ideal.add_mem _ hy ((Ideal.span_singleton_le_iff_mem _).mpr ?_ h3)
        exact Ideal.subset_span ⟨N, by simp [X']⟩

/-- If the embedding dimension does not grow, the transition is injective. -/
lemma transition_injective {S' S : Type} [CommRing S'] [CommRing S] [IsRegularLocalRing S']
    [IsRegularLocalRing S] (u : S' →+* S) (hu : Function.Surjective u)
    (h : (maximalIdeal S').spanFinrank ≤ (maximalIdeal S).spanFinrank) : Function.Injective u := by
  have := AuslanderBuchsbaum.isDomain_of_isRegularLocalRing S'
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra h0
  have h1 : ringKrullDim S ≤ ringKrullDim (S' ⧸ Ideal.span {x}) := by
    refine ringKrullDim_le_of_surjective (Ideal.Quotient.lift _ u (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul, hx, zero_mul])) (Ideal.Quotient.lift_surjective_of_surjective _ _ hu)
  have h2 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero h0)
  have h3 : ringKrullDim S + 1 ≤ ringKrullDim S' := (add_le_add_left h1 1).trans h2
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S),
    ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S')] at h3
  have : (maximalIdeal S).spanFinrank + 1 ≤ (maximalIdeal S').spanFinrank := by exact_mod_cast h3
  omega

variable {Λ : Type} [CommRing Λ]

noncomputable def cutVars (Λ : Type) [CommRing Λ] (N : ℕ) :
    MvPowerSeries ℕ Λ →+* MvPowerSeries (Fin N) Λ :=
  (MvPowerSeries.killCompl (R := Λ) (Fin.valEmbedding : Fin N ↪ ℕ)).toRingHom

lemma cutVars_coeff (N : ℕ) (x : MvPowerSeries ℕ Λ) (d : Fin N →₀ ℕ) :
    MvPowerSeries.coeff d (cutVars Λ N x) =
      MvPowerSeries.coeff (Finsupp.embDomain Fin.valEmbedding d) x :=
  MvPowerSeries.coeff_killCompl x d

lemma cutVars_surj (N : ℕ) : Function.Surjective (cutVars Λ N) :=
  fun y => ⟨MvPowerSeries.rename Fin.valEmbedding y, MvPowerSeries.killCompl_rename_app y⟩

lemma cutVars_const (N : ℕ) (x : MvPowerSeries ℕ Λ) :
    MvPowerSeries.constantCoeff (cutVars Λ N x) = MvPowerSeries.constantCoeff x := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, cutVars_coeff, Finsupp.embDomain_zero,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Series all of whose monomials involve a variable of index at least `N`. -/
noncomputable def tail (Λ : Type) [CommRing Λ] (N : ℕ) : Ideal (MvPowerSeries ℕ Λ) := RingHom.ker (cutVars Λ N)

lemma mem_tail {N : ℕ} {x : MvPowerSeries ℕ Λ} :
    x ∈ tail Λ N ↔ ∀ d : ℕ →₀ ℕ, (∀ i, N ≤ i → d i = 0) → MvPowerSeries.coeff d x = 0 := by
  classical
  constructor
  · intro h d hd
    obtain ⟨d', hd'⟩ : ∃ d' : Fin N →₀ ℕ, Finsupp.embDomain Fin.valEmbedding d' = d := by
      refine ⟨d.comapDomain Fin.valEmbedding Fin.valEmbedding.injective.injOn, ?_⟩
      apply Finsupp.embDomain_comapDomain
      intro i hi
      have : i < N := by
        by_contra hc; exact (Finsupp.mem_support_iff.mp hi) (hd i (not_lt.mp hc))
      exact ⟨⟨i, this⟩, rfl⟩
    rw [← hd', ← cutVars_coeff, show cutVars Λ N x = 0 from h, map_zero]
  · intro h
    change cutVars Λ N x = 0
    ext d
    rw [cutVars_coeff, map_zero]
    apply h
    intro i hi
    apply Finsupp.embDomain_notin_range
    rintro ⟨j, rfl⟩
    exact absurd j.2 (not_lt.mpr hi)

lemma tail_anti {M N : ℕ} (h : M ≤ N) : tail Λ N ≤ tail Λ M := fun _ hx =>
  mem_tail.mpr fun d hd => mem_tail.mp hx d fun i hi => hd i (h.trans hi)

lemma tail_prime [IsDomain Λ] (N : ℕ) : (tail Λ N).IsPrime := by
  have : IsDomain (MvPowerSeries (Fin N) Λ) := NoZeroDivisors.to_isDomain _
  exact RingHom.ker_isPrime _

/-- Limits along the tail filtration. -/
lemma tail_limit (D : ℕ → ℕ) (hD : ∀ N, ∃ n, N ≤ D n) (hm : Monotone D)
    (t : ℕ → MvPowerSeries ℕ Λ) (ht : ∀ n, t (n+1) - t n ∈ tail Λ (D n)) :
    ∃ s, ∀ n, s - t n ∈ tail Λ (D n) := by
  classical
  have h1 : ∀ m n, n ≤ m → t m - t n ∈ tail Λ (D n) := by
    intro m n h
    induction m, h using Nat.le_induction with
    | base => simp
    | succ m hm' ih =>
      rw [show t (m+1) - t n = (t (m+1) - t m) + (t m - t n) by ring]
      exact Ideal.add_mem _ (tail_anti (hm hm') (ht m)) ih
  choose k hk using hD
  let b : (ℕ →₀ ℕ) → ℕ := fun d => k (d.support.sup id + 1)
  have hb : ∀ d i, D (b d) ≤ i → d i = 0 := by
    intro d i hi
    by_contra hne
    have h2 : i ≤ d.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
    have := hk (d.support.sup id + 1)
    simp only [b] at hi; omega
  let s : MvPowerSeries ℕ Λ := fun d => MvPowerSeries.coeff d (t (b d))
  have hs : ∀ d, MvPowerSeries.coeff d s = MvPowerSeries.coeff d (t (b d)) := fun _ => rfl
  refine ⟨s, fun n => mem_tail.mpr fun d hd => ?_⟩
  rw [map_sub, hs, ← map_sub]
  rcases le_total n (b d) with h | h
  · exact mem_tail.mp (h1 _ _ h) d hd
  · rw [← neg_sub, map_neg, mem_tail.mp (h1 _ _ h) d (hb d), neg_zero]

lemma tail_haus (D : ℕ → ℕ) (hD : ∀ N, ∃ n, N ≤ D n) (x : MvPowerSeries ℕ Λ)
    (h : ∀ n, x ∈ tail Λ (D n)) : x = 0 := by
  classical
  ext d
  rw [map_zero]
  obtain ⟨n, hn⟩ := hD (d.support.sup id + 1)
  refine mem_tail.mp (h n) d fun i hi => ?_
  by_contra hne
  have h2 : i ≤ d.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
  omega

/-- The presentation of one stage by a truncated series ring. -/
lemma level [IsDomain Λ] [IsDiscreteValuationRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] (w : Λ)
    (hw : maximalIdeal Λ = Ideal.span {w}) (h0 : w ≠ 0) {S : Type} [CommRing S] [IsRegularLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] (c : Λ →+* S) (hc : IsLocalHom c)
    (hres : ∀ y : S, ∃ a, y - c a ∈ maximalIdeal S) (X : ℕ → S)
    (hX : ∀ i, (maximalIdeal S).spanFinrank ≤ i → X i = 0)
    (hs : Ideal.span (Set.range X) = maximalIdeal S) :
    ∃ p : MvPowerSeries (Fin (maximalIdeal S).spanFinrank) Λ →+* S,
      (∀ a, p (MvPowerSeries.C a) = c a) ∧ (∀ i, p (MvPowerSeries.X i) = X i) ∧
      Function.Surjective p ∧
      ∀ g, MvPowerSeries.constantCoeff g = 0 → p g = c w →
        ∀ t, p t = 0 → (MvPowerSeries.C w - g) ∣ t := by
  classical
  set N := (maximalIdeal S).spanFinrank with hN
  let A := MvPowerSeries (Fin N) Λ
  have hXm : ∀ i, X i ∈ maximalIdeal S := fun i => hs ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨p, hp1, hp2⟩ := CohenNormalization.exists_seriesMap c (fun i : Fin N => X i)
    (fun i => hXm i)
  have : IsRegularLocalRing A := OMA.P420702.mvPowerSeries_regular N
  have hAc : IsAdicComplete (maximalIdeal A) A :=
    adic_fg (m := maximalIdeal Λ) (Ideal.fg_of_isNoetherianRing _) max_eq_filt
  have hwm : w ∈ maximalIdeal Λ := hw ▸ Ideal.mem_span_singleton_self w
  have hXA : ∀ i, (MvPowerSeries.X i : A) ∈ maximalIdeal A := fun i => by
    rw [unit_iff_const, MvPowerSeries.constantCoeff_X]; exact zero_mem _
  have hle : maximalIdeal S ≤ (maximalIdeal A).map p := by
    rw [← hs]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : i < N
    · have := Ideal.mem_map_of_mem p (hXA ⟨i, hi⟩)
      rwa [hp2] at this
    · rw [hX i (not_lt.mp hi)]; exact zero_mem _
  have hcm : ∀ a ∈ maximalIdeal Λ, c a ∈ maximalIdeal S := fun a ha => by
    rw [mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
    exact fun hh => ha (isUnit_of_map_unit c a hh)
  have hmap : (maximalIdeal A).map p = maximalIdeal S := by
    refine le_antisymm (le_maximalIdeal fun htop => ?_) hle
    -- a proper ideal: the preimage of the maximal ideal is the maximal ideal
    have hpl : ∀ x ∈ maximalIdeal A, p x ∈ maximalIdeal S := by
      have hprime : ((maximalIdeal S).comap p).IsPrime := Ideal.comap_isPrime _ _
      intro x hx
      by_contra hcon
      have hu : IsUnit (p x) := by
        by_contra h2; exact hcon ((mem_maximalIdeal _).mpr h2)
      obtain ⟨a, ha⟩ := hres (↑hu.unit⁻¹ : S)
      have hq : (1 : A) - x * MvPowerSeries.C a ∉ maximalIdeal A := by
        intro hh
        have := Ideal.add_mem _ hh (Ideal.mul_mem_right (MvPowerSeries.C a) _ hx)
        rw [sub_add_cancel] at this
        exact (mem_maximalIdeal _).mp this isUnit_one
      have hq2 : IsUnit ((1 : A) - x * MvPowerSeries.C a) := by
        by_contra h2; exact hq ((mem_maximalIdeal _).mpr h2)
      have h3 := hq2.map p
      rw [map_sub, map_one, map_mul, hp1] at h3
      have h4 : 1 - p x * c a = p x * (↑hu.unit⁻¹ - c a) := by
        rw [mul_sub, IsUnit.mul_val_inv]
      rw [h4] at h3
      exact (mem_maximalIdeal _).mp (Ideal.mul_mem_left _ (p x) ha) h3
    have := Ideal.map_le_iff_le_comap.mpr (show maximalIdeal A ≤ (maximalIdeal S).comap p from hpl)
    rw [htop] at this
    exact (maximalIdeal.isMaximal S).ne_top (top_unique this)
  have hsurj : Function.Surjective p := by
    have hH : IsHausdorff ((maximalIdeal A).map p) S := by rw [hmap]; infer_instance
    apply surjective_of_mk_map_comp_surjective (I := maximalIdeal A) p
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := hres y
    refine ⟨MvPowerSeries.C a, ?_⟩
    rw [RingHom.comp_apply, hp1, eq_comm, Ideal.Quotient.eq, hmap]; exact ha
  refine ⟨p, hp1, hp2, hsurj, fun g hg hpg t ht => ?_⟩
  have hdΛ : ringKrullDim Λ = 1 :=
    IsPrincipalIdealRing.ringKrullDim_eq_one Λ (IsDiscreteValuationRing.not_isField Λ)
  obtain ⟨x, hx2, hx⟩ := OMA.P420702.kernel_parameter_of_codimension_one p hsurj (by
    rw [OMA.P420702.dimension_series_regular, hdΛ,
      ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S), ← hN, add_comm])
  have hF : (MvPowerSeries.C w - g : A) ∈ Ideal.span {x} := by
    rw [← hx, RingHom.mem_ker, map_sub, hp1, hpg, sub_self]
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hF
  have hxm : x ∈ maximalIdeal A := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 : p x = 0 := by rw [← RingHom.mem_ker, hx]; exact Ideal.mem_span_singleton_self x
    have := hu.map p
    rw [h1] at this; exact not_isUnit_zero this
  have hvu : IsUnit v := by
    by_contra hvn
    have h1 := Ideal.mul_mem_mul hxm ((mem_maximalIdeal _).mpr hvn)
    rw [← hv, ← sq] at h1
    have h2 := Ideal.mem_map_of_mem (MvPowerSeries.constantCoeff (σ := Fin N) (R := Λ)) h1
    have h3 : (maximalIdeal A).map (MvPowerSeries.constantCoeff (σ := Fin N) (R := Λ)) ≤
        maximalIdeal Λ :=
      Ideal.map_le_iff_le_comap.mpr fun x hx => Ideal.mem_comap.mpr ((unit_iff_const x).mp hx)
    rw [Ideal.map_pow] at h2
    have h4 := Ideal.pow_right_mono h3 2 h2
    rw [map_sub, hg, sub_zero, MvPowerSeries.constantCoeff_C, hw, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at h4
    obtain ⟨z, hz⟩ := h4
    have : w * z = 1 := mul_left_cancel₀ h0 (by linear_combination -hz)
    exact (mem_maximalIdeal _).mp hwm (IsUnit.of_mul_eq_one z this)
  have h1 : t ∈ Ideal.span {x} := by rw [← hx]; exact ht
  obtain ⟨u, rfl⟩ := hvu
  rw [hv]
  exact (Units.mul_right_dvd).mpr (Ideal.mem_span_singleton.mp h1)

end Levels
end OMA.P_mo_243113_R3_H4

namespace OMA.P_mo_243113_R3_H4
open IsLocalRing OMA.R_mo_243113_R3 OMA.S_mo_243113
section Tower
variable (S : ℕ → Type) [∀ i, CommRing (S i)] [∀ i, IsRegularLocalRing (S i)]
  [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)] (ψ : ∀ i, S (i+1) →+* S i)

/-- Build a compatible family one step at a time. -/
lemma dep_chain {C : ℕ → Type} (Q : ∀ n, C n → Prop) (r : ∀ n, C n → C (n+1) → Prop)
    (h0 : ∃ a, Q 0 a) (hs : ∀ n a, Q n a → ∃ b, Q (n+1) b ∧ r n a b) :
    ∃ f : ∀ n, C n, (∀ n, Q n (f n)) ∧ ∀ n, r n (f n) (f (n+1)) := by
  classical
  obtain ⟨a, ha⟩ := h0
  let f : ∀ n, {a : C n // Q n a} := fun n => Nat.rec ⟨a, ha⟩
    (fun n b => ⟨(hs n b.1 b.2).choose, (hs n b.1 b.2).choose_spec.1⟩) n
  exact ⟨fun n => (f n).1, fun n => (f n).2, fun n => (hs n (f n).1 (f n).2).choose_spec.2⟩

variable {S ψ}

omit [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)] in
lemma limit_low (x : projLimRing S ψ) {i j : ℕ} (h : i ≤ j) (hz : x.1 j = 0) : x.1 i = 0 := by
  induction j, h using Nat.le_induction with
  | base => exact hz
  | succ j hj ih => exact ih (by rw [← x.2 j, hz, map_zero])

omit [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)] in
lemma stationary (hs : ∀ i, Function.Surjective (ψ i)) (k : ℕ)
    (hk : ∀ i ≥ k, Function.Injective (ψ i)) : FinReg (projLimRing S ψ) := by
  let e : projLimRing S ψ →+* S k := (Pi.evalRingHom S k).comp (projLimRing S ψ).subtype
  have he : ∀ x : projLimRing S ψ, e x = x.1 k := fun _ => rfl
  have h1 : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [he] at hx
    apply Subtype.ext
    funext i
    change x.1 i = 0
    rcases le_total i k with hi | hi
    · exact limit_low x hi hx
    · induction i, hi using Nat.le_induction with
      | base => exact hx
      | succ i hi ih =>
        exact (injective_iff_map_eq_zero (ψ i)).mp (hk i hi) _ (by rw [x.2 i, ih])
  have h2 : Function.Surjective e := by
    intro y
    obtain ⟨x, hx⟩ := Relations.onto (φ := ψ) hs k y
    exact ⟨x, hx⟩
  have h3 : FinReg (S k) := fun P _ _ =>
    AuslanderBuchsbaum.isRegularLocalRing_localization_atPrime P
  exact h3.equiv (RingEquiv.ofBijective e ⟨h1, h2⟩).symm

omit [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)] in
lemma local_trans (hs : ∀ i, Function.Surjective (ψ i)) (i : ℕ) (x : S (i+1)) :
    ψ i x ∈ maximalIdeal (S i) ↔ x ∈ maximalIdeal (S (i+1)) := by
  have : IsLocalHom (ψ i) := IsLocalHom.of_surjective _ (hs i)
  rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    isUnit_map_iff]

/-- Compatible coefficients with a prescribed uniformizer. -/
def Coeffs (S : ℕ → Type) [∀ i, CommRing (S i)] [∀ i, IsRegularLocalRing (S i)]
    (ψ : ∀ i, S (i+1) →+* S i) : Prop :=
  ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsDomain Λ) (_ : IsDiscreteValuationRing Λ)
    (_ : IsAdicComplete (maximalIdeal Λ) Λ) (w : Λ) (c : ∀ n, Λ →+* S n),
    maximalIdeal Λ = Ideal.span {w} ∧ w ≠ 0 ∧ (∀ n, (ψ n).comp (c (n+1)) = c n) ∧
    (∀ n, IsLocalHom (c n)) ∧ ∀ n, ∀ y : S n, ∃ a, y - c n a ∈ maximalIdeal (S n)

/-- Lift coefficients from a field of characteristic zero through one transition. -/
lemma lift_charZero {A B k : Type} [CommRing A] [CommRing B] [Field k] [CharZero k]
    [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [IsLocalRing B]
    (u : A →+* B) (hu : Function.Surjective u) (a : k →+* B) : ∃ g : k →+* A, u.comp g = a := by
  have : IsLocalHom u := IsLocalHom.of_surjective u hu
  have : CharZero (ResidueField B) :=
    charZero_of_injective_ringHom ((residue B).comp a).injective
  have : CharZero (ResidueField A) := (ResidueField.map u).charZero
  obtain ⟨j0, _⟩ := OMA.P420702.coefficient_field_of_charZero_residue (R := A)
  let j : ℚ →+* A := j0.comp (algebraMap ℚ (ResidueField A))
  let : Algebra ℚ A := j.toAlgebra
  have hfs := OMA.P420702.formallySmooth_charZero ℚ k
  let I := RingHom.ker u
  have hI : I ≤ maximalIdeal A := le_maximalIdeal (RingHom.ker_ne_top u)
  have : IsAdicComplete I A := adic_mono (m := maximalIdeal A) (Ideal.fg_of_isNoetherianRing _) hI
  let e : A ⧸ I ≃+* B := RingHom.quotientKerEquivOfSurjective hu
  let f : k →ₐ[ℚ] A ⧸ I := (e.symm.toRingHom.comp a).toRatAlgHom
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (I := I) f
  refine ⟨g.toRingHom, RingHom.ext fun x => ?_⟩
  have h1 : Ideal.Quotient.mk I (g x) = e.symm (a x) := DFunLike.congr_fun hg x
  have h2 := congrArg e h1
  rw [RingEquiv.apply_symm_apply] at h2
  exact h2

lemma span_zero_field (K : Type) [Field K] :
    Ideal.span (Set.range fun _ : ℕ => (0 : K)) = maximalIdeal K := by
  rw [maximalIdeal_eq_bot]; simp

lemma coeffs (hs : ∀ i, Function.Surjective (ψ i)) : Coeffs S ψ := by
  let k := ResidueField (S 0)
  have step : ∀ {Λ : Type} [CommRing Λ] (n : ℕ) (a : Λ →+* S n) (g : Λ →+* S (n+1)),
      (ψ n).comp g = a → (∀ y : S n, ∃ z, y - a z ∈ maximalIdeal (S n)) →
      ∀ y : S (n+1), ∃ z, y - g z ∈ maximalIdeal (S (n+1)) := by
    intro Λ _ n a g hg h y
    obtain ⟨z, hz⟩ := h (ψ n y)
    refine ⟨z, (local_trans hs n _).mp ?_⟩
    rw [map_sub, ← RingHom.comp_apply (ψ n) g, hg]; exact hz
  have start : ∀ {Λ : Type} [CommRing Λ] (c : Λ →+* S 0),
      Function.Surjective ((residue (S 0)).comp c) →
      ∀ y : S 0, ∃ z, y - c z ∈ maximalIdeal (S 0) := by
    intro Λ _ c hc y
    obtain ⟨z, hz⟩ := hc (residue _ y)
    refine ⟨z, ?_⟩
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]; exact hz.symm
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpp | rfl
  · have : Fact p.Prime := ⟨hpp⟩
    have : CharP (ResidueField (S 0)) p := hp
    obtain ⟨V, _, _, _, _, _, c0, hc0, hm, hres⟩ :=
      OMA.P420702.absolute_coefficient_map (R := S 0) p
    obtain ⟨c, h1, h2⟩ := dep_chain (C := fun n => V →+* S n)
      (fun n c => IsLocalHom c ∧ ∀ y : S n, ∃ z, y - c z ∈ maximalIdeal (S n))
      (fun n a b => (ψ n).comp b = a) ⟨c0, hc0, start c0 hres⟩ (fun n a ha => by
        have := ha.1
        obtain ⟨g, hg⟩ := OMA.P420702.lift_coefficient_presentation p hm (ψ n) (hs n) a
        refine ⟨g, ⟨⟨fun x hx => ha.1.map_nonunit x ?_⟩, step n a g hg ha.2⟩, hg⟩
        rw [← hg]; exact hx.map (ψ n))
    exact ⟨V, _, inferInstance, inferInstance, inferInstance, p, c, hm,
      Nat.cast_ne_zero.mpr hpp.ne_zero, h2, fun n => (h1 n).1, fun n => (h1 n).2⟩
  · have : CharZero k := CharP.charP_to_charZero k
    have : CharZero (ResidueField (S 0)) := this
    obtain ⟨i0, hi0⟩ := OMA.P420702.coefficient_field_of_charZero_residue (R := S 0)
    obtain ⟨c, h1, h2⟩ := dep_chain (C := fun n => k →+* S n)
      (fun n c => ∀ y : S n, ∃ z, y - c z ∈ maximalIdeal (S n))
      (fun n a b => (ψ n).comp b = a) ⟨i0, start i0 (by rw [hi0]; exact Function.surjective_id)⟩
      (fun n a ha => by
        obtain ⟨g, hg⟩ := lift_charZero (ψ n) (hs n) a
        exact ⟨g, step n a g hg ha, hg⟩)
    have hk : maximalIdeal k = ⊥ := maximalIdeal_eq_bot
    have : IsAdicComplete (maximalIdeal k) k := by rw [hk]; infer_instance
    refine ⟨PowerSeries k, _, inferInstance, inferInstance,
      OMA.H3Proof.powerSeries_isAdicComplete_maximalIdeal, PowerSeries.X,
      fun n => (c n).comp PowerSeries.constantCoeff, PowerSeries.maximalIdeal_eq_span_X,
      PowerSeries.X_ne_zero, fun n => by rw [← RingHom.comp_assoc, h2], fun n => ⟨fun x hx => ?_⟩,
      fun n y => ?_⟩
    · rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      intro h
      rw [RingHom.comp_apply, h, map_zero] at hx
      exact not_isUnit_zero hx
    · obtain ⟨z, hz⟩ := h1 n y
      exact ⟨PowerSeries.C z, by simpa using hz⟩

/-- A complete tower is stationary or is a hypersurface in countably many variables. -/
theorem tower_finReg (hs : ∀ i, Function.Surjective (ψ i)) : FinReg (projLimRing S ψ) := by
  classical
  let D : ℕ → ℕ := fun n => (maximalIdeal (S n)).spanFinrank
  have hD1 : ∀ n, D n ≤ D (n+1) := fun n => by
    change (maximalIdeal (S n)).spanFinrank ≤ _
    rw [← map_maximalIdeal_of_surjective (ψ n) (hs n)]
    exact Ideal.spanFinrank_map_le_of_fg _ (Ideal.fg_of_isNoetherianRing _)
  have hDm : Monotone D := monotone_nat_of_le_succ hD1
  by_cases hst : ∃ k, ∀ i ≥ k, D (i+1) ≤ D i
  · obtain ⟨k, hk⟩ := hst
    exact stationary hs k fun i hi => transition_injective (ψ i) (hs i) (hk i hi)
  push Not at hst
  have hDu : ∀ N, ∃ n, N ≤ D n := by
    intro N
    induction N with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ N ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨i, hi, hlt⟩ := hst n
      exact ⟨i+1, by have := hDm hi; omega⟩
  obtain ⟨Λ, _, _, _, _, w, c, hw, h0, hc, hcl, hres⟩ := coeffs hs
  obtain ⟨X, hX, hXψ⟩ := dep_chain (C := fun n => ℕ → S n)
    (fun n X => (∀ i, D n ≤ i → X i = 0) ∧ Ideal.span (Set.range X) = maximalIdeal (S n))
    (fun n a b => ∀ i, ψ n (b i) = a i) (by
      obtain ⟨X, h1, h2, h3⟩ := extend_parameters (D 0) (S 0) (ResidueField (S 0)) (residue (S 0))
        residue_surjective rfl (fun _ => 0) (fun _ _ => rfl) (span_zero_field _)
      exact ⟨X, h2, h3⟩) (fun n a ha => by
      obtain ⟨X, h1, h2, h3⟩ := extend_parameters (D (n+1)) (S (n+1)) (S n) (ψ n) (hs n) rfl a
        ha.1 ha.2
      exact ⟨X, ⟨h2, h3⟩, h1⟩)
  choose p hp1 hp2 hp3 hp4 using fun n =>
    level w hw h0 (c n) (hcl n) (hres n) (X n) (hX n).1 (hX n).2
  let T := MvPowerSeries ℕ Λ
  let F : ∀ n, T →+* S n := fun n => (p n).comp (cutVars Λ (D n))
  have hF : ∀ n t, F n t = p n (cutVars Λ (D n) t) := fun _ _ => rfl
  have hFC : ∀ n a, F n (MvPowerSeries.C a) = c n a := fun n a => by
    rw [hF, ← hp1 n a]; congr 1; exact MvPowerSeries.killCompl_C a
  have hFX : ∀ n i, F n (MvPowerSeries.X i) = X n i := fun n i => by
    rw [hF]
    by_cases hi : i < D n
    · have : cutVars Λ (D n) (MvPowerSeries.X i) = MvPowerSeries.X ⟨i, hi⟩ :=
        MvPowerSeries.killCompl_X (e := Fin.valEmbedding) (⟨i, hi⟩ : Fin (D n))
      rw [this]; exact hp2 n ⟨i, hi⟩
    · have : cutVars Λ (D n) (MvPowerSeries.X i) = 0 :=
        MvPowerSeries.killCompl_X_eq_zero (by
          rintro ⟨j, rfl⟩; exact hi j.2)
      rw [this, map_zero, (hX n).1 i (not_lt.mp hi)]
  have hFs : ∀ n, Function.Surjective (F n) := fun n => (hp3 n).comp (cutVars_surj _)
  have hFt : ∀ n, ∀ t ∈ tail Λ (D n), F n t = 0 := fun n t ht => by
    rw [hF, show cutVars Λ (D n) t = 0 from ht, map_zero]
  have hFk : ∀ n, ∀ G : T, MvPowerSeries.constantCoeff G = 0 → F n G = c n w → ∀ t, F n t = 0 →
      ∃ q, t - (MvPowerSeries.C w - G) * q ∈ tail Λ (D n) := by
    intro n G hG hFG t ht
    obtain ⟨v, hv⟩ := hp4 n (cutVars Λ (D n) G) (by rw [cutVars_const, hG]) hFG _ ht
    obtain ⟨q, rfl⟩ := cutVars_surj (D n) v
    refine ⟨q, ?_⟩
    change cutVars Λ (D n) _ = 0
    have : cutVars Λ (D n) (MvPowerSeries.C w) = MvPowerSeries.C w := MvPowerSeries.killCompl_C w
    rw [map_sub, map_mul, map_sub, this, hv, sub_self]
  have hFψ : ∀ n t, ψ n (F (n+1) t) = F n t := by
    intro n
    let e : Fin (D n) ↪ Fin (D (n+1)) := Fin.castLEEmb (hD1 n)
    let r : MvPowerSeries (Fin (D (n+1))) Λ →+* MvPowerSeries (Fin (D n)) Λ :=
      (MvPowerSeries.killCompl (R := Λ) e).toRingHom
    have hr : ∀ t, r (cutVars Λ (D (n+1)) t) = cutVars Λ (D n) t := by
      intro t
      ext d
      rw [cutVars_coeff]
      change MvPowerSeries.coeff d (MvPowerSeries.killCompl e _) = _
      rw [MvPowerSeries.coeff_killCompl, cutVars_coeff]
      congr 2
      rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain,
        Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
      rfl
    have hh : (ψ n).comp (p (n+1)) = (p n).comp r := by
      have key : ∀ i : Fin (D (n+1)), (p n).comp r (MvPowerSeries.X i) = X n i := by
        intro i
        have h1 : cutVars Λ (D (n+1)) (MvPowerSeries.X (i : ℕ)) = MvPowerSeries.X i :=
          MvPowerSeries.killCompl_X (e := Fin.valEmbedding) i
        rw [RingHom.comp_apply, ← h1, hr]; exact hFX n i
      have key2 : ∀ i : Fin (D (n+1)), (ψ n).comp (p (n+1)) (MvPowerSeries.X i) = X n i := by
        intro i
        rw [RingHom.comp_apply]
        have := hp2 (n+1) i
        rw [this]; exact hXψ n i
      apply OMA.P420702.powerSeries_hom_ext_local
      · ext a
        simp only [RingHom.comp_apply]
        rw [show r (MvPowerSeries.C a) = MvPowerSeries.C a from MvPowerSeries.killCompl_C a,
          hp1, hp1, ← RingHom.comp_apply, hc]
      · intro i; rw [key, key2]
      · intro i; rw [key2, ← (hX n).2]; exact Ideal.subset_span ⟨i, rfl⟩
    intro t
    rw [hF, hF, ← hr, ← RingHom.comp_apply, hh]; rfl
  have hex : ∀ n, ∃ G : T, MvPowerSeries.constantCoeff G = 0 ∧ F n G = c n w := by
    intro n
    have h1 : c n w ∈ Ideal.span (Set.range (X n)) := by
      rw [(hX n).2, mem_maximalIdeal, mem_nonunits_iff]
      intro hh
      have h2 : w ∈ maximalIdeal Λ := hw ▸ Ideal.mem_span_singleton_self w
      exact (mem_maximalIdeal _).mp h2 ((hcl n).map_nonunit w hh)
    obtain ⟨a, ha⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp h1
    choose b hb using fun i => hFs n (a i)
    refine ⟨∑ i ∈ a.support, b i * MvPowerSeries.X i, ?_, ?_⟩
    · rw [map_sum]; exact Finset.sum_eq_zero fun i _ => by simp
    · rw [map_sum, ← ha, Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hb, hFX, smul_eq_mul]
  have htc : ∀ n, ∀ t ∈ tail Λ (D n), MvPowerSeries.constantCoeff t = 0 := fun n t ht => by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact mem_tail.mp ht 0 fun _ _ => rfl
  obtain ⟨Gs, hG1, hG2⟩ := dep_chain (C := fun _ => T)
    (fun n G => MvPowerSeries.constantCoeff G = 0 ∧ F n G = c n w)
    (fun n a b => b - a ∈ tail Λ (D n)) (hex 0) (fun n a ha => by
      obtain ⟨G', h1, h2⟩ := hex (n+1)
      have h3 : F n G' = c n w := by
        rw [← hFψ, h2, ← RingHom.comp_apply, hc]
      obtain ⟨q, hq⟩ := hFk n G' h1 h3 (a - G') (by rw [map_sub, ha.2, h3, sub_self])
      have h4 := htc n _ hq
      rw [map_sub, map_sub, map_mul, map_sub, ha.1, h1, MvPowerSeries.constantCoeff_C] at h4
      have h5 : MvPowerSeries.constantCoeff q = 0 := by
        have : w * MvPowerSeries.constantCoeff q = 0 := by linear_combination -h4
        exact (mul_eq_zero.mp this).resolve_left h0
      refine ⟨G' + (MvPowerSeries.C w - G') * q, ⟨?_, ?_⟩, ?_⟩
      · rw [map_add, map_mul, h1, h5, mul_zero, add_zero]
      · rw [map_add, map_mul, map_sub, hFC, h2, sub_self, zero_mul, add_zero]
      · have := neg_mem hq
        convert this using 1; ring)
  obtain ⟨G, hG⟩ := tail_limit D hDu hDm Gs hG2
  have hGc : MvPowerSeries.constantCoeff G = 0 := by
    have := htc 0 _ (hG 0)
    rwa [map_sub, (hG1 0).1, sub_zero] at this
  have hGF : ∀ n, F n G = c n w := fun n => by
    have := hFt n _ (hG n)
    rw [map_sub, (hG1 n).2, sub_eq_zero] at this; exact this
  have hW : ∀ n, F n (MvPowerSeries.C w - G) = 0 := fun n => by rw [map_sub, hFC, hGF, sub_self]
  let ρ : T →+* projLimRing S ψ :=
    (RingHom.pi F).codRestrict (projLimRing S ψ) (fun t i => hFψ i t)
  have hρ : ∀ t n, (ρ t).1 n = F n t := fun _ _ => rfl
  have hρs : Function.Surjective ρ := by
    intro r
    obtain ⟨t, ht1, ht2⟩ := dep_chain (C := fun _ => T) (fun n t => F n t = r.1 n)
      (fun n a b => b - a ∈ tail Λ (D n)) (hFs 0 _) (fun n a ha => by
        obtain ⟨t', ht'⟩ := hFs (n+1) (r.1 (n+1))
        obtain ⟨q, hq⟩ := hFk n G hGc (hGF n) (t' - a) (by
          rw [map_sub, ha, ← hFψ, ht', r.2 n, sub_self])
        refine ⟨t' - (MvPowerSeries.C w - G) * q, ?_, ?_⟩
        · change F (n+1) _ = _
          rw [map_sub, map_mul, hW, zero_mul, sub_zero, ht']
        · convert hq using 1; ring)
    obtain ⟨s, hs'⟩ := tail_limit D hDu hDm t ht2
    refine ⟨s, Subtype.ext (funext fun n => ?_)⟩
    have := hFt n _ (hs' n)
    rw [map_sub, ht1 n, sub_eq_zero] at this
    exact this
  have hρk : RingHom.ker ρ = Ideal.span {MvPowerSeries.C w - G} := by
    apply le_antisymm
    · intro t ht
      have ht' : ∀ n, F n t = 0 := fun n => by
        rw [← hρ, (RingHom.mem_ker).mp ht]; rfl
      choose q hq using fun n => hFk n G hGc (hGF n) t (ht' n)
      have hq2 : ∀ n, q (n+1) - q n ∈ tail Λ (D n) := by
        intro n
        have h1 : (MvPowerSeries.C w - G) * (q (n+1) - q n) ∈ tail Λ (D n) := by
          have := Ideal.sub_mem _ (hq n) (tail_anti (hD1 n) (hq (n+1)))
          convert this using 1; ring
        refine ((tail_prime (D n)).mem_or_mem h1).resolve_left fun hh => h0 ?_
        have := htc n _ hh
        rwa [map_sub, hGc, sub_zero, MvPowerSeries.constantCoeff_C] at this
      obtain ⟨s, hs'⟩ := tail_limit D hDu hDm q hq2
      rw [Ideal.mem_span_singleton]
      refine ⟨s, sub_eq_zero.mp (tail_haus D hDu _ fun n => ?_)⟩
      have := Ideal.sub_mem _ (hq n) (Ideal.mul_mem_left _ (MvPowerSeries.C w - G) (hs' n))
      convert this using 1; ring
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact Subtype.ext (funext fun n => hW n)
  obtain ⟨e⟩ := ringEquiv_of_surj ρ hρs _ hρk
  exact (hypersurface_finReg w hw h0 G hGc).equiv e

end Tower
end OMA.P_mo_243113_R3_H4


theorem OMA.solution : OMA.R_mo_243113_R3.H4 := by
  intro S _ _ _ ψ hs P _ hP
  exact OMA.P_mo_243113_R3_H4.tower_finReg hs P hP
