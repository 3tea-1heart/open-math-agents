import OMAStatements.S_mo_130013
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Depth.Rees
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring

open OMA.S_mo_130013

namespace OMA.P_mo_130013

open Ideal IsLocalRing Module MvPolynomial RingTheory.Sequence CategoryTheory CategoryTheory.Abelian


lemma davis_prime_avoidance {R : Type*} [CommRing R] (s : Finset (Ideal R))
    (hp : ∀ p ∈ s, p.IsPrime) (x : R) (K : Ideal R)
    (havoid : ∀ p ∈ s, x ∉ p ∨ ¬ (K ≤ p)) :
    ∃ y ∈ K, ∀ p ∈ s, x + y ∉ p := by
  classical
  let t : Finset (Ideal R) := s.filter (fun p ↦ ∀ q ∈ s, p ≤ q → q = p)
  have hmax : ∀ q ∈ s, ∃ p ∈ t, q ≤ p := by
    intro q hqs
    have hne : (s.filter (fun p ↦ q ≤ p)).Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hqs, le_rfl⟩⟩
    obtain ⟨p, hp_mem, hp_max⟩ := (s.filter (fun p ↦ q ≤ p)).exists_maximal hne
    rw [Finset.mem_filter] at hp_mem
    refine ⟨p, Finset.mem_filter.mpr ⟨hp_mem.1, fun r hrs hpr ↦ ?_⟩, hp_mem.2⟩
    exact le_antisymm (hp_max (Finset.mem_filter.mpr ⟨hrs, hp_mem.2.trans hpr⟩) hpr) hpr
  suffices h : ∃ y ∈ K, ∀ p ∈ t, x + y ∉ p by
    obtain ⟨y, hyK, hyt⟩ := h
    refine ⟨y, hyK, fun q hqs hxq ↦ ?_⟩
    obtain ⟨p, hpt, hqp⟩ := hmax q hqs
    exact hyt p hpt (hqp hxq)
  have ht_prime : ∀ p ∈ t, p.IsPrime := fun p hp' ↦ hp _ (Finset.mem_filter.mp hp').1
  have ht_avoid : ∀ p ∈ t, x ∉ p ∨ ¬ (K ≤ p) :=
    fun p hp' ↦ havoid p (Finset.mem_filter.mp hp').1
  have ht_anti : ∀ p ∈ t, ∀ q ∈ t, q ≠ p → ¬ (q ≤ p) := by
    intro p hp' q hq' hne hle
    exact hne ((Finset.mem_filter.mp hq').2 p (Finset.mem_filter.mp hp').1 hle).symm
  suffices hgen : ∀ (t0 : Finset (Ideal R)),
      (∀ p ∈ t0, p.IsPrime) →
      (∀ p ∈ t0, x ∉ p ∨ ¬ (K ≤ p)) →
      (∀ p ∈ t0, ∀ q ∈ t0, q ≠ p → ¬ (q ≤ p)) →
      ∃ y ∈ K, ∀ p ∈ t0, x + y ∉ p from hgen t ht_prime ht_avoid ht_anti
  clear ht_prime ht_avoid ht_anti
  intro t0 ht_prime ht_avoid ht_anti
  induction t0 using Finset.induction_on with
  | empty => exact ⟨0, K.zero_mem, by simp⟩
  | @insert p t' hp_not_mem ih =>
    have ht'_prime : ∀ q ∈ t', q.IsPrime := fun q hq ↦ ht_prime q (Finset.mem_insert_of_mem hq)
    have ht'_avoid : ∀ q ∈ t', x ∉ q ∨ ¬ (K ≤ q) :=
      fun q hq ↦ ht_avoid q (Finset.mem_insert_of_mem hq)
    have ht'_anti : ∀ q₁ ∈ t', ∀ q₂ ∈ t', q₂ ≠ q₁ → ¬ (q₂ ≤ q₁) :=
      fun q₁ hq₁ q₂ hq₂ ↦
        ht_anti q₁ (Finset.mem_insert_of_mem hq₁) q₂ (Finset.mem_insert_of_mem hq₂)
    obtain ⟨y', hy'K, hy't'⟩ := ih ht'_prime ht'_avoid ht'_anti
    by_cases hxp : x + y' ∉ p
    · refine ⟨y', hy'K, fun q hq ↦ ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqt'
      · exact hxp
      · exact hy't' q hqt'
    · push_neg at hxp
      have hp_prime : p.IsPrime := ht_prime p (Finset.mem_insert_self p t')
      have hK_not_le : ¬ (K ≤ p) := by
        rcases ht_avoid p (Finset.mem_insert_self p t') with hxn | hK
        · intro hKp
          exact hxn ((p.add_mem_iff_left (hKp hy'K)).mp hxp)
        · exact hK
      obtain ⟨k, hkK, hkp⟩ := SetLike.not_le_iff_exists.mp hK_not_le
      have hex_prod : ∃ z : R, (∀ q ∈ t', z ∈ q) ∧ z ∉ p := by
        have hchoose : ∀ q : t', ∃ z : R, z ∈ q.1 ∧ z ∉ p := by
          intro q
          have hne : q.1 ≠ p := fun h ↦ hp_not_mem (h ▸ q.2)
          have hnotle : ¬ (q.1 ≤ p) := ht_anti p (Finset.mem_insert_self p t') q.1
            (Finset.mem_insert_of_mem q.2) hne
          exact SetLike.not_le_iff_exists.mp hnotle
        choose z hz using hchoose
        refine ⟨∏ q : t', z q, fun q hqt' ↦ ?_, ?_⟩
        · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem z (Finset.mem_univ (⟨q, hqt'⟩ : t'))
          rw [hc]
          exact q.mul_mem_right c (hz ⟨q, hqt'⟩).1
        · have hprod_not : ∀ (u : Finset t'), (∏ q ∈ u, z q) ∉ p := by
            intro u
            induction u using Finset.induction_on with
            | empty =>
              rw [Finset.prod_empty]
              exact fun h1 ↦ hp_prime.ne_top ((Ideal.eq_top_iff_one p).mpr h1)
            | @insert a u' ha ihu =>
              rw [Finset.prod_insert ha]
              exact fun hmul ↦ (hp_prime.mem_or_mem hmul).elim (hz a).2 ihu
          exact hprod_not Finset.univ
      obtain ⟨z, hzt', hzp⟩ := hex_prod
      refine ⟨y' + k * z, K.add_mem hy'K (K.mul_mem_right z hkK), fun q hq ↦ ?_⟩
      rcases Finset.mem_insert.mp hq with hqp | hqt'
      · rw [hqp, ← add_assoc]
        intro hmem
        have hkz : k * z ∈ p := (p.add_mem_iff_right hxp).mp hmem
        rcases hp_prime.mem_or_mem hkz with h1 | h2
        · exact hkp h1
        · exact hzp h2
      · rw [← add_assoc]
        intro hmem
        have hxy' : x + y' ∈ q := (q.add_mem_iff_left (q.mul_mem_left k (hzt' q hqt'))).mp hmem
        exact hy't' q hqt' hxy'

open Pointwise in
lemma isDomain_and_exists_isRegular_of_isRegularLocalRing :
    ∀ (d : ℕ) (T : Type) [CommRing T] [IsRegularLocalRing T],
      (maximalIdeal T).spanFinrank = d →
      IsDomain T ∧ ∃ rs : List T, rs.length = d ∧
        (∀ r ∈ rs, r ∈ maximalIdeal T) ∧ IsRegular T rs := by
  intro d
  induction d with
  | zero =>
    intro T _ _ hspan
    have hm_bot : maximalIdeal T = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal T).fg_of_isNoetherianRing).mp hspan
    have hfield : IsField T := isField_iff_maximalIdeal_eq.mpr hm_bot
    letI : Field T := hfield.toField
    exact ⟨inferInstance, [], rfl, by simp, IsRegular.nil T T⟩
  | succ d ih =>
    intro T _ _ hspan
    have hdim : ringKrullDim T = (d + 1 : ℕ) := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := T), hspan, Nat.cast_succ]
    have hm_ne_bot : maximalIdeal T ≠ ⊥ := by
      intro hbot
      have hfield : IsField T := isField_iff_maximalIdeal_eq.mpr hbot
      letI : Field T := hfield.toField
      have h0 : ringKrullDim T = 0 := ringKrullDim_eq_zero_of_isField hfield
      rw [h0] at hdim
      norm_cast at hdim
    have hm_not_le_sq : ¬ (maximalIdeal T ≤ maximalIdeal T ^ 2) := by
      intro hle
      apply hm_ne_bot
      have hfg := (maximalIdeal T).fg_of_isNoetherianRing
      have hle' : maximalIdeal T ≤ maximalIdeal T • maximalIdeal T := by
        simpa [pow_two, smul_eq_mul] using hle
      obtain ⟨r, hr1, hr0⟩ :=
        Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
          (maximalIdeal T) (maximalIdeal T) hfg hle'
      have hru : IsUnit r := by
        rw [← IsLocalRing.notMem_maximalIdeal]
        intro hrm
        have : (1 : T) ∈ maximalIdeal T := by
          simpa using (maximalIdeal T).sub_mem hrm hr1
        exact (IsLocalRing.maximalIdeal.isMaximal T).ne_top
          ((Ideal.eq_top_iff_one _).mpr this)
      rw [eq_bot_iff]
      intro a ha
      have ha0 : r * a = 0 := hr0 a ha
      exact hru.mul_left_cancel (by simpa using ha0)
    let Smin : Set (Ideal T) := minimalPrimes T
    have hSmin_fin : Smin.Finite := minimalPrimes.finite_of_isNoetherianRing T
    have hnot_min : ∀ q ∈ Smin, ¬ (maximalIdeal T ≤ q) := by
      intro q hq hle
      have hqm : q = maximalIdeal T := le_antisymm (le_maximalIdeal hq.1.1.ne_top) hle
      have hbot_min : ∀ p : Ideal T, p.IsPrime → p = maximalIdeal T := by
        intro p hp
        have hqp : q ≤ p := by
          by_contra hnot
          exact hnot (hq.2 ⟨hp, bot_le⟩ ((le_maximalIdeal hp.ne_top).trans_eq hqm.symm))
        exact le_antisymm (le_maximalIdeal hp.ne_top) (hqm ▸ hqp)
      have hk0 : Ring.KrullDimLE 0 T := Ring.KrullDimLE.mk₀ fun p hp ↦ by
        rw [hbot_min p hp]
        exact maximalIdeal.isMaximal T
      have hle0 : ringKrullDim T ≤ 0 := Ring.krullDimLE_iff.mp hk0
      rw [hdim] at hle0
      norm_cast at hle0
    let S_all : Set (Ideal T) := insert (maximalIdeal T ^ 2) Smin
    have hS_fin : S_all.Finite := hSmin_fin.insert _
    have hnot_cov : ¬ ((maximalIdeal T : Set T) ⊆ ⋃ I ∈ S_all, (I : Set T)) := by
      rw [Ideal.subset_union_prime_finite hS_fin (maximalIdeal T ^ 2) (maximalIdeal T ^ 2)]
      · rintro ⟨I, hI, hle⟩
        rcases hI with rfl | hI
        · exact hm_not_le_sq hle
        · exact hnot_min I hI hle
      · intro I hI hne _
        rcases hI with rfl | hI
        · exact (hne rfl).elim
        · exact hI.1.1
    rw [Set.not_subset] at hnot_cov
    obtain ⟨x, hx_mem, hx_not⟩ := hnot_cov
    have hx_not_sq : x ∉ maximalIdeal T ^ 2 := fun h ↦
      hx_not (Set.mem_biUnion (Set.mem_insert _ _) h)
    have hx_not_min : ∀ q ∈ Smin, x ∉ q := fun q hq hxq ↦
      hx_not (Set.mem_biUnion (Set.mem_insert_of_mem _ hq) hxq)
    let Q := T ⧸ Ideal.span {x}
    have hQ_nontriv : Nontrivial Q := by
      refine Ideal.Quotient.nontrivial_iff.mpr ?_
      intro htop
      have hle : Ideal.span {x} ≤ maximalIdeal T :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem)
      exact (maximalIdeal.isMaximal T).ne_top (eq_top_iff.mpr (htop ▸ hle))
    have hdim_le : ringKrullDim Q + 1 ≤ ringKrullDim T := by
      have hx_reg_ann : ∀ p ∈ (Module.annihilator T T).minimalPrimes, x ∉ p := by
        intro p hp
        have hann : Module.annihilator T T = ⊥ :=
          eq_bot_iff.mpr fun r hr ↦ Submodule.mem_bot _ |>.mpr (by simpa using Module.mem_annihilator.mp hr 1)
        rw [hann] at hp
        exact hx_not_min p hp
      have h1 := Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes (M := T) hx_reg_ann
      have h2 : Ideal.span {x} = x • (⊤ : Ideal T) := by simp [← Submodule.ideal_span_singleton_smul]
      rw [Module.supportDim_quotient_eq_ringKrullDim, Module.supportDim_self_eq_ringKrullDim] at h1
      rwa [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquivAlgOfEq T h2).toRingEquiv]
    have hdim_ge : ringKrullDim T ≤ ringKrullDim Q + 1 := by
      have h1 := ringKrullDim_le_ringKrullDim_quotSMulTop_succ hx_mem
      have h2 : Ideal.span {x} = x • (⊤ : Ideal T) := by simp [← Submodule.ideal_span_singleton_smul]
      rwa [← ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquivAlgOfEq T h2).toRingEquiv] at h1
    have hdim_Q : ringKrullDim Q = (d : ℕ) := by
      have h_eq : ringKrullDim Q + 1 = (d + 1 : ℕ) := (le_antisymm hdim_le hdim_ge).trans hdim
      rcases hq : ringKrullDim Q with _ | _ | n
      · exfalso; rw [hq] at h_eq; exact WithBot.bot_ne_coe h_eq
      · exfalso; rw [hq] at h_eq
        have h1 : (⊤ : ℕ∞) + 1 = ((d + 1 : ℕ) : ℕ∞) := WithBot.coe_inj.mp h_eq
        rw [top_add] at h1
        change (none : Option ℕ) = some (d + 1) at h1
        exact Option.some_ne_none (d + 1) h1.symm
      · rw [hq] at h_eq
        have h1 : (n : ℕ∞) + 1 = (d + 1 : ℕ) := WithBot.coe_inj.mp h_eq
        have h2 : n + 1 = d + 1 := Nat.cast_injective h1
        exact congrArg Nat.cast (Nat.succ.inj h2)
    haveI : IsLocalRing Q := IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x}))
      Ideal.Quotient.mk_surjective
    haveI : IsNoetherianRing Q := inferInstance
    have hQ_max_comap : (maximalIdeal Q).comap (Ideal.Quotient.mk (Ideal.span {x})) =
        RingHom.ker (Ideal.Quotient.mk (Ideal.span {x})) ⊔ maximalIdeal T := by
      rw [Ideal.mk_ker]
      have hle : Ideal.span {x} ≤ maximalIdeal T :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem)
      rw [sup_of_le_right hle]
      exact IsLocalRing.eq_maximalIdeal
        (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    let fcot := Ideal.mapCotangent (maximalIdeal T) (maximalIdeal Q)
      (Algebra.ofId T Q) (le_of_le_of_eq le_sup_right hQ_max_comap.symm)
    have hfcot_surj : Function.Surjective fcot :=
      Ideal.mapCotangent_surjective_of_comap_eq Ideal.Quotient.mk_surjective hQ_max_comap
    have hx_ker : fcot ((maximalIdeal T).toCotangent ⟨x, hx_mem⟩) = 0 := by
      rw [Ideal.mapCotangent_toCotangent]
      have hzx : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      have hsub0 : (⟨(Algebra.ofId T Q) x, (le_of_le_of_eq le_sup_right hQ_max_comap.symm) hx_mem⟩ :
          maximalIdeal Q) = 0 := Subtype.ext hzx
      rw [hsub0, map_zero]
    have hx_ne_zero : (maximalIdeal T).toCotangent ⟨x, hx_mem⟩ ≠ 0 := by
      rw [ne_eq, Ideal.toCotangent_eq_zero]
      exact hx_not_sq
    let Ksub : Submodule (ResidueField T) (CotangentSpace T) :=
      Submodule.span (ResidueField T) {(maximalIdeal T).toCotangent ⟨x, hx_mem⟩}
    have hcot_T : Module.finrank (ResidueField T) (CotangentSpace T) = d + 1 := by
      rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hspan]
    have hK_finrank : Module.finrank (ResidueField T) Ksub = 1 :=
      finrank_span_singleton hx_ne_zero
    have hquot_finrank : Module.finrank (ResidueField T) (CotangentSpace T ⧸ Ksub) = d := by
      have hadd := Submodule.finrank_quotient_add_finrank Ksub
      rw [hK_finrank, hcot_T] at hadd
      omega
    let bQ := Module.finBasisOfFinrankEq (ResidueField T) (CotangentSpace T ⧸ Ksub) hquot_finrank
    choose v_lift hv_lift using fun i : Fin d ↦ Ksub.mkQ_surjective (bQ i)
    choose y hy using fun i : Fin d ↦ (maximalIdeal Q).toCotangent_surjective (fcot (v_lift i))
    have hspan_Q_cot : Submodule.span (ResidueField Q)
        ((maximalIdeal Q).toCotangent '' Set.range y) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨u, rfl⟩ := hfcot_surj z
      have hu_sum : Ksub.mkQ u = ∑ i : Fin d, (bQ.repr (Ksub.mkQ u) i) • bQ i :=
        (bQ.sum_repr (Ksub.mkQ u)).symm
      choose r hr using fun i : Fin d ↦
        IsLocalRing.residue_surjective (bQ.repr (Ksub.mkQ u) i)
      have hu_diff : u - ∑ i : Fin d, r i • v_lift i ∈ Ksub := by
        rw [← Submodule.Quotient.mk_eq_zero Ksub]
        change Ksub.mkQ (u - ∑ i : Fin d, r i • v_lift i) = 0
        rw [map_sub, map_sum, hu_sum]
        have h_eq : ∑ i : Fin d, (bQ.repr (Ksub.mkQ u)) i • bQ i =
            ∑ i : Fin d, Ksub.mkQ (r i • v_lift i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← algebraMap_smul (ResidueField T) (r i) (v_lift i), LinearMap.map_smul]
          change _ = IsLocalRing.residue T (r i) • Ksub.mkQ (v_lift i)
          rw [hr i, hv_lift i]
        rw [h_eq, sub_self]
      rw [Submodule.mem_span_singleton] at hu_diff
      obtain ⟨c_bar, hc_bar⟩ := hu_diff
      obtain ⟨c, hc⟩ := IsLocalRing.residue_surjective c_bar
      have hc_smul : c • (maximalIdeal T).toCotangent ⟨x, hx_mem⟩ =
          c_bar • (maximalIdeal T).toCotangent ⟨x, hx_mem⟩ := by
        rw [← algebraMap_smul (ResidueField T) c]
        change IsLocalRing.residue T c • _ = _
        rw [hc]
      have hfcot_diff : fcot (u - ∑ i : Fin d, r i • v_lift i) = 0 := by
        rw [← hc_bar, ← hc_smul, LinearMap.map_smul, hx_ker, smul_zero]
      have hfcot_u : fcot u = ∑ i : Fin d, r i • (maximalIdeal Q).toCotangent (y i) := by
        have := sub_eq_zero.mp (by rwa [map_sub] at hfcot_diff)
        rw [this, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.map_smul, hy i]
      rw [hfcot_u]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hsm_Q : r i • (maximalIdeal Q).toCotangent (y i) =
          (algebraMap Q (ResidueField Q) (algebraMap T Q (r i))) •
            (maximalIdeal Q).toCotangent (y i) := by
        rw [algebraMap_smul, algebraMap_smul]
      rw [hsm_Q]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y i, ⟨i, rfl⟩, rfl⟩)
    rw [CotangentSpace.span_image_eq_top_iff] at hspan_Q_cot
    have hmaxQ_eq_span : maximalIdeal Q = Ideal.span (Set.range (fun i : Fin d ↦ (y i : Q))) := by
      apply le_antisymm
      · intro a ha
        have ha_top : (⟨a, ha⟩ : maximalIdeal Q) ∈ Submodule.span Q (Set.range y) := by
          rw [hspan_Q_cot]; trivial
        have hmap := Submodule.mem_map_of_mem (f := (maximalIdeal Q).subtype) ha_top
        rw [Submodule.map_span, ← Set.range_comp] at hmap
        exact hmap
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact (y i).2
    have hQ_span_le : (maximalIdeal Q).spanFinrank ≤ d := by
      rw [hmaxQ_eq_span]
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
      rw [← Set.image_univ]
      exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
    haveI : IsRegularLocalRing Q := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le Q
      (by rw [hdim_Q]; exact Nat.cast_le.mpr hQ_span_le)
    have hQ_span_eq : (maximalIdeal Q).spanFinrank = d := by
      have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := Q)
      rw [hdim_Q] at h
      exact Nat.cast_injective h
    obtain ⟨hQ_dom, rsQ, hrsQ_len, hrsQ_mem, hrsQ_reg⟩ := ih Q hQ_span_eq
    have hx_prime : (Ideal.span {x}).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime (Ideal.span {x})).mp hQ_dom
    have hT_dom : IsDomain T := by
      suffices hbot_prime : (⊥ : Ideal T).IsPrime by
        haveI : NoZeroDivisors T :=
          ⟨fun {a b} hab ↦ by
            simpa only [Submodule.mem_bot] using hbot_prime.mem_or_mem (by rw [Submodule.mem_bot]; exact hab)⟩
        exact NoZeroDivisors.to_isDomain T
      obtain ⟨q, hq_min, hq_le⟩ := Ideal.exists_minimalPrimes_le (J := Ideal.span {x}) bot_le
      have hq_prime : q.IsPrime := hq_min.1.1
      have hq_bot : q = ⊥ := by
        have hle_mul : q ≤ Ideal.span {x} • q := by
          intro a ha
          obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (hq_le ha)
          have hb_mem : b ∈ q := (hq_prime.mul_mem_iff_mem_or_mem.mp ha).resolve_left
            (fun hx_q ↦ hx_not_min q hq_min hx_q)
          have hxb : x * b ∈ Ideal.span {x} • q :=
            Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) hb_mem
          simpa [mul_comm] using hxb
        have hle_pow : ∀ n : ℕ, q ≤ (Ideal.span {x}) ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            calc q ≤ Ideal.span {x} • q := hle_mul
              _ ≤ Ideal.span {x} • (Ideal.span {x}) ^ n := Submodule.smul_mono le_rfl ihn
              _ = (Ideal.span {x}) ^ (n + 1) := by rw [smul_eq_mul, pow_succ']
        have hq_inf : q ≤ ⨅ n : ℕ, (Ideal.span {x}) ^ n := le_iInf hle_pow
        rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {x}) hx_prime.ne_top] at hq_inf
        exact le_bot_iff.mp hq_inf
      exact hq_bot ▸ hq_prime
    have hx_reg : IsSMulRegular T x := by
      letI := hT_dom
      have hx0 : x ≠ 0 := fun h0 ↦ hx_not_sq (h0 ▸ Ideal.zero_mem _)
      intro a b hab
      exact mul_left_cancel₀ hx0 hab
    let liftQ : Q → T := Function.surjInv Ideal.Quotient.mk_surjective
    let rsT : List T := x :: rsQ.map liftQ
    refine ⟨hT_dom, rsT, by simp [rsT, hrsQ_len], ?_, ?_⟩
    · intro r hr
      simp only [rsT, List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨q, hq_mem, rfl⟩
      · exact hx_mem
      · have hq_max := hrsQ_mem q hq_mem
        have hmk : Ideal.Quotient.mk (Ideal.span {x}) (liftQ q) = q :=
          Function.surjInv_eq Ideal.Quotient.mk_surjective q
        rw [← hmk] at hq_max
        have hcomap : liftQ q ∈ (maximalIdeal Q).comap (Ideal.Quotient.mk (Ideal.span {x})) := hq_max
        rw [hQ_max_comap] at hcomap
        rcases Submodule.mem_sup.mp hcomap with ⟨a, ha, b, hb, hab⟩
        rw [← hab]
        rw [Ideal.mk_ker] at ha
        exact (maximalIdeal T).add_mem ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem)) ha) hb
    · rw [isRegular_cons_iff]
      refine ⟨hx_reg, ?_⟩
      have h_eq_smul : Ideal.span {x} = x • (⊤ : Ideal T) := by
        simp [← Submodule.ideal_span_singleton_smul]
      let e := (Submodule.quotEquivOfEq (x • (⊤ : Ideal T)) (Ideal.span {x}) h_eq_smul.symm).toAddEquiv
      have hfor : List.Forall₂ (fun (r : T) (s : Q) ↦ ∀ m, e (r • m) = s • e m) (rsQ.map liftQ) rsQ := by
        rw [List.forall₂_map_left_iff, List.forall₂_same]
        intro q _ m
        induction m using Submodule.Quotient.induction_on with | _ a =>
        change Ideal.Quotient.mk (Ideal.span {x}) (liftQ q * a) = q * Ideal.Quotient.mk (Ideal.span {x}) a
        rw [map_mul, Function.surjInv_eq Ideal.Quotient.mk_surjective q]
      exact (e.isRegular_congr hfor).mpr hrsQ_reg

lemma ext_subsingleton_of_iso {T : Type} [CommRing T] {X M N : ModuleCat.{0} T}
    (e : M ≅ N) {i : ℕ} (hM : Subsingleton (Ext X M i)) : Subsingleton (Ext X N i) := by
  apply subsingleton_of_forall_eq 0
  intro y
  have h0 : y.comp (Ext.mk₀ e.inv) (add_zero i) = 0 := Subsingleton.eq_zero _
  have h1 : (y.comp (Ext.mk₀ e.inv) (add_zero i)).comp (Ext.mk₀ e.hom) (add_zero i) = 0 := by
    rw [h0, Ext.zero_comp]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    e.inv_hom_id, Ext.comp_mk₀_id] at h1
  exact h1

lemma ext_subsingleton_of_isRegular_smul {T : Type} [CommRing T] [IsNoetherianRing T]
    {X : ModuleCat.{0} T} {M : ModuleCat.{0} T} {x : T} (reg : IsSMulRegular M x) {h : ℕ}
    (hex : ∀ i < h, Subsingleton (Ext X M i)) :
    ∀ i < h - 1, Subsingleton (Ext X (ModuleCat.of T (QuotSMulTop x M)) i) := by
  intro i hi
  have hS : (M.smulShortComplex x).ShortExact := reg.smulShortComplex_shortExact
  apply subsingleton_of_forall_eq 0
  intro y
  have hy_delta : y.comp hS.extClass (rfl : i + 1 = i + 1) = 0 := by
    haveI : Subsingleton (Ext X (M.smulShortComplex x).X₁ (i + 1)) := hex (i + 1) (by omega)
    exact Subsingleton.eq_zero _
  obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₃ X hS y rfl hy_delta
  haveI : Subsingleton (Ext X (M.smulShortComplex x).X₂ i) := hex i (by omega)
  rw [Subsingleton.eq_zero z, Ext.zero_comp]
  rfl

lemma ext_subsingleton_quotient_of_isRegular {T : Type} [CommRing T] [IsNoetherianRing T]
    (X : ModuleCat.{0} T) :
    ∀ (rs : List T) (M : ModuleCat.{0} T) [Module.Finite T M] {h : ℕ},
      (∀ i < h, Subsingleton (Ext X M i)) →
      IsRegular M rs →
      ∀ i < h - rs.length, Subsingleton (Ext X (ModuleCat.of T (M ⧸ Ideal.ofList rs • (⊤ : Submodule T M))) i) := by
  intro rs
  induction rs with
  | nil =>
    intro M _ h hex _ i hi
    simp only [List.length_nil, tsub_zero] at hi
    rw [Ideal.ofList_nil, Submodule.bot_smul]
    exact ext_subsingleton_of_iso (Submodule.quotEquivOfEqBot ⊥ rfl).symm.toModuleIso (hex i hi)
  | cons x rs' ih =>
    intro M _ h hex hreg i hi
    rw [isRegular_cons_iff] at hreg
    have hex1 := ext_subsingleton_of_isRegular_smul hreg.1 hex
    have hex2 := ih (ModuleCat.of T (QuotSMulTop x M)) hex1 hreg.2 i (by simp only [List.length_cons] at hi; omega)
    exact ext_subsingleton_of_iso
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x rs').symm.toModuleIso hex2

lemma not_mem_associatedPrimes_quot_of_isRegular_of_lt_height {T : Type} [CommRing T]
    [IsRegularLocalRing T] {h : ℕ} (hdim : ringKrullDim T = (h : ℕ))
    {rs : List T} (hreg : IsRegular T rs) (hlen : rs.length < h) :
    maximalIdeal T ∉ associatedPrimes T (T ⧸ Ideal.ofList rs) := by
  intro hass
  have hspan_eq : (maximalIdeal T).spanFinrank = h := by
    have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := T)
    rw [hdim] at h1
    exact Nat.cast_injective h1
  obtain ⟨_, ys, hys_len, hys_mem, hys_reg⟩ :=
    isDomain_and_exists_isRegular_of_isRegularLocalRing h T hspan_eq
  let X := ModuleCat.of T (Shrink.{0} (ResidueField T))
  have hsmul_lt : maximalIdeal T • (⊤ : Submodule T T) < ⊤ := by
    rw [smul_eq_mul, Ideal.mul_top]
    exact lt_top_iff_ne_top.mpr (maximalIdeal.isMaximal T).ne_top
  have hex_T : ∀ i < h, Subsingleton (Ext X (ModuleCat.of T T) i) := by
    have htfae := (ModuleCat.exists_isRegular_tfae (maximalIdeal T) h (ModuleCat.of T T) hsmul_lt).out 3 0
    apply htfae.mp ⟨ys, hys_len, hys_mem, hys_reg⟩ X inferInstance
      (Module.Finite.equiv (Shrink.linearEquiv T (ResidueField T)).symm)
    · rw [(Shrink.linearEquiv T (ResidueField T)).support_eq, Module.support_eq_zeroLocus]
      intro p hp
      rw [PrimeSpectrum.mem_zeroLocus]
      have hann : Module.annihilator T (ResidueField T) = maximalIdeal T := by
        ext r
        rw [Module.mem_annihilator]
        refine ⟨fun hr ↦ ?_, fun hr x ↦ ?_⟩
        · have h1 : Ideal.Quotient.mk (maximalIdeal T) r * 1 = 0 := hr 1
          rwa [mul_one, Ideal.Quotient.eq_zero_iff_mem] at h1
        · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk (maximalIdeal T) r * Ideal.Quotient.mk (maximalIdeal T) a = 0
          rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right a _ hr
      rw [hann] at hp
      exact hp
  have hex_quot := ext_subsingleton_quotient_of_isRegular X rs (ModuleCat.of T T) hex_T hreg 0
    (by omega)
  have h_eq_ideal : Ideal.ofList rs = Ideal.ofList rs • (⊤ : Ideal T) := by simp
  have hex_quot' : Subsingleton (Ext X (ModuleCat.of T (T ⧸ Ideal.ofList rs)) 0) :=
    ext_subsingleton_of_iso (Submodule.quotEquivOfEq _ _ h_eq_ideal.symm).toModuleIso hex_quot
  have hhom_sub : Subsingleton (X ⟶ ModuleCat.of T (T ⧸ Ideal.ofList rs)) :=
    Ext.addEquiv₀.subsingleton_congr.mp hex_quot'
  rcases isAssociatedPrime_iff.mp hass with ⟨_, x, hx⟩
  have hker_x : maximalIdeal T = LinearMap.ker (LinearMap.toSpanSingleton T _ x) := by
    ext r
    simp [hx, Submodule.mem_colon_singleton]
  let f : ResidueField T →ₗ[T] (T ⧸ Ideal.ofList rs) :=
    Submodule.liftQ (maximalIdeal T) (LinearMap.toSpanSingleton T _ x) hker_x.le
  have hf_inj : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hker_x.symm.le)
  let g : X ⟶ ModuleCat.of T (T ⧸ Ideal.ofList rs) :=
    ModuleCat.ofHom (f.comp (Shrink.linearEquiv T (ResidueField T)).toLinearMap)
  have hg_inj : Function.Injective g := hf_inj.comp (Shrink.linearEquiv T _).injective
  let e_sh := equivShrink.{0} (ResidueField T)
  have hne : g (e_sh 1) ≠ g (e_sh 0) := fun h ↦
    one_ne_zero (e_sh.injective (hg_inj h))
  have hg0 : g = 0 := hhom_sub.elim g 0
  have heq : g (e_sh 1) = g (e_sh 0) := by simp [hg0]
  exact hne heq

lemma ringKrullDim_localization_atPrime_eq_height {S : Type*} [CommRing S] [IsNoetherianRing S]
    (p : Ideal S) [p.IsPrime] :
    ringKrullDim (Localization.AtPrime p) = p.height := by
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalization.height_under p.primeCompl (maximalIdeal (Localization.AtPrime p)),
    IsLocalization.AtPrime.under_maximalIdeal _ p]

lemma mem_associatedPrimes_map_atPrime {T : Type*} [CommRing T] [IsNoetherianRing T] (I : Ideal T)
    (p : Ideal T) [p.IsPrime] (hp : p ∈ associatedPrimes T (T ⧸ I)) :
    maximalIdeal (Localization.AtPrime p) ∈
      associatedPrimes (Localization.AtPrime p)
        (Localization.AtPrime p ⧸ I.map (algebraMap T (Localization.AtPrime p))) := by
  haveI : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl (Localization.AtPrime p) inferInstance
  rcases isAssociatedPrime_iff.mp hp with ⟨_, x, hx⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine isAssociatedPrime_iff.mpr ⟨inferInstance, Ideal.Quotient.mk _ (algebraMap T _ b), le_antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl z
    have hmem : a ∈ p := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal,
        IsLocalization.mk'_mem_map_algebraMap_iff] at hz
      obtain ⟨t, ht, hta⟩ := hz
      exact (‹p.IsPrime›.mul_mem_iff_mem_or_mem.mp hta).resolve_left ht
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot] at hmem
    have hab : a * b ∈ I := by
      have : Ideal.Quotient.mk I (a * b) = 0 := hmem
      rwa [Ideal.Quotient.eq_zero_iff_mem] at this
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change Ideal.Quotient.mk _ (IsLocalization.mk' _ a s * algebraMap T _ b) = 0
    have hprod : IsLocalization.mk' (Localization.AtPrime p) a s *
        algebraMap T (Localization.AtPrime p) b =
        algebraMap T (Localization.AtPrime p) (a * b) *
          IsLocalization.mk' (Localization.AtPrime p) 1 s := by
      rw [IsLocalization.mk'_eq_mul_mk'_one, map_mul]
      ring
    rw [Ideal.Quotient.eq_zero_iff_mem, hprod]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hab)
  · intro z hz
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl z
    have hmem : a ∈ p := by
      have h0 : (IsLocalization.mk' (Localization.AtPrime p) a s) •
          Ideal.Quotient.mk (I.map (algebraMap T (Localization.AtPrime p)))
            (algebraMap T (Localization.AtPrime p) b) = 0 := by
        simpa [Submodule.mem_colon_singleton] using hz
      change Ideal.Quotient.mk _ (IsLocalization.mk' (Localization.AtPrime p) a s *
        algebraMap T (Localization.AtPrime p) b) = 0 at h0
      rw [Ideal.Quotient.eq_zero_iff_mem] at h0
      have h1 : algebraMap T (Localization.AtPrime p) (a * b) ∈
          I.map (algebraMap T (Localization.AtPrime p)) := by
        have hs : algebraMap T (Localization.AtPrime p) s *
            (IsLocalization.mk' (Localization.AtPrime p) a s *
              algebraMap T (Localization.AtPrime p) b) =
            algebraMap T (Localization.AtPrime p) (a * b) := by
          rw [← mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul,
            IsLocalization.mk'_mul_cancel_left, map_mul]
        rw [← hs]
        exact Ideal.mul_mem_left _ _ h0
      rw [← IsLocalization.mk'_one (M := p.primeCompl) (Localization.AtPrime p) (a * b),
        IsLocalization.mk'_mem_map_algebraMap_iff] at h1
      obtain ⟨t, ht, htab⟩ := h1
      have hta : (t : T) * a ∈ p := by
        rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot]
        change Ideal.Quotient.mk I ((t : T) * a * b) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, mul_assoc]
        exact htab
      exact (‹p.IsPrime›.mul_mem_iff_mem_or_mem.mp hta).resolve_left ht
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hmem)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma associatedPrimes_atPrime_subset_minimalPrimes {S : Type} [CommRing S] [IsRegularRing S]
    {q : Ideal S} [hq_prime : q.IsPrime] {r : ℕ} (f : Fin r → S)
    (hJ_le_q : Ideal.span (Set.range f) ≤ q)
    (hJT_ht : ∀ P : Ideal (Localization.AtPrime q), P.IsPrime →
      (Ideal.span (Set.range f)).map (algebraMap S (Localization.AtPrime q)) ≤ P →
      (r : ℕ∞) ≤ P.height) :
    associatedPrimes (Localization.AtPrime q)
      (Localization.AtPrime q ⧸
        (Ideal.span (Set.range f)).map (algebraMap S (Localization.AtPrime q))) ⊆
      ((Ideal.span (Set.range f)).map (algebraMap S (Localization.AtPrime q))).minimalPrimes := by
  let T := Localization.AtPrime q
  let JT : Ideal T := (Ideal.span (Set.range f)).map (algebraMap S T)
  intro Q hQ
  by_contra hQ_not_min
  haveI hQ_prime : Q.IsPrime := hQ.1
  have hJT_le_Q : JT ≤ Q := by
    rcases isAssociatedPrime_iff.mp hQ with ⟨_, x, hx⟩
    intro a ha
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot]
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (a * b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right b _ ha
  obtain ⟨P0, hP0_min, hP0_le⟩ := Ideal.exists_minimalPrimes_le hJT_le_Q
  have hP0_lt : P0 < Q := lt_of_le_of_ne hP0_le (fun h ↦ hQ_not_min (h ▸ hP0_min))
  have hQ_ht_ge : (r + 1 : ℕ∞) ≤ Q.height := by
    haveI : P0.IsPrime := hP0_min.1.1
    have := Ideal.height_add_one_le_of_lt_of_isPrime hP0_lt
    exact le_trans (add_le_add (hJT_ht P0 hP0_min.1.1 hP0_min.1.2) le_rfl) this
  let TQ := Localization.AtPrime Q
  letI : CommRing TQ := inferInstance
  haveI : IsRegularLocalRing TQ := IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (M := q.primeCompl) Q).toRingEquiv
  have hQ_ne_top : Q.height ≠ ⊤ := Ideal.height_ne_top hQ_prime.ne_top
  obtain ⟨h, hQ_ht_eq⟩ := ENat.ne_top_iff_exists.mp hQ_ne_top
  have hTQ_dim : ringKrullDim TQ = (h : ℕ) := by
    rw [ringKrullDim_localization_atPrime_eq_height Q, ← hQ_ht_eq]
    rfl
  have hr_lt_h : r + 1 ≤ h := by
    rw [← hQ_ht_eq] at hQ_ht_ge
    exact_mod_cast hQ_ht_ge
  let JTQ : Ideal TQ := JT.map (algebraMap T TQ)
  have hJTQ_le_max : JTQ ≤ maximalIdeal TQ := by
    rw [Ideal.map_le_iff_le_comap]
    exact hJT_le_Q.trans_eq (IsLocalization.AtPrime.under_maximalIdeal TQ Q).symm
  have hJTQ_ht : ∀ P : Ideal TQ, P.IsPrime → JTQ ≤ P → (r : ℕ∞) ≤ P.height := by
    intro P hP hJTQP
    have hcomap_prime : (P.comap (algebraMap T TQ)).IsPrime := hP.comap _
    have hJT_le_comap : JT ≤ P.comap (algebraMap T TQ) := Ideal.map_le_iff_le_comap.mp hJTQP
    have h1 := hJT_ht (P.comap (algebraMap T TQ)) hcomap_prime hJT_le_comap
    rwa [← IsLocalization.height_under Q.primeCompl P]
  have hbuild : ∀ (m : ℕ) (k : ℕ) (hk : k ≤ r) (hmk : r - k = m) (gs : List TQ),
      gs.length = k → IsRegular TQ gs → (∀ g ∈ gs, g ∈ maximalIdeal TQ) →
      ∀ (rem : Fin (r - k) → TQ),
      Ideal.ofList gs ⊔ Ideal.span (Set.range rem) = JTQ →
      ∃ rs : List TQ, rs.length = r ∧ IsRegular TQ rs ∧ Ideal.ofList rs = JTQ := by
    intro m
    induction m with
    | zero =>
      intro k hk hmk gs hlen hreg hmem rem hsup
      have hkr : k = r := by omega
      subst hkr
      have hrem_empty : Set.range rem = ∅ := by
        ext x
        simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        intro i
        exact Fin.elim0 (hmk ▸ i)
      rw [hrem_empty, Ideal.span_empty, sup_bot_eq] at hsup
      exact ⟨gs, hlen, hreg, hsup⟩
    | succ m ihm =>
      intro k hk hmk gs hlen hreg hmem rem hsup
      have hkr : k < r := by omega
      have hpos : 0 < r - k := by omega
      let i0 : Fin (r - k) := ⟨0, hpos⟩
      let rem' : Fin (r - (k + 1)) → TQ := fun i ↦ rem ⟨i.1 + 1, by omega⟩
      let K : Ideal TQ := Ideal.span (Set.range rem')
      have hspan_rem : Ideal.span (Set.range rem) = Ideal.span {rem i0} ⊔ K := by
        apply le_antisymm
        · rw [Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
          · have hi_eq : i = i0 := Fin.ext hi0
            rw [hi_eq]
            exact Ideal.mem_sup_left (Ideal.subset_span rfl)
          · have : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this]
            exact Ideal.mem_sup_right (Ideal.subset_span ⟨⟨i.1 - 1, by omega⟩, rfl⟩)
        · refine sup_le ?_ ?_
          · rw [Ideal.span_le, Set.singleton_subset_iff]
            exact Ideal.subset_span ⟨i0, rfl⟩
          · rw [Ideal.span_le]
            rintro _ ⟨i, rfl⟩
            exact Ideal.subset_span ⟨⟨i.1 + 1, by omega⟩, rfl⟩
      let Sass := associatedPrimes TQ (TQ ⧸ Ideal.ofList gs)
      have hSass_fin : Sass.Finite := associatedPrimes.finite TQ _
      let s := hSass_fin.toFinset
      have hs_prime : ∀ p ∈ s, p.IsPrime := fun p hp ↦ (hSass_fin.mem_toFinset.mp hp).1
      have hs_avoid : ∀ p ∈ s, rem i0 ∉ p ∨ ¬ (K ≤ p) := by
        intro p hp
        have hp_ass : p ∈ associatedPrimes TQ (TQ ⧸ Ideal.ofList gs) :=
          hSass_fin.mem_toFinset.mp hp
        haveI hp_prime : p.IsPrime := hp_ass.1
        have hgs_le_p : Ideal.ofList gs ≤ p := by
          rcases isAssociatedPrime_iff.mp hp_ass with ⟨_, x, hx⟩
          intro a ha
          rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot]
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk _ (a * b) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right b _ ha
        have hp_ht_le : p.height ≤ k := by
          by_contra hp_gt
          push_neg at hp_gt
          let pT := p.comap (algebraMap T TQ)
          haveI hpT_prime : pT.IsPrime := hp_prime.comap _
          have hp_ne_top : p.height ≠ ⊤ := Ideal.height_ne_top hp_prime.ne_top
          obtain ⟨hp_nat, hp_ht_eq⟩ := ENat.ne_top_iff_exists.mp hp_ne_top
          let Tp := Localization.AtPrime p
          letI : CommRing Tp := inferInstance
          haveI : IsRegularLocalRing Tp := IsRegularLocalRing.of_ringEquiv
            ((IsLocalization.localizationLocalizationAtPrimeIsoLocalization (M := q.primeCompl) pT).toRingEquiv.trans
              (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (M := Q.primeCompl) p).toRingEquiv)
          have hTp_dim : ringKrullDim Tp = (hp_nat : ℕ) := by
            rw [ringKrullDim_localization_atPrime_eq_height p, ← hp_ht_eq]
            rfl
          have hk_lt_hp : k < hp_nat := by
            rw [← hp_ht_eq] at hp_gt
            exact_mod_cast hp_gt
          have hreg_loc : IsRegular Tp (gs.map (algebraMap TQ Tp)) :=
            hreg.toIsWeaklyRegular.isRegular_of_isLocalization_of_mem Tp p fun g hg ↦
              hgs_le_p (Ideal.subset_span (by simpa using hg))
          have hass_loc : maximalIdeal Tp ∈ associatedPrimes Tp (Tp ⧸ Ideal.ofList (gs.map (algebraMap TQ Tp))) := by
            have hmap : Ideal.ofList (gs.map (algebraMap TQ Tp)) =
                (Ideal.ofList gs).map (algebraMap TQ Tp) := by
              rw [Ideal.ofList, Ideal.ofList, Ideal.map_span]
              congr 1
              ext x
              simp
            rw [hmap]
            exact mem_associatedPrimes_map_atPrime (Ideal.ofList gs) p hp_ass
          exact not_mem_associatedPrimes_quot_of_isRegular_of_lt_height hTp_dim hreg_loc
            (by simpa [hlen] using hk_lt_hp) hass_loc
        by_cases hrem0 : rem i0 ∉ p
        · exact Or.inl hrem0
        · right
          intro hKp
          have hJTQ_le_p : JTQ ≤ p := by
            rw [← hsup, hspan_rem]
            exact sup_le hgs_le_p (sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (not_not.mp hrem0))) hKp)
          have hr_le_p := hJTQ_ht p hp_prime hJTQ_le_p
          have : (r : ℕ∞) ≤ k := le_trans hr_le_p hp_ht_le
          norm_cast at this
          omega
      obtain ⟨y, hyK, hy_avoid⟩ := davis_prime_avoidance s hs_prime (rem i0) K hs_avoid
      let g := rem i0 + y
      have hg_mem_max : g ∈ maximalIdeal TQ := by
        have hmem_JTQ : g ∈ JTQ := by
          rw [← hsup, hspan_rem]
          exact Ideal.mem_sup_right (Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl))
            (Ideal.mem_sup_right hyK))
        exact hJTQ_le_max hmem_JTQ
      have hg_reg : IsSMulRegular (TQ ⧸ Ideal.ofList gs) g := by
        by_contra hnot
        have hg_in_union : g ∈ ⋃ p ∈ associatedPrimes TQ (TQ ⧸ Ideal.ofList gs), (p : Set TQ) := by
          rw [biUnion_associatedPrimes_eq_compl_regular TQ (TQ ⧸ Ideal.ofList gs)]
          exact hnot
        rw [Set.mem_iUnion₂] at hg_in_union
        obtain ⟨p, hp_ass, hgp⟩ := hg_in_union
        exact hy_avoid p (hSass_fin.mem_toFinset.mpr hp_ass) hgp
      have hreg_next : IsRegular TQ (gs ++ [g]) := by
        have hw : IsWeaklyRegular TQ (gs ++ [g]) := by
          rw [isWeaklyRegular_append_iff]
          refine ⟨hreg.toIsWeaklyRegular, ?_⟩
          rw [isWeaklyRegular_singleton_iff]
          have h_eq_ideal : Ideal.ofList gs • (⊤ : Submodule TQ TQ) = Ideal.ofList gs := by simp
          let e : (TQ ⧸ (Ideal.ofList gs • (⊤ : Submodule TQ TQ))) ≃ₗ[TQ] (TQ ⧸ Ideal.ofList gs) :=
            Submodule.quotEquivOfEq _ _ h_eq_ideal
          exact (e.isSMulRegular_congr g).mpr hg_reg
        refine RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal (L := TQ) ?_ hw
        intro a ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hmem a ha
        · exact hg_mem_max
      have hsup_next : Ideal.ofList (gs ++ [g]) ⊔ Ideal.span (Set.range rem') = JTQ := by
        rw [← hsup, hspan_rem, Ideal.ofList_append, Ideal.ofList_singleton]
        apply le_antisymm
        · refine sup_le (sup_le le_sup_left ?_) (le_sup_of_le_right le_sup_right)
          rw [Ideal.span_le, Set.singleton_subset_iff]
          exact Ideal.mem_sup_right (Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl))
            (Ideal.mem_sup_right hyK))
        · refine sup_le (le_sup_of_le_left le_sup_left) (sup_le ?_ le_sup_right)
          rw [Ideal.span_le, Set.singleton_subset_iff]
          have : rem i0 = g - y := (add_sub_cancel_right (rem i0) y).symm
          rw [this]
          exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span rfl)))
            (Ideal.mem_sup_right hyK)
      exact ihm (k + 1) (by omega) (by omega) (gs ++ [g]) (by simp [hlen]) hreg_next
        (fun a ha ↦ by
          simp only [List.mem_append, List.mem_singleton] at ha
          rcases ha with ha | rfl
          · exact hmem a ha
          · exact hg_mem_max)
        rem' hsup_next
  have hJTQ_eq : JTQ = Ideal.span (Set.range (fun i ↦ algebraMap S TQ (f i))) := by
    simp [JTQ, JT, Ideal.map_span, ← Set.range_comp, Function.comp_def,
      ← IsScalarTower.algebraMap_apply]
  obtain ⟨rs, hrs_len, hrs_reg, hrs_eq⟩ := hbuild r 0 (Nat.zero_le r) (Nat.sub_zero r) [] rfl
    (IsRegular.nil TQ TQ) (by simp) (fun i ↦ algebraMap S TQ (f i)) (by simpa [hJTQ_eq])
  have hass_TQ : maximalIdeal TQ ∈ associatedPrimes TQ (TQ ⧸ Ideal.ofList rs) := by
    rw [hrs_eq]
    exact mem_associatedPrimes_map_atPrime JT Q hQ
  exact not_mem_associatedPrimes_quot_of_isRegular_of_lt_height hTQ_dim hrs_reg
    (by omega) hass_TQ

lemma associatedPrimes_subset_minimalPrimes_of_height_ge {S : Type} [CommRing S] [IsRegularRing S]
    {r : ℕ} (f : Fin r → S) (hht : ∀ p ∈ (Ideal.span (Set.range f)).minimalPrimes,
      (r : ℕ∞) ≤ p.height) :
    associatedPrimes S (S ⧸ Ideal.span (Set.range f)) ⊆ (Ideal.span (Set.range f)).minimalPrimes := by
  intro q hq
  haveI : q.IsPrime := hq.1
  have hJ_le_q : Ideal.span (Set.range f) ≤ q := by
    rcases isAssociatedPrime_iff.mp hq with ⟨_, x, hx⟩
    intro a ha
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot]
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (a * b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right b _ ha
  have hJT_ht : ∀ P : Ideal (Localization.AtPrime q), P.IsPrime →
      (Ideal.span (Set.range f)).map (algebraMap S (Localization.AtPrime q)) ≤ P →
      (r : ℕ∞) ≤ P.height := by
    intro P hP hle
    have hcomap_prime : (P.comap (algebraMap S (Localization.AtPrime q))).IsPrime := hP.comap _
    obtain ⟨p1, hp1_min, hp1_le⟩ := Ideal.exists_minimalPrimes_le (Ideal.map_le_iff_le_comap.mp hle)
    rw [← IsLocalization.height_under q.primeCompl P]
    exact (hht p1 hp1_min).trans (Ideal.height_mono hp1_le)
  have hloc := associatedPrimes_atPrime_subset_minimalPrimes f hJ_le_q hJT_ht
    (mem_associatedPrimes_map_atPrime (Ideal.span (Set.range f)) q hq)
  obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le hJ_le_q
  have hp_map_le : p.map (algebraMap S (Localization.AtPrime q)) ≤ maximalIdeal (Localization.AtPrime q) := by
    rw [Ideal.map_le_iff_le_comap]
    exact hp_le.trans_eq (IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime q) q).symm
  have hp_disj : Disjoint (q.primeCompl : Set S) (p : Set S) :=
    Set.disjoint_left.mpr fun _ hq' hp' ↦ hq' (hp_le hp')
  have hp_map_prime : (p.map (algebraMap S (Localization.AtPrime q))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl _ p hp_min.1.1 hp_disj
  have hJ_map_le : (Ideal.span (Set.range f)).map (algebraMap S (Localization.AtPrime q)) ≤
      p.map (algebraMap S (Localization.AtPrime q)) := Ideal.map_mono hp_min.1.2
  have heq_map : maximalIdeal (Localization.AtPrime q) = p.map (algebraMap S (Localization.AtPrime q)) :=
    le_antisymm (hloc.2 ⟨hp_map_prime, hJ_map_le⟩ hp_map_le) hp_map_le
  have hcomap_eq : (maximalIdeal (Localization.AtPrime q)).comap (algebraMap S (Localization.AtPrime q)) =
      (p.map (algebraMap S (Localization.AtPrime q))).comap (algebraMap S (Localization.AtPrime q)) :=
    congrArg (Ideal.comap (algebraMap S (Localization.AtPrime q))) heq_map
  rw [← Ideal.under_def, Localization.AtPrime.under_maximalIdeal,
    ← Ideal.under_def, IsLocalization.under_map_of_isPrime_disjoint q.primeCompl _ hp_min.1.1 hp_disj] at hcomap_eq
  rwa [hcomap_eq]


lemma ringKrullDim_eq_of_injective_of_isIntegral {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain B] [Nontrivial A] (f : A →+* B) (hinj : Function.Injective f)
    (hint : f.IsIntegral) :
    ringKrullDim A = ringKrullDim B := by
  letI : Algebra A B := f.toAlgebra
  haveI : Algebra.IsIntegral A B := ⟨hint⟩
  refine le_antisymm ?_ ?_
  · rw [ringKrullDim, ringKrullDim, Order.krullDim, Order.krullDim]
    apply iSup_le
    intro l
    have hker : RingHom.ker (algebraMap A B) ≤ l.head.asIdeal := by
      change RingHom.ker f ≤ l.head.asIdeal
      rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
      exact bot_le
    obtain ⟨Q, hQ_prime, hQ_over⟩ := exists_ideal_over_prime_of_isIntegral_of_isDomain l.head.asIdeal hker
    haveI : Q.LiesOver l.head.asIdeal := ⟨hQ_over.symm⟩
    obtain ⟨L, hL_len, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
    exact le_iSup_of_le L (by simp [hL_len])
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f)
    intro p q hpq
    exact IsIntegral.comap_lt_comap hpq

lemma isMaximal_height_mvPolynomial :
    ∀ (n : ℕ) (K : Type*) [Field K] (M : Ideal (MvPolynomial (Fin n) K)) [M.IsMaximal],
      M.height = n := by
  intro n
  induction n with
  | zero =>
    intro K _ M hM
    let e := MvPolynomial.isEmptyRingEquiv K (Fin 0)
    have hfield : IsField (MvPolynomial (Fin 0) K) := e.toMulEquiv.isField (Field.toIsField K)
    letI : Field (MvPolynomial (Fin 0) K) := hfield.toField
    have hbot : M = ⊥ := (Ideal.eq_bot_or_top M).resolve_right hM.ne_top
    simp [hbot]
  | succ n ih =>
    intro K _ M hM
    let e : MvPolynomial (Fin (n + 1)) K ≃+* Polynomial (MvPolynomial (Fin n) K) :=
      (MvPolynomial.finSuccEquiv K n).toRingEquiv
    let M' : Ideal (Polynomial (MvPolynomial (Fin n) K)) := M.map e
    haveI : M'.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := M'.comap Polynomial.C
    haveI hp_prime : p.IsPrime := Ideal.IsPrime.comap _
    have hint : ((Ideal.Quotient.mk M').comp Polynomial.C).IsIntegral :=
      Polynomial.quotient_mk_comp_C_isIntegral_of_isJacobsonRing M'
    have hquot_field : IsField (MvPolynomial (Fin n) K ⧸ p) := by
      let A := MvPolynomial (Fin n) K ⧸ p
      let L := Polynomial (MvPolynomial (Fin n) K) ⧸ M'
      let f : A →+* L := Ideal.quotientMap M' Polynomial.C le_rfl
      have hf_inj : Function.Injective f := Ideal.quotientMap_injective
      letI : Field L := Ideal.Quotient.field M'
      haveI : IsDomain A := Ideal.Quotient.isDomain p
      refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx ↦ ?_⟩
      have hfx : f x ≠ 0 := fun h ↦ hx (hf_inj (h.trans (map_zero f).symm))
      obtain ⟨r, hr_monic, hr_ev⟩ := hint (f x)⁻¹
      let d := r.natDegree
      have hsum : ∑ i ∈ Finset.range (d + 1),
          f (Ideal.Quotient.mk p (r.coeff i)) * ((f x)⁻¹) ^ i = 0 := by
        rw [Polynomial.eval₂_eq_sum_range] at hr_ev
        exact hr_ev
      have hmul := congrArg (fun z : L ↦ z * (f x) ^ d) hsum
      rw [zero_mul, Finset.sum_mul, Finset.sum_range_succ] at hmul
      have htop : f (Ideal.Quotient.mk p (r.coeff d)) * ((f x)⁻¹) ^ d * (f x) ^ d = 1 := by
        have hrd : r.coeff d = 1 := hr_monic.leadingCoeff
        rw [hrd, map_one, map_one, one_mul, ← mul_pow, inv_mul_cancel₀ hfx, one_pow]
      rw [htop] at hmul
      have hrest : ∑ i ∈ Finset.range d,
          f (Ideal.Quotient.mk p (r.coeff i)) * ((f x)⁻¹) ^ i * (f x) ^ d =
          f (x * ∑ i ∈ Finset.range d, Ideal.Quotient.mk p (r.coeff i) * x ^ (d - 1 - i)) := by
        rw [map_mul, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < d := Finset.mem_range.mp hi
        rw [map_mul, map_pow]
        have hpow : ((f x)⁻¹) ^ i * (f x) ^ d = f x * (f x) ^ (d - 1 - i) := by
          have hd_eq : d = i + (1 + (d - 1 - i)) := by omega
          conv_lhs => rw [hd_eq, pow_add, pow_add, pow_one]
          rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero i hfx), one_mul]
        rw [mul_assoc, hpow]
        ring
      rw [hrest] at hmul
      refine ⟨-(∑ i ∈ Finset.range d, Ideal.Quotient.mk p (r.coeff i) * x ^ (d - 1 - i)), ?_⟩
      apply hf_inj
      rw [map_one, map_mul, map_neg, mul_neg, ← map_mul, ← add_zero (-f (x * _)), ← hmul,
        neg_add_cancel_left]
    haveI hp_max : p.IsMaximal := Ideal.Quotient.maximal_of_isField p hquot_field
    haveI : M'.LiesOver p := ⟨rfl⟩
    have hht1 : M'.height = p.height + 1 := Polynomial.height_eq_height_add_one p M'
    have hht2 : p.height = n := ih K p
    have hht3 : M.height = M'.height := (e.height_map M).symm
    rw [hht3, hht1, hht2]
    norm_cast

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma height_eq_three_of_ringKrullDim_quotient_eq_one
    (p : Ideal (MvPolynomial (Fin 4) ℂ)) (hp : p.IsPrime)
    (hdim : ringKrullDim (MvPolynomial (Fin 4) ℂ ⧸ p) = 1) :
    p.height = 3 := by
  let R := MvPolynomial (Fin 4) ℂ
  haveI : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  obtain ⟨s, _, g, hg_inj, hg_int⟩ :=
    exists_integral_inj_algHom_of_quotient p hp.ne_top
  have hdim_s : ringKrullDim (MvPolynomial (Fin s) ℂ) = 1 := by
    rw [ringKrullDim_eq_of_injective_of_isIntegral g.toRingHom hg_inj hg_int, hdim]
  have hs_eq : s = 1 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_isField (Field.toIsField ℂ),
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at hdim_s
    norm_cast at hdim_s
  subst hs_eq
  letI : Algebra (MvPolynomial (Fin 1) ℂ) (R ⧸ p) := g.toRingHom.toAlgebra
  have hex_trans : ∃ i₀ : Fin 4, ¬ IsAlgebraic ℂ (Ideal.Quotient.mk p (X i₀)) := by
    by_contra h_all
    push_neg at h_all
    haveI halg : Algebra.IsIntegral ℂ (R ⧸ p) := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      induction a using MvPolynomial.induction_on with
      | C c => exact isIntegral_algebraMap
      | add a b ha hb => exact ha.add hb
      | mul_X a i ha =>
        have hi : IsIntegral ℂ (Ideal.Quotient.mk p (X i)) :=
          isAlgebraic_iff_isIntegral.mp (h_all i)
        simpa [map_mul] using ha.mul hi
    have hfield : IsField (R ⧸ p) :=
      (Algebra.IsIntegral.isField_iff_isField (RingHom.injective (algebraMap ℂ (R ⧸ p)))).mp
        (Field.toIsField ℂ)
    letI : Field (R ⧸ p) := hfield.toField
    have h0 : ringKrullDim (R ⧸ p) = 0 := ringKrullDim_eq_zero_of_isField hfield
    rw [h0] at hdim
    norm_cast at hdim
  obtain ⟨i₀, hi₀⟩ := hex_trans
  let y : R ⧸ p := g (X 0)
  let x₀ : R ⧸ p := Ideal.Quotient.mk p (X i₀)
  let Q := FractionRing (R ⧸ p)
  let yQ : Q := algebraMap (R ⧸ p) Q y
  let x₀Q : Q := algebraMap (R ⧸ p) Q x₀
  let φx : Polynomial ℂ →+* Q := Polynomial.eval₂RingHom (algebraMap ℂ Q) x₀Q
  have hφx_inj : Function.Injective φx := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro q hq
    by_contra hq_ne
    apply hi₀
    refine ⟨q, hq_ne, ?_⟩
    rw [Polynomial.aeval_def]
    apply IsFractionRing.injective (R ⧸ p) Q
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomp : (algebraMap (R ⧸ p) Q).comp (algebraMap ℂ (R ⧸ p)) = algebraMap ℂ Q :=
      (IsScalarTower.algebraMap_eq ℂ (R ⧸ p) Q).symm
    rw [hcomp]
    exact hq
  let F := RatFunc ℂ
  let φF : F →+* Q := IsFractionRing.lift hφx_inj
  letI : Algebra F Q := φF.toAlgebra
  have halg_y : IsAlgebraic F yQ := by
    have hint_x0 : IsIntegral (MvPolynomial (Fin 1) ℂ) x₀ := hg_int x₀
    obtain ⟨f_poly, hf_monic, hf_eval⟩ := hint_x0
    let e1 : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
    let f1 : Polynomial (Polynomial ℂ) := f_poly.map e1.toRingHom
    have hf1_monic : f1.Monic := hf_monic.map e1.toRingHom
    let N := f1.natDegree
    let P_y : Polynomial (Polynomial ℂ) :=
      ∑ i ∈ Finset.range (N + 1),
        (f1.coeff i).map Polynomial.C * Polynomial.C (Polynomial.X ^ i)
    have hPy_ne : P_y ≠ 0 := by
      intro h0
      have hc0 : P_y.coeff 0 = 0 := by rw [h0, Polynomial.coeff_zero]
      have hc0_eq : P_y.coeff 0 =
          ∑ i ∈ Finset.range (N + 1), Polynomial.C ((f1.coeff i).coeff 0) * Polynomial.X ^ i := by
        simp only [P_y, Polynomial.finset_sum_coeff]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm]
      rw [hc0_eq] at hc0
      have hN_coeff := congrArg (fun q : Polynomial ℂ ↦ q.coeff N) hc0
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hN_coeff
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_self N))] at hN_coeff
      have hmon : (f1.coeff N).coeff 0 = 1 := by
        have : f1.coeff N = 1 := hf1_monic.leadingCoeff
        rw [this, Polynomial.coeff_one_zero]
      exact one_ne_zero (hmon ▸ hN_coeff)
    have hg_e1 : ∀ q : MvPolynomial (Fin 1) ℂ,
        algebraMap (R ⧸ p) Q (g q) = Polynomial.eval₂ (algebraMap ℂ Q) yQ (e1 q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        change algebraMap (R ⧸ p) Q (g (algebraMap ℂ (MvPolynomial (Fin 1) ℂ) c)) = _
        rw [g.commutes]
        simp only [e1, MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_C, Polynomial.eval₂_C]
        exact (IsScalarTower.algebraMap_apply ℂ (R ⧸ p) Q c).symm
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a i ha =>
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp [e1, map_mul, ha, yQ, y]
    have hPy_eval : Polynomial.eval₂ φx yQ P_y = 0 := by
      have hφx_C : φx.comp Polynomial.C = algebraMap ℂ Q := by
        ext c
        simp [φx]
      have h_ev : Polynomial.eval₂ φx yQ P_y =
          algebraMap (R ⧸ p) Q (Polynomial.eval₂ g.toRingHom x₀ f_poly) := by
        simp only [P_y, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
        rw [Polynomial.eval₂_eq_sum_range, map_sum]
        have hN_eq : N = f_poly.natDegree := hf_monic.natDegree_map e1.toRingHom
        rw [hN_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hf1_c : f1.coeff i = e1 (f_poly.coeff i) := by simp [f1]
        rw [Polynomial.eval₂_map, hφx_C, hf1_c]
        simp only [map_mul, map_pow, φx, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        congr 1
        exact (hg_e1 (f_poly.coeff i)).symm
      change Polynomial.eval₂ g.toRingHom x₀ f_poly = 0 at hf_eval
      rw [h_ev, hf_eval, map_zero]
    refine ⟨P_y.map (algebraMap (Polynomial ℂ) F), ?_, ?_⟩
    · exact fun h0 ↦ hPy_ne (Polynomial.map_injective _
        (IsFractionRing.injective (Polynomial ℂ) F) (h0.trans (Polynomial.map_zero _).symm))
    · simp only [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap F Q).comp (algebraMap (Polynomial ℂ) F) = φx :=
        RingHom.ext fun q ↦ IsFractionRing.lift_algebraMap (K := F) hφx_inj q
      change Polynomial.eval₂ ((algebraMap F Q).comp (algebraMap (Polynomial ℂ) F)) yQ P_y = 0
      rw [hcomp]
      exact hPy_eval
  have halg_vars : ∀ j : Fin 4, IsAlgebraic F (algebraMap (R ⧸ p) Q (Ideal.Quotient.mk p (X j))) := by
    intro j
    have hint_j : IsIntegral (MvPolynomial (Fin 1) ℂ) (Ideal.Quotient.mk p (X j)) :=
      hg_int (Ideal.Quotient.mk p (X j))
    obtain ⟨fj, hfj_monic, hfj_eval⟩ := hint_j
    let e1 : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
    let fj1 : Polynomial (Polynomial ℂ) := fj.map e1.toRingHom
    have hfj1_monic : fj1.Monic := hfj_monic.map e1.toRingHom
    let K_y := IntermediateField.adjoin F {yQ}
    haveI : Algebra.IsAlgebraic F K_y :=
      IntermediateField.isAlgebraic_adjoin_simple halg_y.isIntegral
    let yKy : K_y := ⟨yQ, IntermediateField.subset_adjoin F {yQ} rfl⟩
    let toKy : Polynomial ℂ →+* K_y :=
      Polynomial.eval₂RingHom ((algebraMap F K_y).comp (algebraMap ℂ F)) yKy
    have hcomp_Ky : (algebraMap K_y Q).comp toKy =
        Polynomial.eval₂RingHom (algebraMap ℂ Q) yQ := by
      apply Polynomial.ringHom_ext'
      · refine RingHom.ext fun c ↦ ?_
        simp only [toKy, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rw [← IsScalarTower.algebraMap_apply F K_y Q,
          IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) F c]
        change φF (algebraMap (Polynomial ℂ) F (Polynomial.C c)) = algebraMap ℂ Q c
        rw [IsFractionRing.lift_algebraMap (K := F)]
        simp [φx]
      · simp [toKy, yKy]
    have hg_e1' : ∀ q : MvPolynomial (Fin 1) ℂ,
        algebraMap (R ⧸ p) Q (g q) = Polynomial.eval₂ (algebraMap ℂ Q) yQ (e1 q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        change algebraMap (R ⧸ p) Q (g (algebraMap ℂ (MvPolynomial (Fin 1) ℂ) c)) = _
        rw [g.commutes]
        simp only [e1, MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_C, Polynomial.eval₂_C]
        exact (IsScalarTower.algebraMap_apply ℂ (R ⧸ p) Q c).symm
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a i ha =>
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp [e1, map_mul, ha, yQ, y]
    have hPj_eval : Polynomial.eval₂ (algebraMap K_y Q)
        (algebraMap (R ⧸ p) Q (Ideal.Quotient.mk p (X j))) (fj1.map toKy) = 0 := by
      rw [Polynomial.eval₂_map, hcomp_Ky, Polynomial.eval₂_eq_sum_range]
      have h_eq : ∑ i ∈ Finset.range (fj1.natDegree + 1),
          (Polynomial.eval₂RingHom (algebraMap ℂ Q) yQ) (fj1.coeff i) *
            (algebraMap (R ⧸ p) Q (Ideal.Quotient.mk p (X j))) ^ i =
          algebraMap (R ⧸ p) Q (Polynomial.eval₂ g.toRingHom (Ideal.Quotient.mk p (X j)) fj) := by
        rw [Polynomial.eval₂_eq_sum_range, map_sum]
        have hdeg_fj : fj1.natDegree = fj.natDegree := hfj_monic.natDegree_map e1.toRingHom
        rw [hdeg_fj]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfj1_c : fj1.coeff i = e1 (fj.coeff i) := by simp [fj1]
        rw [hfj1_c]
        simp only [map_mul, map_pow, Polynomial.coe_eval₂RingHom]
        congr 1
        exact (hg_e1' (fj.coeff i)).symm
      change Polynomial.eval₂ g.toRingHom (Ideal.Quotient.mk p (X j)) fj = 0 at hfj_eval
      rw [h_eq, hfj_eval, map_zero]
    have hint_Ky : IsIntegral K_y (algebraMap (R ⧸ p) Q (Ideal.Quotient.mk p (X j))) :=
      ⟨fj1.map toKy, hfj1_monic.map toKy, hPj_eval⟩
    exact hint_Ky.trans_isAlgebraic F
  let e_fin : Fin 4 ≃ {j : Fin 4 // j ≠ i₀} ⊕ {j : Fin 4 // j = i₀} :=
    (Equiv.sumCompl (fun j : Fin 4 ↦ j = i₀)).symm.trans (Equiv.sumComm _ _)
  let e3 : {j : Fin 4 // j ≠ i₀} ≃ Fin 3 :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl, Fintype.card_fin])
  let e1' : MvPolynomial {j : Fin 4 // j = i₀} ℂ ≃ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.uniqueAlgEquiv ℂ {j : Fin 4 // j = i₀}
  let e_R : R ≃ₐ[ℂ] MvPolynomial (Fin 3) (Polynomial ℂ) :=
    ((MvPolynomial.renameEquiv ℂ e_fin).trans (MvPolynomial.sumAlgEquiv ℂ _ _)).trans
      ((MvPolynomial.renameEquiv (MvPolynomial {j : Fin 4 // j = i₀} ℂ) e3).restrictScalars ℂ |>.trans
        ((MvPolynomial.mapAlgEquiv (Fin 3) e1').restrictScalars ℂ))
  let p_mv : Ideal (MvPolynomial (Fin 3) (Polynomial ℂ)) := p.map e_R.toRingEquiv
  haveI hp_mv_prime : p_mv.IsPrime := Ideal.map_isPrime_of_equiv e_R.toRingEquiv
  let M3 : Submonoid (MvPolynomial (Fin 3) (Polynomial ℂ)) :=
    (nonZeroDivisors (Polynomial ℂ)).map
      (MvPolynomial.C : Polynomial ℂ →+* MvPolynomial (Fin 3) (Polynomial ℂ))
  letI := MvPolynomial.algebraMvPolynomial (σ := Fin 3) (R := Polynomial ℂ) (S := F)
  haveI : IsLocalization M3 (MvPolynomial (Fin 3) F) :=
    MvPolynomial.isLocalization (nonZeroDivisors (Polynomial ℂ)) F
  have hdisj : Disjoint (M3 : Set (MvPolynomial (Fin 3) (Polynomial ℂ))) (p_mv : Set _) := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq_nzd, rfl⟩ hmem
    have hq_ne : q ≠ 0 := nonZeroDivisors.ne_zero hq_nzd
    have hmem_p : e_R.symm (MvPolynomial.C q) ∈ p := by
      obtain ⟨x, hxp, hx⟩ :=
        (Ideal.mem_map_iff_of_surjective _ e_R.toRingEquiv.surjective).mp hmem
      have hxeq : x = e_R.symm (MvPolynomial.C q) := by
        rw [← hx]
        exact (e_R.symm_apply_apply x).symm
      exact hxeq ▸ hxp
    have h_ev : e_R.symm (MvPolynomial.C q) = Polynomial.eval₂ C (X i₀) q := by
      have h_C_X : e_R.symm (MvPolynomial.C Polynomial.X) = X i₀ := by
        apply e_R.injective
        rw [AlgEquiv.apply_symm_apply]
        have h1 : e_fin i₀ = Sum.inr ⟨i₀, rfl⟩ := by simp [e_fin]
        have h_ren : (MvPolynomial.renameEquiv ℂ e_fin) (X i₀) = X (e_fin i₀) :=
          MvPolynomial.rename_X e_fin i₀
        dsimp only [e_R, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply]
        rw [h_ren, h1]
        simp only [MvPolynomial.renameEquiv_apply, MvPolynomial.mapAlgEquiv_apply]
        rw [MvPolynomial.sumAlgEquiv_X_inr,
          MvPolynomial.rename_C, MvPolynomial.map_C]
        simp [e1']
      have h_C_C : ∀ a : ℂ, e_R.symm (MvPolynomial.C (Polynomial.C a)) = C a :=
        fun a ↦ e_R.symm.commutes a
      clear hmem_p hmem hq_ne hq_nzd
      induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, Polynomial.eval₂_add, ha, hb]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
          h_C_C a, h_C_X, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    have h0_Q : Polynomial.eval₂ (algebraMap ℂ Q) x₀Q q = 0 := by
      have hmk : algebraMap (R ⧸ p) Q (Ideal.Quotient.mk p (e_R.symm (MvPolynomial.C q))) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem_p, map_zero]
      rw [h_ev, Polynomial.hom_eval₂, Polynomial.hom_eval₂] at hmk
      have hcomp_C : (algebraMap (R ⧸ p) Q).comp ((Ideal.Quotient.mk p).comp MvPolynomial.C) =
          algebraMap ℂ Q :=
        RingHom.ext fun c ↦ (IsScalarTower.algebraMap_apply ℂ (R ⧸ p) Q c).symm
      rwa [hcomp_C] at hmk
    exact hq_ne (hφx_inj (by simpa [φx, map_zero] using h0_Q))
  let pF : Ideal (MvPolynomial (Fin 3) F) :=
    p_mv.map (algebraMap (MvPolynomial (Fin 3) (Polynomial ℂ)) (MvPolynomial (Fin 3) F))
  haveI hpF_prime : pF.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M3
      (MvPolynomial (Fin 3) F) p_mv hp_mv_prime hdisj
  haveI hpF_max : pF.IsMaximal := by
    haveI : IsDomain (MvPolynomial (Fin 3) F ⧸ pF) := Ideal.Quotient.isDomain pF
    let ψ_mv : MvPolynomial (Fin 3) (Polynomial ℂ) →+* Q :=
      MvPolynomial.eval₂Hom φx (fun j ↦
        algebraMap (R ⧸ p) Q (Ideal.Quotient.mk p (X (e3.symm j).1)))
    have heval_R : ∀ b : R, ψ_mv (e_R b) = algebraMap (R ⧸ p) Q (Ideal.Quotient.mk p b) := by
      intro b
      induction b using MvPolynomial.induction_on with
      | C c =>
        change ψ_mv (e_R (algebraMap ℂ R c)) = algebraMap (R ⧸ p) Q (algebraMap ℂ (R ⧸ p) c)
        rw [e_R.commutes, ← IsScalarTower.algebraMap_apply ℂ (R ⧸ p) Q]
        change ψ_mv (MvPolynomial.C (Polynomial.C c)) = algebraMap ℂ Q c
        dsimp only [ψ_mv]
        rw [MvPolynomial.eval₂Hom_C]
        simp [φx]
      | add u v hu hv => simp [map_add, hu, hv]
      | mul_X u k hu =>
        have hXk : ψ_mv (e_R (X k)) = algebraMap (R ⧸ p) Q (Ideal.Quotient.mk p (X k)) := by
          by_cases hk : k = i₀
          · subst hk
            have h1 : e_fin k = Sum.inr ⟨k, rfl⟩ := by simp [e_fin]
            have h_ren : (MvPolynomial.renameEquiv ℂ e_fin) (X k) = X (e_fin k) :=
              MvPolynomial.rename_X e_fin k
            have heR_X : e_R (X k) = MvPolynomial.C Polynomial.X := by
              dsimp only [e_R, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply]
              rw [h_ren, h1]
              simp only [MvPolynomial.renameEquiv_apply, MvPolynomial.mapAlgEquiv_apply]
              rw [MvPolynomial.sumAlgEquiv_X_inr,
                MvPolynomial.rename_C, MvPolynomial.map_C]
              simp [e1']
            rw [heR_X]
            dsimp only [ψ_mv]
            rw [MvPolynomial.eval₂Hom_C]
            simp [φx, x₀Q, x₀]
          · have h1 : e_fin k = Sum.inl ⟨k, hk⟩ := by simp [e_fin, hk]
            have h_ren : (MvPolynomial.renameEquiv ℂ e_fin) (X k) = X (e_fin k) :=
              MvPolynomial.rename_X e_fin k
            have heR_X : e_R (X k) = MvPolynomial.X (e3 ⟨k, hk⟩) := by
              dsimp only [e_R, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply]
              rw [h_ren, h1]
              simp only [MvPolynomial.renameEquiv_apply, MvPolynomial.mapAlgEquiv_apply]
              rw [MvPolynomial.sumAlgEquiv_X_inl,
                MvPolynomial.rename_X, MvPolynomial.map_X]
            rw [heR_X]
            dsimp only [ψ_mv]
            rw [MvPolynomial.eval₂Hom_X', Equiv.symm_apply_apply]
        rw [map_mul, map_mul, hu, map_mul, map_mul, hXk]
    have hψ_ker : p_mv ≤ RingHom.ker ψ_mv := by
      intro a ha
      rw [RingHom.mem_ker]
      obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ e_R.toRingEquiv.surjective).mp ha
      change ψ_mv (e_R b) = 0
      rw [heval_R, Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
    let ψF : MvPolynomial (Fin 3) F →+* Q :=
      IsLocalization.lift (M := M3) (S := MvPolynomial (Fin 3) F)
        (g := ψ_mv) (fun ⟨y, hy⟩ ↦ by
          obtain ⟨q, hq, rfl⟩ := hy
          have hne : ψ_mv (C q) ≠ 0 := by
            dsimp only [ψ_mv]
            rw [MvPolynomial.eval₂Hom_C, ← map_zero φx]
            exact hφx_inj.ne (nonZeroDivisors.ne_zero hq)
          exact hne.isUnit)
    have hpF_le_ker : pF ≤ RingHom.ker ψF := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change ψF (algebraMap (MvPolynomial (Fin 3) (Polynomial ℂ)) (MvPolynomial (Fin 3) F) a) = 0
      rw [IsLocalization.lift_eq]
      exact hψ_ker ha
    have hψF_comp : ψF.comp MvPolynomial.C = φF := by
      refine IsFractionRing.ringHom_ext (A := Polynomial ℂ) fun q ↦ ?_
      rw [RingHom.comp_apply, ← MvPolynomial.map_C, ← MvPolynomial.algebraMap_def,
        IsLocalization.lift_eq, IsFractionRing.lift_algebraMap (K := F)]
      dsimp only [ψ_mv]
      exact MvPolynomial.eval₂Hom_C _ _ q
    have hψF_alg : ∀ c : F, ψF (C c) = φF c :=
      fun c ↦ RingHom.congr_fun hψF_comp c
    have h_ker_eq : RingHom.ker ψ_mv = p_mv := by
      refine le_antisymm ?_ hψ_ker
      intro a ha
      rw [RingHom.mem_ker] at ha
      obtain ⟨b, rfl⟩ := e_R.surjective a
      rw [heval_R] at ha
      have hb0 : Ideal.Quotient.mk p b = 0 := IsFractionRing.injective (R ⧸ p) Q (by simpa using ha)
      rw [Ideal.Quotient.eq_zero_iff_mem] at hb0
      exact Ideal.mem_map_of_mem _ hb0
    have hpF_eq_ker : pF = RingHom.ker ψF := by
      refine le_antisymm hpF_le_ker ?_
      intro a ha
      rw [RingHom.mem_ker] at ha
      obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq M3 a
      have hx0 : ψ_mv x = 0 := by
        have := congrArg
          (· * ψF (algebraMap (MvPolynomial (Fin 3) (Polynomial ℂ)) (MvPolynomial (Fin 3) F) s.1)) ha
        rw [zero_mul, ← map_mul] at this
        have hs_eq : IsLocalization.mk' (MvPolynomial (Fin 3) F) x s *
            algebraMap (MvPolynomial (Fin 3) (Polynomial ℂ)) (MvPolynomial (Fin 3) F) s.1 =
            algebraMap (MvPolynomial (Fin 3) (Polynomial ℂ)) (MvPolynomial (Fin 3) F) x :=
          IsLocalization.mk'_spec (MvPolynomial (Fin 3) F) x s
        rw [hs_eq, IsLocalization.lift_eq] at this
        exact this
      have hx_pmv : x ∈ p_mv := h_ker_eq ▸ hx0
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hx_pmv)
    let f_quot : (MvPolynomial (Fin 3) F ⧸ pF) →+* Q :=
      Ideal.Quotient.lift pF ψF fun a ha ↦ hpF_le_ker ha
    have hf_inj : Function.Injective f_quot := by
      rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
      intro z hz
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      have ha : ψF a = 0 := hz
      rw [Ideal.Quotient.eq_zero_iff_mem, hpF_eq_ker, RingHom.mem_ker]
      exact ha
    have hF_alg : ∀ z : MvPolynomial (Fin 3) F, IsAlgebraic F (ψF z) := by
      intro z
      induction z using MvPolynomial.induction_on with
      | C c =>
        rw [hψF_alg]
        change IsAlgebraic F (algebraMap F Q c)
        exact isAlgebraic_algebraMap c
      | add u v hu hv =>
        rw [map_add]
        exact hu.add hv
      | mul_X u j hu =>
        rw [map_mul]
        refine hu.mul ?_
        have hXj : ψF (X j) = algebraMap (R ⧸ p) Q (Ideal.Quotient.mk p (X (e3.symm j).1)) := by
          have hX_alg : (X j : MvPolynomial (Fin 3) F) =
              algebraMap (MvPolynomial (Fin 3) (Polynomial ℂ)) (MvPolynomial (Fin 3) F) (X j) := by
            rw [MvPolynomial.algebraMap_def, MvPolynomial.map_X]
          rw [hX_alg, IsLocalization.lift_eq]
          dsimp only [ψ_mv]
          exact MvPolynomial.eval₂Hom_X' _ _ j
        rw [hXj]
        exact halg_vars (e3.symm j).1
    have halg_quot : Algebra.IsAlgebraic F (MvPolynomial (Fin 3) F ⧸ pF) := by
      refine ⟨fun z ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨P_a, hPa_ne, hPa_ev⟩ := hF_alg a
      refine ⟨P_a, hPa_ne, ?_⟩
      apply hf_inj
      rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
      have hcomp_q : f_quot.comp (algebraMap F (MvPolynomial (Fin 3) F ⧸ pF)) = φF :=
        RingHom.ext fun c ↦ hψF_alg c
      change Polynomial.eval₂ (f_quot.comp (algebraMap F _)) (f_quot (Ideal.Quotient.mk pF a)) P_a = 0
      rw [hcomp_q]
      exact hPa_ev
    haveI hint_quot : Algebra.IsIntegral F (MvPolynomial (Fin 3) F ⧸ pF) :=
      Algebra.isAlgebraic_iff_isIntegral.mp halg_quot
    have hfield : IsField (MvPolynomial (Fin 3) F ⧸ pF) :=
      (Algebra.IsIntegral.isField_iff_isField
        (RingHom.injective (algebraMap F (MvPolynomial (Fin 3) F ⧸ pF)))).mp
        (Field.toIsField F)
    exact Ideal.Quotient.maximal_of_isField pF hfield
  have hht_pF : pF.height = 3 := isMaximal_height_mvPolynomial 3 F pF
  have hht_pmv : p_mv.height = pF.height :=
    (IsLocalization.height_map_of_disjoint (S := MvPolynomial (Fin 3) F) M3 p_mv hdisj).symm
  have hht_p : p.height = p_mv.height := (e_R.toRingEquiv.height_map p).symm
  rw [hht_p, hht_pmv, hht_pF]


noncomputable def homog {K : Type*} [CommRing K] (d : ℕ) (f : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 5) K :=
  ∑ m ∈ f.support, MvPolynomial.monomial
    (Finsupp.embDomain Fin.castSuccEmb m + Finsupp.single 4 (d - m.degree)) (f.coeff m)

lemma isHomogeneous_homog {K : Type*} [CommRing K] (d : ℕ) (f : MvPolynomial (Fin 4) K)
    (hf : f.totalDegree ≤ d) : (homog d f).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  apply MvPolynomial.isHomogeneous_monomial
  have hdeg_le : m.degree ≤ d := (MvPolynomial.le_totalDegree hm).trans hf
  rw [map_add, Finsupp.embDomain_eq_mapDomain, Finsupp.degree_mapDomain, Finsupp.degree_single]
  omega

lemma eval_one_homog {K : Type*} [CommRing K] (d : ℕ) (f : MvPolynomial (Fin 4) K) :
    MvPolynomial.eval₂ MvPolynomial.C (Fin.snoc MvPolynomial.X 1) (homog d f) = f := by
  rw [homog, MvPolynomial.eval₂_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
    Finsupp.prod_embDomain, Finsupp.prod_single_index (by simp)]
  have h4 : Fin.snoc (α := fun _ ↦ MvPolynomial (Fin 4) K) MvPolynomial.X 1 4 = 1 :=
    Fin.snoc_last _ _
  have hprod : m.prod (fun i e ↦ Fin.snoc (α := fun _ ↦ MvPolynomial (Fin 4) K) MvPolynomial.X 1
      (Fin.castSuccEmb i) ^ e) = m.prod (fun i e ↦ MvPolynomial.X i ^ e) := by
    refine Finsupp.prod_congr fun i _ ↦ ?_
    rw [Fin.castSuccEmb_apply, Fin.snoc_castSucc]
  rw [h4, one_pow, mul_one, hprod, MvPolynomial.monomial_eq]

lemma eval_zero_homog {K : Type*} [CommRing K] (d : ℕ) (f : MvPolynomial (Fin 4) K)
    (hf : f.totalDegree ≤ d) :
    MvPolynomial.eval₂ MvPolynomial.C (Fin.snoc MvPolynomial.X 0) (homog d f) =
      f.homogeneousComponent d := by
  rw [homog, MvPolynomial.eval₂_sum, f.homogeneousComponent_apply]
  trans ∑ m ∈ f.support, if m.degree = d then MvPolynomial.monomial m (f.coeff m) else 0
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
      Finsupp.prod_embDomain, Finsupp.prod_single_index (by simp)]
    have h4 : Fin.snoc (α := fun _ ↦ MvPolynomial (Fin 4) K) MvPolynomial.X 0 4 = 0 :=
      Fin.snoc_last _ _
    have hdeg_le : m.degree ≤ d := (MvPolynomial.le_totalDegree hm).trans hf
    by_cases hmd : m.degree = d
    · have hprod : m.prod (fun i e ↦ Fin.snoc (α := fun _ ↦ MvPolynomial (Fin 4) K) MvPolynomial.X 0
          (Fin.castSuccEmb i) ^ e) = m.prod (fun i e ↦ MvPolynomial.X i ^ e) := by
        refine Finsupp.prod_congr fun i _ ↦ ?_
        rw [Fin.castSuccEmb_apply, Fin.snoc_castSucc]
      rw [if_pos hmd, hmd, Nat.sub_self, pow_zero, mul_one, hprod, MvPolynomial.monomial_eq]
    · have hpos : 0 < d - m.degree := by omega
      simp [h4, zero_pow hpos.ne', hmd]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma bezout_finrank_le (P : Fin 4 → MvPolynomial (Fin 4) ℂ) (d : Fin 4 → ℕ)
    (hd_deg : ∀ j, (P j).totalDegree ≤ d j) (hd_pos : ∀ j, 1 ≤ d j) (c : Fin 4 → ℂ) :
    let F := RatFunc ℂ
    let F_poly : Fin 4 → MvPolynomial (Fin 4) (Polynomial ℂ) := fun j ↦
      MvPolynomial.map Polynomial.C (P j) +
        MvPolynomial.C Polynomial.X * (MvPolynomial.C (Polynomial.C (c j)) + (MvPolynomial.X j) ^ (d j))
    let F_rat : Fin 4 → MvPolynomial (Fin 4) F := fun j ↦
      MvPolynomial.map (algebraMap (Polynomial ℂ) F) (F_poly j)
    Module.Finite F (MvPolynomial (Fin 4) F ⧸ Ideal.span (Set.range F_rat)) ∧
      Module.finrank F (MvPolynomial (Fin 4) F ⧸ Ideal.span (Set.range F_rat)) ≤ ∏ j, d j := by
  intro F F_poly F_rat
  classical
  let sF : F := (algebraMap (Polynomial ℂ) F Polynomial.X)⁻¹
  have hsF_ne : sF ≠ 0 := inv_ne_zero (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))
  let G_rat : Fin 4 → MvPolynomial (Fin 4) F := fun j ↦ MvPolynomial.C sF * F_rat j
  have hspan_eq : Ideal.span (Set.range F_rat) = Ideal.span (Set.range G_rat) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have : F_rat j = MvPolynomial.C (sF⁻¹) * G_rat j := by
        simp [G_rat, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hsF_ne]
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  rw [hspan_eq]
  let φs : Polynomial ℂ →+* F := Polynomial.eval₂RingHom (algebraMap ℂ F) sF
  have hφs_ne : ∀ q : Polynomial ℂ, q.eval 0 ≠ 0 → φs q ≠ 0 := by
    intro q hq0 hzero
    have hq_ev : ∀ r : Polynomial ℂ, (algebraMap (Polynomial ℂ) F Polynomial.X) ^ r.natDegree * φs r =
        algebraMap (Polynomial ℂ) F (∑ i ∈ Finset.range (r.natDegree + 1),
          Polynomial.C (r.coeff i) * Polynomial.X ^ (r.natDegree - i)) := by
      intro r
      rw [map_sum]
      simp only [φs, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ r.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [map_mul, map_pow, sF]
      have hX_ne : algebraMap (Polynomial ℂ) F Polynomial.X ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero)
      rw [← mul_assoc, mul_comm ((algebraMap (Polynomial ℂ) F Polynomial.X) ^ r.natDegree), mul_assoc]
      congr 1
      rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hX_ne, ← zpow_natCast]
      congr 1
      rw [Nat.cast_sub hi_le]
      ring
    have hsum0 := hq_ev q
    rw [hzero, mul_zero] at hsum0
    have hpoly0 : ∑ i ∈ Finset.range (q.natDegree + 1),
        Polynomial.C (q.coeff i) * Polynomial.X ^ (q.natDegree - i) = 0 :=
      IsFractionRing.injective (Polynomial ℂ) F (by simpa using hsum0.symm)
    have hcoeff_top := congrArg (fun r : Polynomial ℂ ↦ r.coeff q.natDegree) hpoly0
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hcoeff_top
    have hsum_0 : ∑ i ∈ Finset.range (q.natDegree + 1),
        (if q.natDegree = q.natDegree - i then q.coeff i else 0) = q.coeff 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i hi hne
        have hi_lt := Finset.mem_range.mp hi
        have : q.natDegree ≠ q.natDegree - i := by omega
        simp [this]
      · simp
    rw [hsum_0] at hcoeff_top
    exact hq0 (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hcoeff_top)
  let mX : Ideal (Polynomial ℂ) := Ideal.span {Polynomial.X}
  haveI hmX_prime : mX.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  let Rs := Localization.AtPrime mX
  letI : CommRing Rs := inferInstance
  let φ_loc : Rs →+* F := IsLocalization.lift (M := mX.primeCompl) (S := Rs) (g := φs) fun ⟨q, hq⟩ ↦ by
    have hq0 : q.eval 0 ≠ 0 := fun h ↦ hq (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero])))
    exact (hφs_ne q hq0).isUnit
  let sRs : Rs := algebraMap (Polynomial ℂ) Rs Polynomial.X
  have hφ_loc_s : φ_loc sRs = sF := by
    simp [sRs, φ_loc, IsLocalization.lift_eq, φs]
  have hφ_loc_C : ∀ a : ℂ, φ_loc (algebraMap ℂ Rs a) = algebraMap ℂ F a := fun a ↦ by
    change φ_loc (algebraMap (Polynomial ℂ) Rs (Polynomial.C a)) = algebraMap ℂ F a
    rw [IsLocalization.lift_eq]
    simp [φs]
  let H_Rs : Fin 4 → MvPolynomial (Fin 4) Rs := fun j ↦
    MvPolynomial.C sRs * MvPolynomial.map (algebraMap ℂ Rs) ((P j).homogeneousComponent (d j)) +
      (MvPolynomial.X j) ^ (d j)
  let H_rat : Fin 4 → MvPolynomial (Fin 4) F := fun j ↦
    MvPolynomial.map φ_loc (H_Rs j)
  let B_mon : Finset (Fin 4 →₀ ℕ) :=
    (Fintype.piFinset fun j ↦ Finset.range (d j)).image (Finsupp.equivFunOnFinite.symm)
  have hB_card : B_mon.card = ∏ j, d j := by
    rw [Finset.card_image_of_injective _ Finsupp.equivFunOnFinite.symm.injective,
      Fintype.card_piFinset]
    simp
  have hB_mem : ∀ m : Fin 4 →₀ ℕ, m ∈ B_mon ↔ ∀ j, m j < d j := by
    intro m
    simp only [B_mon, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨?_, fun hm ↦ ⟨m, hm, Finsupp.equivFunOnFinite.symm_apply_apply m⟩⟩
    rintro ⟨f, hf, rfl⟩ j
    exact hf j
  have hG_rat_eq : ∀ j, G_rat j = MvPolynomial.C sF * MvPolynomial.map (algebraMap ℂ F) (P j) +
      MvPolynomial.C (algebraMap ℂ F (c j)) + (MvPolynomial.X j) ^ (d j) := by
    intro j
    simp only [G_rat, F_rat, F_poly, map_add, map_mul, MvPolynomial.map_map,
      MvPolynomial.map_C, MvPolynomial.map_X, map_pow]
    have hX_ne0 : algebraMap (Polynomial ℂ) F Polynomial.X ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero)
    have hs1 : sF * algebraMap (Polynomial ℂ) F Polynomial.X = 1 := inv_mul_cancel₀ hX_ne0
    have : (MvPolynomial.C sF : MvPolynomial (Fin 4) F) *
        MvPolynomial.C (algebraMap (Polynomial ℂ) F Polynomial.X) = 1 := by
      rw [← map_mul, hs1, map_one]
    have hcomp_CF : (algebraMap (Polynomial ℂ) F).comp Polynomial.C = algebraMap ℂ F :=
      (IsScalarTower.algebraMap_eq ℂ (Polynomial ℂ) F).symm
    have hCF_c : algebraMap (Polynomial ℂ) F (Polynomial.C (c j)) = algebraMap ℂ F (c j) :=
      (IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) F (c j)).symm
    calc C sF * (MvPolynomial.map ((algebraMap (Polynomial ℂ) F).comp Polynomial.C) (P j) +
          C (algebraMap (Polynomial ℂ) F Polynomial.X) *
            (C (algebraMap (Polynomial ℂ) F (Polynomial.C (c j))) + X j ^ d j))
        = C sF * MvPolynomial.map (algebraMap ℂ F) (P j) +
            (C sF * C (algebraMap (Polynomial ℂ) F Polynomial.X)) *
              (C (algebraMap ℂ F (c j)) + X j ^ d j) := by
            rw [hcomp_CF, hCF_c]; ring
      _ = C sF * MvPolynomial.map (algebraMap ℂ F) (P j) +
            C (algebraMap ℂ F (c j)) + X j ^ d j := by rw [this, one_mul]; ring
  have hdeg_G_rat : ∀ j, (G_rat j).totalDegree ≤ d j := by
    intro j
    rw [hG_rat_eq j]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans (hd_deg j)
      · simp
    · exact (MvPolynomial.totalDegree_X_pow j (d j)).le
  have hH_rat_eq : ∀ j, H_rat j = MvPolynomial.eval₂ C (Fin.snoc X 0) (homog (d j) (G_rat j)) := by
    intro j
    rw [eval_zero_homog (d j) (G_rat j) (hdeg_G_rat j), hG_rat_eq j, map_add, map_add]
    have hC0 : (MvPolynomial.C (algebraMap ℂ F (c j)) : MvPolynomial (Fin 4) F).homogeneousComponent (d j) = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero (d j) _ (by simp; exact hd_pos j)
    have hX_hom : ((MvPolynomial.X j : MvPolynomial (Fin 4) F) ^ (d j)).homogeneousComponent (d j) =
        (MvPolynomial.X j) ^ (d j) :=
      MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X_pow j (d j))
    have hP_hom : (MvPolynomial.C sF * MvPolynomial.map (algebraMap ℂ F) (P j)).homogeneousComponent (d j) =
        MvPolynomial.C sF * MvPolynomial.map (algebraMap ℂ F) ((P j).homogeneousComponent (d j)) := by
      rw [← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul, MvPolynomial.smul_eq_C_mul]
      congr 1
      ext m
      simp only [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_map]
      split_ifs <;> simp
    rw [hC0, add_zero, hX_hom, hP_hom]
    simp only [H_rat, H_Rs, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, map_pow,
      MvPolynomial.map_map, hφ_loc_s]
    have hcomp_loc : φ_loc.comp (algebraMap ℂ Rs) = algebraMap ℂ F :=
      RingHom.ext fun a ↦ (hφ_loc_C a : (φ_loc.comp (algebraMap ℂ Rs)) a = algebraMap ℂ F a)
    rw [hcomp_loc]
  have hH_Rs_hom : ∀ j, (H_Rs j).IsHomogeneous (d j) := fun j ↦ by
    refine MvPolynomial.IsHomogeneous.add ?_ (MvPolynomial.isHomogeneous_X_pow j (d j))
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) sRs).mul
      ((MvPolynomial.homogeneousComponent_isHomogeneous (d j) (P j)).map (algebraMap ℂ Rs))
  have hnak_H : ∀ (n : ℕ) (p : MvPolynomial (Fin 4) Rs), p.IsHomogeneous n →
      p ∈ (Ideal.span (Set.range H_Rs)).restrictScalars Rs ⊔
        Submodule.span Rs ((fun m ↦ MvPolynomial.monomial m (1 : Rs)) '' (B_mon : Set (Fin 4 →₀ ℕ))) := by
    intro n
    let Vn := MvPolynomial.homogeneousSubmodule (Fin 4) Rs n
    have hVn_fg : Vn.FG := MvPolynomial.homogeneousSubmodule_fg (Fin 4) Rs n
    let Target : Submodule Rs (MvPolynomial (Fin 4) Rs) :=
      (Ideal.span (Set.range H_Rs)).restrictScalars Rs ⊔
        Submodule.span Rs ((fun m ↦ MvPolynomial.monomial m (1 : Rs)) '' (B_mon : Set (Fin 4 →₀ ℕ)))
    have hVn_le : Vn ≤ Target ⊔ maximalIdeal Rs • Vn := by
      intro p hp
      rw [mem_homogeneousSubmodule] at hp
      have hp_sum : p = ∑ m ∈ p.support, p.coeff m • MvPolynomial.monomial m (1 : Rs) := by
        conv_lhs => rw [p.as_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hterm : ∀ m ∈ p.support, p.coeff m • MvPolynomial.monomial m (1 : Rs) ∈
          Target ⊔ (maximalIdeal Rs • Vn : Submodule Rs (MvPolynomial (Fin 4) Rs)) := by
        intro m hm
        have hm_deg : m.degree = n := by
          rw [Finsupp.degree_eq_weight_one]
          exact hp (MvPolynomial.mem_support_iff.mp hm)
        by_cases hmB : m ∈ B_mon
        · exact Submodule.mem_sup_left (Submodule.mem_sup_right
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hmB, rfl⟩)))
        · rw [hB_mem] at hmB
          push_neg at hmB
          obtain ⟨j, hj⟩ := hmB
          let m' : Fin 4 →₀ ℕ := m - Finsupp.single j (d j)
          have hm_eq : m = m' + Finsupp.single j (d j) := by
            ext i
            simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with hji
            · subst hji; omega
            · omega
          have hmon_eq : MvPolynomial.monomial m (1 : Rs) =
              MvPolynomial.monomial m' (1 : Rs) * (MvPolynomial.X j) ^ (d j) := by
            rw [hm_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
          have hdiff : MvPolynomial.monomial m (1 : Rs) -
              MvPolynomial.monomial m' (1 : Rs) * H_Rs j =
              -(MvPolynomial.C sRs * MvPolynomial.monomial m' (1 : Rs) *
                MvPolynomial.map (algebraMap ℂ Rs) ((P j).homogeneousComponent (d j))) := by
            rw [hmon_eq]
            simp only [H_Rs, mul_add]
            ring
          have hdeg_m' : m'.degree + d j = n := by
            have := congrArg Finsupp.degree hm_eq
            rw [map_add, Finsupp.degree_single, hm_deg] at this
            exact this.symm
          have h_in_maxVn : p.coeff m • (MvPolynomial.monomial m (1 : Rs) -
              MvPolynomial.monomial m' (1 : Rs) * H_Rs j) ∈ maximalIdeal Rs • Vn := by
            rw [hdiff, smul_neg, Submodule.neg_mem_iff]
            have hsRs_max : sRs ∈ maximalIdeal Rs := by
              rw [← Localization.AtPrime.map_eq_maximalIdeal]
              exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
            have hhom_mem : p.coeff m • (MvPolynomial.monomial m' (1 : Rs) *
                MvPolynomial.map (algebraMap ℂ Rs) ((P j).homogeneousComponent (d j))) ∈ Vn := by
              refine Vn.smul_mem (p.coeff m) ?_
              rw [mem_homogeneousSubmodule, ← hdeg_m']
              refine MvPolynomial.IsHomogeneous.mul ?_ ?_
              · exact MvPolynomial.isHomogeneous_monomial 1 rfl
              · exact (MvPolynomial.homogeneousComponent_isHomogeneous (d j) (P j)).map _
            have heq_smul : p.coeff m • (MvPolynomial.C sRs * MvPolynomial.monomial m' (1 : Rs) *
                MvPolynomial.map (algebraMap ℂ Rs) ((P j).homogeneousComponent (d j))) =
                sRs • (p.coeff m • (MvPolynomial.monomial m' (1 : Rs) *
                  MvPolynomial.map (algebraMap ℂ Rs) ((P j).homogeneousComponent (d j)))) := by
              rw [mul_assoc, ← MvPolynomial.smul_eq_C_mul, ← mul_smul, mul_comm, mul_smul]
            rw [heq_smul]
            exact Submodule.smul_mem_smul hsRs_max hhom_mem
          have h_in_T' : p.coeff m • (MvPolynomial.monomial m' (1 : Rs) * H_Rs j) ∈ Target :=
            Submodule.mem_sup_left (Submodule.smul_mem _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)))
          have heq_sum : p.coeff m • MvPolynomial.monomial m (1 : Rs) =
              p.coeff m • (MvPolynomial.monomial m' (1 : Rs) * H_Rs j) +
                p.coeff m • (MvPolynomial.monomial m (1 : Rs) -
                  MvPolynomial.monomial m' (1 : Rs) * H_Rs j) := by
            rw [← smul_add]
            congr 1
            ring
          rw [heq_sum]
          exact Submodule.add_mem_sup h_in_T' h_in_maxVn
      rw [hp_sum]
      exact Submodule.sum_mem _ hterm
    have hle : Vn ≤ Target :=
      Submodule.le_of_le_smul_of_le_jacobson_bot (R := Rs) (N := Target) (N' := Vn) hVn_fg
        (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal Rs) bot_ne_top).ge hVn_le
    exact fun p hp ↦ hle hp
  have hspan_H_rat : ∀ (n : ℕ) (p : MvPolynomial (Fin 4) F), p.IsHomogeneous n →
      p ∈ (Ideal.span (Set.range H_rat)).restrictScalars F ⊔
        Submodule.span F ((fun m ↦ MvPolynomial.monomial m (1 : F)) '' (B_mon : Set (Fin 4 →₀ ℕ))) := by
    intro n p hp
    have hp_sum : p = ∑ m ∈ p.support, p.coeff m • MvPolynomial.monomial m (1 : F) := by
      conv_lhs => rw [p.as_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hp_sum]
    refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
    have hm_deg : m.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (MvPolynomial.mem_support_iff.mp hm)
    have hmon_Rs := hnak_H n (MvPolynomial.monomial m (1 : Rs)) (MvPolynomial.isHomogeneous_monomial 1 hm_deg)
    rw [Submodule.mem_sup] at hmon_Rs
    rcases hmon_Rs with ⟨a, ha, b, hb, hab⟩
    have hmap_ab := congrArg (MvPolynomial.map φ_loc) hab
    rw [map_add, MvPolynomial.map_monomial, map_one] at hmap_ab
    rw [← hmap_ab]
    refine Submodule.add_mem_sup ?_ ?_
    · have ha_map : MvPolynomial.map φ_loc a ∈ Ideal.span (Set.range H_rat) := by
        have : Ideal.span (Set.range H_rat) = (Ideal.span (Set.range H_Rs)).map (MvPolynomial.map φ_loc) := by
          simp [Ideal.map_span, H_rat, ← Set.range_comp, Function.comp_def]
        rw [this]
        exact Ideal.mem_map_of_mem _ ha
      exact ha_map
    · clear hab hmap_ab ha a
      induction hb using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨m', hm', rfl⟩
        rw [MvPolynomial.map_monomial, map_one]
        exact Submodule.subset_span ⟨m', hm', rfl⟩
      | zero => simp
      | add x y _ _ ihx ihy =>
        rw [map_add]
        exact Submodule.add_mem _ ihx ihy
      | smul r x _ ihx =>
        have hsm : MvPolynomial.map φ_loc (r • x) = φ_loc r • MvPolynomial.map φ_loc x := by
          rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
            ← MvPolynomial.smul_eq_C_mul]
        rw [hsm]
        exact Submodule.smul_mem _ _ ihx
  let homog_G : Fin 4 → MvPolynomial (Fin 5) F := fun j ↦ homog (d j) (G_rat j)
  let I_hom : Ideal (MvPolynomial (Fin 5) F) := Ideal.span (Set.range homog_G)
  let B_hom : Set (MvPolynomial (Fin 5) F) :=
    (fun m ↦ MvPolynomial.monomial (Finsupp.embDomain Fin.castSuccEmb m) (1 : F)) ''
      (B_mon : Set (Fin 4 →₀ ℕ))
  let C4 : (Polynomial F) →+* MvPolynomial (Fin 5) F :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 4)
  letI : Algebra (Polynomial F) (MvPolynomial (Fin 5) F) := C4.toAlgebra
  let Target5 : Submodule (Polynomial F) (MvPolynomial (Fin 5) F) :=
    (I_hom.restrictScalars (Polynomial F)) ⊔ Submodule.span (Polynomial F) B_hom
  have h_X4_mul : ∀ q ∈ Target5, MvPolynomial.X 4 * q ∈ Target5 := by
    intro q hq
    have : MvPolynomial.X 4 * q = (Polynomial.X : Polynomial F) • q := by
      change MvPolynomial.X 4 * q = C4 Polynomial.X * q
      simp [C4]
    rw [this]
    exact Target5.smul_mem (Polynomial.X : Polynomial F) hq
  have hdiff_X4 : ∀ (m : ℕ) (q : MvPolynomial (Fin 5) F), q.IsHomogeneous m →
      ∃ r : MvPolynomial (Fin 5) F, (m = 0 → r = 0) ∧
        (1 ≤ m → r.IsHomogeneous (m - 1)) ∧
        q - MvPolynomial.rename Fin.castSucc
          (MvPolynomial.eval₂ MvPolynomial.C (Fin.snoc MvPolynomial.X 0) q) =
          MvPolynomial.X 4 * r := by
    intro m q hqm
    have hq_sum : q = ∑ d ∈ q.support, MvPolynomial.monomial d (q.coeff d) := q.as_sum
    have h_term : ∀ d ∈ q.support, ∃ rd : MvPolynomial (Fin 5) F,
        (m = 0 → rd = 0) ∧ (1 ≤ m → rd.IsHomogeneous (m - 1)) ∧
        MvPolynomial.monomial d (q.coeff d) - MvPolynomial.rename Fin.castSucc
          (MvPolynomial.eval₂ MvPolynomial.C (Fin.snoc MvPolynomial.X 0)
            (MvPolynomial.monomial d (q.coeff d))) = MvPolynomial.X 4 * rd := by
      intro d hd
      have hd_deg : d.degree = m := by
        rw [Finsupp.degree_eq_weight_one]
        exact hqm (MvPolynomial.mem_support_iff.mp hd)
      by_cases hd4 : d 4 = 0
      · refine ⟨0, fun _ ↦ rfl, fun _ ↦ MvPolynomial.isHomogeneous_zero (Fin 5) F (m - 1), ?_⟩
        rw [mul_zero, sub_eq_zero, MvPolynomial.eval₂_monomial]
        have hcs_inj : Function.Injective (Fin.castSucc : Fin 4 → Fin 5) :=
          Fin.castSuccEmb.injective
        let snoc0 : Fin 5 → MvPolynomial (Fin 4) F :=
          Fin.snoc (α := fun _ ↦ MvPolynomial (Fin 4) F) MvPolynomial.X 0
        have hprod : d.prod (fun i k ↦ snoc0 i ^ k) =
            MvPolynomial.monomial (d.comapDomain Fin.castSucc hcs_inj.injOn) 1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul]
          have hfin : d.prod (fun i k ↦ snoc0 i ^ k) = ∏ i : Fin 5, snoc0 i ^ (d i) := by
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
          have hfin2 : (d.comapDomain Fin.castSucc hcs_inj.injOn).prod
              (fun i k ↦ (MvPolynomial.X i : MvPolynomial (Fin 4) F) ^ k) =
              ∏ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) F) ^ (d (Fin.castSucc i)) := by
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [Finsupp.comapDomain_apply]
          rw [hfin, hfin2, Fin.prod_univ_castSucc]
          have hsnoc4 : snoc0 (Fin.last 4) = 0 := Fin.snoc_last _ _
          have hd_last : d (Fin.last 4) = 0 := hd4
          rw [hsnoc4, hd_last, pow_zero, mul_one]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [snoc0, Fin.snoc_castSucc]
        change MvPolynomial.monomial d (q.coeff d) =
          MvPolynomial.rename Fin.castSucc (MvPolynomial.C (q.coeff d) * d.prod fun i k ↦ snoc0 i ^ k)
        rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.rename_monomial]
        refine congrArg (fun e ↦ MvPolynomial.monomial e (q.coeff d)) (Finsupp.ext fun i ↦ ?_)
        induction i using Fin.lastCases with
        | last =>
          change d (Fin.last 4) =
            (Finsupp.mapDomain Fin.castSucc (d.comapDomain Fin.castSucc hcs_inj.injOn)) (Fin.last 4)
          have h4_zero : d (Fin.last 4) = 0 := hd4
          rw [h4_zero]
          symm
          apply Finsupp.mapDomain_notin_range
          rintro ⟨j, hj⟩
          exact Fin.castSucc_ne_last j hj
        | cast j =>
          change d (Fin.castSucc j) =
            (Finsupp.mapDomain Fin.castSucc (d.comapDomain Fin.castSucc hcs_inj.injOn)) (Fin.castSucc j)
          rw [Finsupp.mapDomain_apply hcs_inj, Finsupp.comapDomain_apply]
      · let d' : Fin 5 →₀ ℕ := d - Finsupp.single 4 1
        have hd_eq : d = d' + Finsupp.single 4 1 := by
          ext i
          simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hi
          · subst hi; omega
          · omega
        have hdeg_add : m = d'.degree + 1 := by
          have := congrArg Finsupp.degree hd_eq
          rw [map_add, Finsupp.degree_single, hd_deg] at this
          exact this
        have hm_pos : 1 ≤ m := by omega
        have hd'_deg : d'.degree = m - 1 := by omega
        refine ⟨MvPolynomial.monomial d' (q.coeff d), fun hm0 ↦ by omega,
          fun _ ↦ MvPolynomial.isHomogeneous_monomial _ hd'_deg, ?_⟩
        let snoc0 : Fin 5 → MvPolynomial (Fin 4) F :=
          Fin.snoc (α := fun _ ↦ MvPolynomial (Fin 4) F) MvPolynomial.X 0
        have heval0 : MvPolynomial.eval₂ MvPolynomial.C snoc0
            (MvPolynomial.monomial d (q.coeff d)) = 0 := by
          rw [MvPolynomial.eval₂_monomial]
          have h0 : snoc0 4 ^ (d 4) = 0 := by
            have h4 : snoc0 4 = 0 := Fin.snoc_last _ _
            rw [h4, zero_pow hd4]
          have hdvd : snoc0 4 ^ (d 4) ∣ d.prod (fun i k ↦ snoc0 i ^ k) := by
            rw [Finsupp.prod]
            exact Finset.dvd_prod_of_mem (fun i ↦ snoc0 i ^ d i) (Finsupp.mem_support_iff.mpr hd4)
          rw [h0] at hdvd
          have hprod0 : d.prod (fun i k ↦ snoc0 i ^ k) = 0 := eq_zero_of_zero_dvd hdvd
          rw [hprod0, mul_zero]
        change MvPolynomial.monomial d (q.coeff d) -
          MvPolynomial.rename Fin.castSucc (MvPolynomial.eval₂ MvPolynomial.C snoc0
            (MvPolynomial.monomial d (q.coeff d))) = _
        rw [heval0, map_zero, sub_zero, hd_eq, MvPolynomial.monomial_add_single, pow_one, mul_comm]
    choose rd hrd0 hrd_hom hrd_eq using fun d : q.support ↦ h_term d.1 d.2
    refine ⟨∑ d : q.support, rd d, fun hm0 ↦ ?_, fun hm1 ↦ ?_, ?_⟩
    · simp [fun d : q.support ↦ hrd0 d hm0]
    · exact MvPolynomial.IsHomogeneous.sum _ _ _ fun d _ ↦ hrd_hom d hm1
    · have hq_lhs : q - MvPolynomial.rename Fin.castSucc
          (MvPolynomial.eval₂ MvPolynomial.C (Fin.snoc MvPolynomial.X 0) q) =
          ∑ d ∈ q.support, (MvPolynomial.monomial d (q.coeff d) -
            MvPolynomial.rename Fin.castSucc
              (MvPolynomial.eval₂ MvPolynomial.C (Fin.snoc MvPolynomial.X 0)
                (MvPolynomial.monomial d (q.coeff d)))) := by
        conv_lhs => rw [hq_sum]
        rw [MvPolynomial.eval₂_sum, map_sum, Finset.sum_sub_distrib]
      rw [hq_lhs, Finset.mul_sum, ← Finset.sum_attach q.support]
      exact Finset.sum_congr rfl fun d _ ↦ hrd_eq d
  have h_graded_nak : ∀ (n : ℕ) (p : MvPolynomial (Fin 5) F), p.IsHomogeneous n → p ∈ Target5 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hp
      let p₀ : MvPolynomial (Fin 4) F := MvPolynomial.eval₂ MvPolynomial.C (Fin.snoc MvPolynomial.X 0) p
      have hp₀_hom : p₀.IsHomogeneous n := by
        let snoc0 : Fin 5 → MvPolynomial (Fin 4) F :=
          Fin.snoc (α := fun _ ↦ MvPolynomial (Fin 4) F) MvPolynomial.X 0
        have h1 : (MvPolynomial.eval₂ MvPolynomial.C snoc0 p).IsHomogeneous (1 * n) :=
          hp.eval₂ MvPolynomial.C snoc0 (fun r ↦ MvPolynomial.isHomogeneous_C _ r) fun i ↦ by
            induction i using Fin.lastCases with
            | last =>
              change (snoc0 (Fin.last 4)).IsHomogeneous 1
              rw [show snoc0 (Fin.last 4) = 0 from Fin.snoc_last _ _]
              exact MvPolynomial.isHomogeneous_zero (Fin 4) F 1
            | cast j =>
              change (snoc0 (Fin.castSucc j)).IsHomogeneous 1
              rw [show snoc0 (Fin.castSucc j) = MvPolynomial.X j from Fin.snoc_castSucc _ _ _]
              exact MvPolynomial.isHomogeneous_X _ _
        rwa [one_mul] at h1
      obtain ⟨r_p, hrp0, hrp_hom, hrp_eq⟩ := hdiff_X4 n p hp
      have hp_eq : p = MvPolynomial.rename Fin.castSucc p₀ + MvPolynomial.X 4 * r_p := by
        change p - MvPolynomial.rename Fin.castSucc p₀ = MvPolynomial.X 4 * r_p at hrp_eq
        rw [← hrp_eq, add_comm, sub_add_cancel]
      have hrp_in : MvPolynomial.X 4 * r_p ∈ Target5 := by
        by_cases hn0 : n = 0
        · rw [hrp0 hn0, mul_zero]; exact Target5.zero_mem
        · exact h_X4_mul r_p (ih (n - 1) (by omega) r_p (hrp_hom (Nat.pos_of_ne_zero hn0)))
      rw [hp_eq]
      refine Target5.add_mem ?_ hrp_in
      have hp₀_span := hspan_H_rat n p₀ hp₀_hom
      rw [Submodule.mem_sup] at hp₀_span
      rcases hp₀_span with ⟨a, ha, b, hb, hab⟩
      have hp₀_comp : p₀ = a.homogeneousComponent n + b.homogeneousComponent n := by
        have := congrArg (MvPolynomial.homogeneousComponent n) hab
        rw [map_add, MvPolynomial.homogeneousComponent_eq_self hp₀_hom] at this
        exact this.symm
      rw [hp₀_comp, map_add]
      refine Target5.add_mem ?_ ?_
      · have ha_mem : a ∈ Ideal.span (Set.range H_rat) := ha
        rw [Ideal.mem_span_range_iff_exists_fun] at ha_mem
        obtain ⟨c_a, hc_a⟩ := ha_mem
        have ha_sum : a.homogeneousComponent n =
            ∑ j : Fin 4, if d j ≤ n then (c_a j).homogeneousComponent (n - d j) * H_rat j else 0 := by
          have hhc := congrArg (MvPolynomial.homogeneousComponent n) hc_a
          rw [map_sum] at hhc
          rw [← hhc]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hHj_hom : (H_rat j).IsHomogeneous (d j) := (hH_Rs_hom j).map φ_loc
          by_cases hdj : d j ≤ n
          · rw [if_pos hdj]
            ext m
            by_cases hmd : m.degree = n
            · rw [MvPolynomial.coeff_homogeneousComponent, if_pos hmd]
              conv_lhs => rw [← (c_a j).sum_homogeneousComponent]
              rw [Finset.sum_mul, MvPolynomial.coeff_sum]
              have h_only : ∀ k ∈ Finset.range ((c_a j).totalDegree + 1),
                  ((c_a j).homogeneousComponent k * H_rat j).coeff m =
                    if k = n - d j then ((c_a j).homogeneousComponent (n - d j) * H_rat j).coeff m else 0 := by
                intro k _
                split_ifs with hkn
                · subst hkn; rfl
                · by_contra hne0
                  have hhom_k : ((c_a j).homogeneousComponent k * H_rat j).IsHomogeneous (k + d j) :=
                    (MvPolynomial.homogeneousComponent_isHomogeneous k _).mul hHj_hom
                  have hdeg_k : m.degree = k + d j := by
                    rw [Finsupp.degree_eq_weight_one]
                    exact hhom_k hne0
                  omega
              rw [Finset.sum_congr rfl h_only, Finset.sum_ite_eq']
              split_ifs with hk_mem
              · rfl
              · have h_lt : (c_a j).totalDegree < n - d j := by
                  rw [Finset.mem_range] at hk_mem
                  omega
                rw [MvPolynomial.homogeneousComponent_eq_zero (n - d j) (c_a j) h_lt,
                  zero_mul, MvPolynomial.coeff_zero]
            · rw [MvPolynomial.coeff_homogeneousComponent, if_neg hmd]
              symm
              by_contra hne0
              have hhom_n : ((c_a j).homogeneousComponent (n - d j) * H_rat j).IsHomogeneous n := by
                have := (MvPolynomial.homogeneousComponent_isHomogeneous (n - d j) (c_a j)).mul hHj_hom
                rwa [Nat.sub_add_cancel hdj] at this
              have hdeg_n : m.degree = n := by
                rw [Finsupp.degree_eq_weight_one]
                exact hhom_n hne0
              exact hmd hdeg_n
          · rw [if_neg hdj]
            ext m
            by_cases hmd : m.degree = n
            · rw [MvPolynomial.coeff_homogeneousComponent, if_pos hmd]
              conv_lhs => rw [← (c_a j).sum_homogeneousComponent]
              rw [Finset.sum_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero]
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              by_contra hne0
              have hhom_k := (MvPolynomial.homogeneousComponent_isHomogeneous k (c_a j)).mul hHj_hom
              have hdeg_k : m.degree = k + d j := by
                rw [Finsupp.degree_eq_weight_one]
                exact hhom_k hne0
              omega
            · rw [MvPolynomial.coeff_homogeneousComponent, if_neg hmd, MvPolynomial.coeff_zero]
        rw [ha_sum, map_sum]
        refine Target5.sum_mem fun j _ ↦ ?_
        split_ifs with hdj
        · rw [map_mul]
          have h_hom_Gj : (homog_G j).IsHomogeneous (d j) :=
            isHomogeneous_homog (d j) (G_rat j) (hdeg_G_rat j)
          obtain ⟨rj, _, hrj_hom, hrj_eq⟩ := hdiff_X4 (d j) (homog_G j) h_hom_Gj
          rw [← hH_rat_eq j] at hrj_eq
          have h_ren_Hj : MvPolynomial.rename Fin.castSucc (H_rat j) =
              homog_G j - MvPolynomial.X 4 * rj := by
            rw [← hrj_eq, sub_sub_cancel]
          rw [h_ren_Hj, mul_sub]
          refine Target5.sub_mem ?_ ?_
          · exact Submodule.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
          · have h_deg_prod : (MvPolynomial.rename Fin.castSucc ((c_a j).homogeneousComponent (n - d j)) * rj).IsHomogeneous
                ((n - d j) + (d j - 1)) := by
              refine MvPolynomial.IsHomogeneous.mul ?_ (hrj_hom (hd_pos j))
              exact (MvPolynomial.homogeneousComponent_isHomogeneous (n - d j) _).rename_isHomogeneous
            have h_lt_n : (n - d j) + (d j - 1) < n := by
              have := hd_pos j
              omega
            have h_in_T5 := ih _ h_lt_n _ h_deg_prod
            have h_reassoc : MvPolynomial.rename Fin.castSucc ((c_a j).homogeneousComponent (n - d j)) *
                (MvPolynomial.X 4 * rj) =
                MvPolynomial.X 4 * (MvPolynomial.rename Fin.castSucc ((c_a j).homogeneousComponent (n - d j)) * rj) := by
              ring
            rw [h_reassoc]
            exact h_X4_mul _ h_in_T5
        · simp
      · have hb_hom : b.homogeneousComponent n ∈
            Submodule.span F ((fun m ↦ MvPolynomial.monomial m (1 : F)) '' (B_mon : Set (Fin 4 →₀ ℕ))) := by
          clear hp_eq hrp_eq hab hp₀_comp hp₀_hom ha a p₀ hp p
          induction hb using Submodule.span_induction with
          | mem y hy =>
            rcases hy with ⟨m, hm, rfl⟩
            by_cases hmd : m.degree = n
            · rw [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_monomial 1 hmd)]
              exact Submodule.subset_span ⟨m, hm, rfl⟩
            · have : (MvPolynomial.monomial m (1 : F)).homogeneousComponent n = 0 := by
                ext m'
                rw [MvPolynomial.coeff_homogeneousComponent]
                split_ifs with hm'
                · rw [MvPolynomial.coeff_monomial]
                  split_ifs with heq
                  · subst heq; exact (hmd hm').elim
                  · simp
                · simp
              rw [this]
              exact Submodule.zero_mem _
          | zero => simp
          | add x y _ _ ihx ihy =>
            rw [map_add]
            exact Submodule.add_mem _ ihx ihy
          | smul r x _ ihx =>
            rw [LinearMap.map_smul]
            exact Submodule.smul_mem _ _ ihx
        generalize hb' : b.homogeneousComponent n = b' at hb_hom ⊢
        clear hb' hp_eq hrp_eq hab hp₀_comp hp₀_hom ha a hb b p₀ hp p
        induction hb_hom using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨m, hm, rfl⟩
          have h_emb : Finsupp.mapDomain Fin.castSucc m = Finsupp.embDomain Fin.castSuccEmb m :=
            (Finsupp.embDomain_eq_mapDomain Fin.castSuccEmb m).symm
          rw [MvPolynomial.rename_monomial, h_emb]
          exact Submodule.mem_sup_right (Submodule.subset_span ⟨m, hm, rfl⟩)
        | zero => simp
        | add x y _ _ ihx ihy =>
          rw [map_add]
          exact Target5.add_mem ihx ihy
        | smul r x _ ihx =>
          rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.rename_C]
          have : MvPolynomial.C r * MvPolynomial.rename Fin.castSucc x =
              Polynomial.C r • MvPolynomial.rename Fin.castSucc x := by
            change MvPolynomial.C r * _ = C4 (Polynomial.C r) * _
            simp [C4]
          rw [this]
          exact Target5.smul_mem _ ihx
  let ev1 : MvPolynomial (Fin 5) F →+* MvPolynomial (Fin 4) F :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Fin.snoc MvPolynomial.X 1)
  have hev1_Target5 : ∀ q ∈ Target5, ev1 q ∈ (Ideal.span (Set.range G_rat)).restrictScalars F ⊔
      Submodule.span F ((fun m ↦ MvPolynomial.monomial m (1 : F)) '' (B_mon : Set (Fin 4 →₀ ℕ))) := by
    intro q hq
    rw [Submodule.mem_sup] at hq
    rcases hq with ⟨a, ha, b, hb, hab⟩
    rw [← hab, map_add]
    refine Submodule.add_mem_sup ?_ ?_
    · have ha_ideal : a ∈ I_hom := ha
      rw [Ideal.mem_span_range_iff_exists_fun] at ha_ideal
      obtain ⟨ca, hca⟩ := ha_ideal
      rw [← hca, map_sum]
      refine Ideal.sum_mem _ fun j _ ↦ ?_
      rw [map_mul]
      change ev1 (ca j) * MvPolynomial.eval₂ MvPolynomial.C (Fin.snoc MvPolynomial.X 1)
        (homog (d j) (G_rat j)) ∈ _
      rw [eval_one_homog]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    · clear hab ha a q
      induction hb using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨m, hm, rfl⟩
        have hev_m : ev1 (MvPolynomial.monomial (Finsupp.embDomain Fin.castSuccEmb m) (1 : F)) =
            MvPolynomial.monomial m (1 : F) := by
          simp only [ev1, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, map_one,
            one_mul, Finsupp.prod_embDomain]
          rw [MvPolynomial.monomial_eq, map_one, one_mul]
          refine Finsupp.prod_congr fun i _ ↦ ?_
          rw [Fin.castSuccEmb_apply, Fin.snoc_castSucc]
        rw [hev_m]
        exact Submodule.subset_span ⟨m, hm, rfl⟩
      | zero => simp
      | add x y _ _ ihx ihy =>
        rw [map_add]
        exact Submodule.add_mem _ ihx ihy
      | smul r x _ ihx =>
        have hev_C4 : ev1 (C4 r) = MvPolynomial.C (r.eval 1) := by
          induction r using Polynomial.induction_on' with
          | add a b ha hb => rw [map_add, map_add, Polynomial.eval_add, map_add, ha, hb]
          | monomial n a =>
            simp [C4, ev1, Fin.snoc]
        change ev1 (C4 r * x) ∈ _
        rw [map_mul]
        rw [hev_C4, ← MvPolynomial.smul_eq_C_mul]
        exact Submodule.smul_mem _ _ ihx
  have hspan_all : Submodule.span F
      ((fun m ↦ Ideal.Quotient.mk (Ideal.span (Set.range G_rat)) (MvPolynomial.monomial m (1 : F))) ''
        (B_mon : Set (Fin 4 →₀ ℕ))) = ⊤ := by
    rw [eq_top_iff]
    intro z hz
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    clear hz
    have hp_ren : p = ev1 (MvPolynomial.rename Fin.castSucc p) := by
      induction p using MvPolynomial.induction_on with
      | C c => simp [ev1]
      | add a b ha hb => simp [map_add, ← ha, ← hb]
      | mul_X a i ha =>
        simp only [map_mul, MvPolynomial.rename_X, ev1, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Fin.snoc_castSucc] at ha ⊢
        rw [← ha]
    have hp5_sum : MvPolynomial.rename Fin.castSucc p =
        ∑ n ∈ Finset.range ((MvPolynomial.rename Fin.castSucc p).totalDegree + 1),
          (MvPolynomial.rename Fin.castSucc p).homogeneousComponent n :=
      (MvPolynomial.sum_homogeneousComponent _).symm
    have hp5_in : MvPolynomial.rename Fin.castSucc p ∈ Target5 := by
      rw [hp5_sum]
      exact Target5.sum_mem fun n _ ↦
        h_graded_nak n _ (MvPolynomial.homogeneousComponent_isHomogeneous n _)
    have hp_in := hev1_Target5 _ hp5_in
    rw [← hp_ren, Submodule.mem_sup] at hp_in
    rcases hp_in with ⟨a, ha, b, hb, hab⟩
    have hmk_eq : Ideal.Quotient.mk (Ideal.span (Set.range G_rat)) p =
        Ideal.Quotient.mk (Ideal.span (Set.range G_rat)) b := by
      rw [← hab, map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr ha, zero_add]
    rw [hmk_eq]
    clear hab hmk_eq hp5_in hp5_sum hp_ren ha a p
    induction hb using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨m, hm, rfl⟩
      exact Submodule.subset_span ⟨m, hm, rfl⟩
    | zero => simp
    | add x y _ _ ihx ihy =>
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
    | smul r x _ ihx =>
      rw [Algebra.smul_def, map_mul]
      change algebraMap F (MvPolynomial (Fin 4) F ⧸ Ideal.span (Set.range G_rat)) r *
        Ideal.Quotient.mk (Ideal.span (Set.range G_rat)) x ∈ _
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ ihx
  let B_img : Finset (MvPolynomial (Fin 4) F ⧸ Ideal.span (Set.range G_rat)) :=
    B_mon.image (fun m ↦
      Ideal.Quotient.mk (Ideal.span (Set.range G_rat)) (MvPolynomial.monomial m (1 : F)))
  have hspan_B_img : Submodule.span F
      (B_img : Set (MvPolynomial (Fin 4) F ⧸ Ideal.span (Set.range G_rat))) = ⊤ := by
    simpa only [B_img, Finset.coe_image] using hspan_all
  have hfinite : Module.Finite F (MvPolynomial (Fin 4) F ⧸ Ideal.span (Set.range G_rat)) :=
    Module.finite_def.mpr ⟨B_img, hspan_B_img⟩
  have hfin_le : Module.finrank F (MvPolynomial (Fin 4) F ⧸ Ideal.span (Set.range G_rat)) ≤
      ∏ j, d j := by
    have h1 : Module.finrank F (MvPolynomial (Fin 4) F ⧸ Ideal.span (Set.range G_rat)) ≤
        B_img.card := by
      rw [← finrank_top F (MvPolynomial (Fin 4) F ⧸ Ideal.span (Set.range G_rat)), ← hspan_B_img]
      exact (finrank_span_le_card
        (B_img : Set (MvPolynomial (Fin 4) F ⧸ Ideal.span (Set.range G_rat)))).trans (by simp)
    exact h1.trans (Finset.card_image_le.trans (le_of_eq hB_card))
  exact ⟨hfinite, hfin_le⟩


lemma exists_good_coeffs (P : Fin 4 → MvPolynomial (Fin 4) ℂ)
    (hdim : ∀ p ∈ (Ideal.span (Set.range P)).minimalPrimes,
      ringKrullDim (MvPolynomial (Fin 4) ℂ ⧸ p) = 1)
    (hred : ∀ p ∈ (Ideal.span (Set.range P)).minimalPrimes, ∀ _ : p.IsPrime,
      IsReduced (Localization.AtPrime p ⧸
        (Ideal.span (Set.range P)).map (algebraMap _ (Localization.AtPrime p))))
    (d : Fin 4 → ℕ) :
    ∃ c : Fin 4 → ℂ, ∀ p ∈ (Ideal.span (Set.range P)).minimalPrimes, ∀ [p.IsPrime],
      ∃ u : Fin 4 → Localization.AtPrime p,
        (∑ j, u j * algebraMap (MvPolynomial (Fin 4) ℂ) (Localization.AtPrime p) (P j) = 0) ∧
        (∑ j, u j * algebraMap (MvPolynomial (Fin 4) ℂ) (Localization.AtPrime p)
          (MvPolynomial.C (c j) + X j ^ d j)) ∉
          maximalIdeal (Localization.AtPrime p) := by
  let R := MvPolynomial (Fin 4) ℂ
  let I := Ideal.span (Set.range P)
  have hMin_fin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing R I
  letI : ∀ p : I.minimalPrimes, p.1.IsPrime := fun p ↦ p.2.1.1
  letI : ∀ p : hMin_fin.toFinset, p.1.IsPrime := fun p ↦ (hMin_fin.mem_toFinset.mp p.2).1.1
  have h_per_p : ∀ p : I.minimalPrimes, ∃ u : Fin 4 → Localization.AtPrime p.1,
      (∑ j, u j * algebraMap R (Localization.AtPrime p.1) (P j) = 0) ∧
      ∃ j₀ : Fin 4, u j₀ ∉ maximalIdeal (Localization.AtPrime p.1) := by
    intro ⟨p, hp⟩
    haveI hp_prime : p.IsPrime := hp.1.1
    let Sp := Localization.AtPrime p
    haveI : IsRegularLocalRing Sp := IsRegularRing.isRegularLocalRing_localization p
    have hp_ht : p.height = 3 := height_eq_three_of_ringKrullDim_quotient_eq_one p hp_prime (hdim p hp)
    have hSp_dim : ringKrullDim Sp = (3 : ℕ) := by
      rw [ringKrullDim_localization_atPrime_eq_height p, hp_ht]
      rfl
    have hcot_fin : Module.finrank (ResidueField Sp) (CotangentSpace Sp) = 3 := by
      rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
      have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := Sp)
      rw [hSp_dim] at h1
      exact Nat.cast_injective h1
    have hI_eq_max : I.map (algebraMap R Sp) = maximalIdeal Sp := by
      have hrad : (I.map (algebraMap R Sp)).radical = maximalIdeal Sp := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := Sp) p I hp
      have hred_p := (Ideal.isRadical_iff_quotient_reduced _).mpr (hred p hp hp_prime)
      rw [← hrad]
      exact hred_p.radical.symm
    have hP_mem_max : ∀ j, algebraMap R Sp (P j) ∈ maximalIdeal Sp := fun j ↦ by
      rw [← hI_eq_max]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)
    let v : Fin 4 → CotangentSpace Sp := fun j ↦
      (maximalIdeal Sp).toCotangent ⟨algebraMap R Sp (P j), hP_mem_max j⟩
    have hnot_lin : ¬ LinearIndependent (ResidueField Sp) v := by
      intro hli
      have h4 : Fintype.card (Fin 4) ≤ Module.finrank (ResidueField Sp) (CotangentSpace Sp) :=
        hli.fintype_card_le_finrank
      rw [Fintype.card_fin, hcot_fin] at h4
      omega
    rw [Fintype.not_linearIndependent_iff] at hnot_lin
    obtain ⟨α_bar, hsum_bar, j₀, hj₀_ne⟩ := hnot_lin
    choose α hα using fun j ↦ IsLocalRing.residue_surjective (α_bar j)
    have h_in_sq : ∑ j : Fin 4, α j * algebraMap R Sp (P j) ∈ maximalIdeal Sp ^ 2 := by
      change (↑(⟨∑ j, α j * algebraMap R Sp (P j),
        Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hP_mem_max j)⟩ : maximalIdeal Sp) : Sp) ∈
          maximalIdeal Sp ^ 2
      rw [← Ideal.toCotangent_eq_zero]
      have hsum_cot : (maximalIdeal Sp).toCotangent
          ⟨∑ j, α j * algebraMap R Sp (P j),
            Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hP_mem_max j)⟩ =
          ∑ j : Fin 4, α_bar j • v j := by
        have : (⟨∑ j, α j * algebraMap R Sp (P j),
            Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hP_mem_max j)⟩ : maximalIdeal Sp) =
            ∑ j : Fin 4, α j • ⟨algebraMap R Sp (P j), hP_mem_max j⟩ := by
          ext; simp [smul_eq_mul]
        rw [this, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [LinearMap.map_smul_of_tower, ← hα j]
        rfl
      rw [hsum_cot, hsum_bar]
    have h_sq_eq : maximalIdeal Sp ^ 2 = maximalIdeal Sp • I.map (algebraMap R Sp) := by
      rw [hI_eq_max, pow_two, smul_eq_mul]
    rw [h_sq_eq] at h_in_sq
    have h_exists_β : ∃ β : Fin 4 → maximalIdeal Sp,
        ∑ j : Fin 4, α j * algebraMap R Sp (P j) =
          ∑ j : Fin 4, (β j : Sp) * algebraMap R Sp (P j) := by
      have h_I_span : I.map (algebraMap R Sp) =
          Submodule.span Sp (Set.range fun j ↦ algebraMap R Sp (P j)) := by
        simp [I, Ideal.map_span, ← Set.range_comp, Function.comp_def]
      rw [h_I_span] at h_in_sq
      suffices hgen : ∀ z ∈ (maximalIdeal Sp • Submodule.span Sp (Set.range fun j ↦ algebraMap R Sp (P j))),
          ∃ β : Fin 4 → maximalIdeal Sp, z = ∑ j : Fin 4, (β j : Sp) * algebraMap R Sp (P j) from
        hgen _ h_in_sq
      intro z hz
      induction hz using Submodule.smul_induction_on' with
      | smul r hr x hx =>
        induction hx using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨j, rfl⟩
          classical
          refine ⟨fun i ↦ if i = j then ⟨r, hr⟩ else 0, ?_⟩
          rw [Finset.sum_eq_single j]
          · simp [smul_eq_mul]
          · intro i _ hij; simp [hij]
          · simp
        | zero => exact ⟨0, by simp⟩
        | add a b _ _ iha ihb =>
          obtain ⟨βa, ha⟩ := iha
          obtain ⟨βb, hb⟩ := ihb
          refine ⟨fun i ↦ βa i + βb i, ?_⟩
          have h1 : r • (a + b) = r • a + r • b := smul_add r a b
          rw [h1, ha, hb, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by simp [add_mul]
        | smul c a _ iha =>
          obtain ⟨βa, ha⟩ := iha
          refine ⟨fun j ↦ ⟨c * (βa j : Sp), Ideal.mul_mem_left _ _ (βa j).2⟩, ?_⟩
          rw [smul_comm, ha, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul, mul_assoc]
      | add a _ b _ iha ihb =>
        obtain ⟨βa, ha⟩ := iha
        obtain ⟨βb, hb⟩ := ihb
        refine ⟨fun i ↦ βa i + βb i, ?_⟩
        rw [ha, hb, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [add_mul]
    obtain ⟨β, hβ⟩ := h_exists_β
    refine ⟨fun j ↦ α j - (β j : Sp), ?_, j₀, ?_⟩
    · simp only [sub_mul, Finset.sum_sub_distrib]
      rw [hβ, sub_self]
    · intro hmem
      have hα_mem : α j₀ ∈ maximalIdeal Sp := by
        simpa using (maximalIdeal Sp).add_mem hmem (β j₀).2
      have hres0 : IsLocalRing.residue Sp (α j₀) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr hα_mem
      rw [hα j₀] at hres0
      exact hj₀_ne hres0
  choose u hu_sum hj₀ using h_per_p
  let bad_set : Set ℂ := ⋃ (p : hMin_fin.toFinset), {lam : ℂ |
    (∑ j : Fin 4, IsLocalRing.residue (Localization.AtPrime p.1)
        (u ⟨p.1, hMin_fin.mem_toFinset.mp p.2⟩ j) *
      IsLocalRing.residue (Localization.AtPrime p.1)
        (algebraMap R (Localization.AtPrime p.1) (MvPolynomial.C (lam ^ (j.1 + 1)) + X j ^ d j))) = 0}
  have hbad_fin : bad_set.Finite := by
    refine Set.finite_iUnion fun p ↦ ?_
    let p' : I.minimalPrimes := ⟨p.1, hMin_fin.mem_toFinset.mp p.2⟩
    let Sp := Localization.AtPrime p.1
    let K := ResidueField Sp
    let ιK : ℂ →+* K := (IsLocalRing.residue Sp).comp ((algebraMap R Sp).comp MvPolynomial.C)
    let f_p : Polynomial K :=
      Polynomial.C (∑ j : Fin 4, IsLocalRing.residue Sp (u p' j) *
        IsLocalRing.residue Sp (algebraMap R Sp (X j ^ d j))) +
      ∑ j : Fin 4, Polynomial.C (IsLocalRing.residue Sp (u p' j)) * Polynomial.X ^ (j.1 + 1)
    have hf_ne : f_p ≠ 0 := by
      intro h0
      obtain ⟨j₀, hj₀_not⟩ := hj₀ p'
      have hc : f_p.coeff (j₀.1 + 1) = 0 := by rw [h0, Polynomial.coeff_zero]
      simp only [f_p, Polynomial.coeff_add, Polynomial.coeff_C, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, zero_add, Polynomial.finset_sum_coeff,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hc
      have hsum_eq : ∑ j : Fin 4, (if j₀.1 + 1 = j.1 + 1 then IsLocalRing.residue Sp (u p' j) else 0) =
          IsLocalRing.residue Sp (u p' j₀) := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hne
          have hne' : j₀.1 + 1 ≠ j.1 + 1 := fun h ↦ hne (Fin.ext (by omega))
          rw [if_neg hne']
        · simp
      rw [hsum_eq, IsLocalRing.residue_eq_zero_iff] at hc
      exact hj₀_not hc
    have hsub : {lam : ℂ |
        (∑ j : Fin 4, IsLocalRing.residue Sp (u p' j) *
          IsLocalRing.residue Sp (algebraMap R Sp (MvPolynomial.C (lam ^ (j.1 + 1)) + X j ^ d j))) = 0} ⊆
        {lam : ℂ | f_p.IsRoot (ιK lam)} := by
      intro lam hlam
      change f_p.eval (ιK lam) = 0
      simp only [f_p, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finset_sum,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, map_pow]
      rw [← hlam]
      have h1 : ∀ j : Fin 4, IsLocalRing.residue Sp (algebraMap R Sp (MvPolynomial.C (lam ^ (j.1 + 1)) + X j ^ d j)) =
          (ιK lam) ^ (j.1 + 1) + IsLocalRing.residue Sp (algebraMap R Sp (X j ^ d j)) := fun j ↦ by
        simp only [ιK, RingHom.comp_apply, map_add, map_pow]
      simp_rw [h1, mul_add, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by simp only [map_pow, mul_comm]
    refine Set.Finite.subset ?_ hsub
    have hfin_roots : {z : K | f_p.IsRoot z}.Finite := by
      simpa [Polynomial.mem_roots hf_ne] using f_p.roots.finite_toSet
    exact hfin_roots.preimage ιK.injective.injOn
  haveI : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  obtain ⟨lam, hlam_not⟩ := Infinite.exists_notMem_finset hbad_fin.toFinset
  rw [Set.Finite.mem_toFinset] at hlam_not
  refine ⟨fun j ↦ lam ^ (j.1 + 1), fun p hp _ ↦ ?_⟩
  let p_fin : hMin_fin.toFinset := ⟨p, hMin_fin.mem_toFinset.mpr hp⟩
  refine ⟨u ⟨p, hp⟩, hu_sum ⟨p, hp⟩, ?_⟩
  intro hmem
  rw [← IsLocalRing.residue_eq_zero_iff] at hmem
  apply hlam_not
  exact Set.mem_iUnion.mpr ⟨p_fin, hmem⟩

private noncomputable def polyMvEquiv :
    Polynomial (MvPolynomial (Fin 4) ℂ) ≃+* MvPolynomial (Fin 4) (Polynomial ℂ) where
  toFun := Polynomial.eval₂RingHom (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X)
  invFun := MvPolynomial.eval₂Hom (Polynomial.mapRingHom MvPolynomial.C)
    (fun i ↦ Polynomial.C (MvPolynomial.X i))
  left_inv f := by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n a =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RingHom.coe_coe,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
      have ha : MvPolynomial.eval₂ (Polynomial.mapRingHom MvPolynomial.C)
          (fun i ↦ Polynomial.C (MvPolynomial.X i)) (MvPolynomial.map Polynomial.C a) =
          Polynomial.C a := by
        rw [MvPolynomial.eval₂_map]
        induction a using MvPolynomial.induction_on with
        | C c => simp
        | add x y hx hy => simp [map_add, hx, hy]
        | mul_X x i hx => simp [map_mul, hx]
      have hX : MvPolynomial.eval₂ (Polynomial.mapRingHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 4) ℂ))
          (fun i : Fin 4 ↦ Polynomial.C (MvPolynomial.X i))
          (MvPolynomial.C (Polynomial.X : Polynomial ℂ)) =
          Polynomial.X := by
        simp
      change MvPolynomial.eval₂ _ _ (MvPolynomial.map Polynomial.C a) *
          (MvPolynomial.eval₂ _ _ (MvPolynomial.C Polynomial.X)) ^ n = _
      rw [ha, hX]
  right_inv g := by
    induction g using MvPolynomial.induction_on with
    | C q =>
      induction q using Polynomial.induction_on' with
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
      | monomial n c =>
        simp [← Polynomial.C_mul_X_pow_eq_monomial]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | mul_X u i hu =>
      rw [map_mul, map_mul, hu]
      congr 1
      simp
  map_mul' _ _ := map_mul _ _ _
  map_add' _ _ := map_add _ _ _

lemma polyMvEquiv_C (p : MvPolynomial (Fin 4) ℂ) :
    polyMvEquiv (Polynomial.C p) = MvPolynomial.map Polynomial.C p := by
  simp [polyMvEquiv]

lemma polyMvEquiv_X :
    polyMvEquiv Polynomial.X = MvPolynomial.C Polynomial.X := by
  simp [polyMvEquiv]

lemma polyMvEquiv_symm_C (q : Polynomial ℂ) :
    polyMvEquiv.symm (MvPolynomial.C q) = q.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 4) ℂ) := by
  simp [polyMvEquiv, Polynomial.mapRingHom]

lemma mem_map_C_iff {S : Type*} [CommRing S] (I : Ideal S) (q : Polynomial S) :
    q ∈ I.map Polynomial.C ↔ ∀ k, q.coeff k ∈ I := by
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · induction hq using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨r, hr, rfl⟩
      intro k
      rw [Polynomial.coeff_C]
      split_ifs
      · exact hr
      · exact I.zero_mem
    | zero => intro k; simp
    | add x y _ _ ihx ihy => intro k; rw [Polynomial.coeff_add]; exact I.add_mem (ihx k) (ihy k)
    | smul r x _ ihx =>
      intro k
      rw [smul_eq_mul, Polynomial.coeff_mul]
      refine I.sum_mem fun p _ ↦ I.mul_mem_left _ (ihx p.2)
  · rw [q.as_sum_support_C_mul_X_pow]
    refine I.map Polynomial.C |>.sum_mem fun k _ ↦ ?_
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hq k))

lemma map_C_isPrime_and_height_le {S : Type*} [CommRing S] (I : Ideal S) (hI : I.IsPrime) :
    (I.map Polynomial.C).IsPrime ∧ I.height ≤ (I.map Polynomial.C).height := by
  have hmap_prime : ∀ (J : Ideal S), J.IsPrime → (J.map Polynomial.C).IsPrime := by
    intro J hJ
    have hker : RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk J)) = J.map Polynomial.C := by
      ext q
      rw [RingHom.mem_ker, mem_map_C_iff, Polynomial.ext_iff]
      simp [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem]
    rw [← hker]
    haveI : IsDomain (S ⧸ J) := Ideal.Quotient.isDomain J
    exact RingHom.ker_isPrime _
  refine ⟨hmap_prime I hI, ?_⟩
  let f : PrimeSpectrum S → PrimeSpectrum (Polynomial S) :=
    fun p ↦ ⟨p.asIdeal.map Polynomial.C, hmap_prime p.asIdeal p.isPrime⟩
  have hf_strict : StrictMono f := by
    intro p₁ p₂ hp
    refine lt_of_le_of_ne (Ideal.map_mono hp.le) fun heq ↦ hp.ne ?_
    ext x
    have hmem : ∀ (p : PrimeSpectrum S) (a : S), a ∈ p.asIdeal ↔ Polynomial.C a ∈ p.asIdeal.map Polynomial.C := by
      intro p a
      refine ⟨fun ha ↦ Ideal.mem_map_of_mem _ ha, fun ha ↦ ?_⟩
      have := (mem_map_C_iff p.asIdeal (Polynomial.C a)).mp ha 0
      simpa using this
    change x ∈ p₁.asIdeal ↔ x ∈ p₂.asIdeal
    have heq' : p₁.asIdeal.map Polynomial.C = p₂.asIdeal.map Polynomial.C := congrArg PrimeSpectrum.asIdeal heq
    rw [hmem p₁ x, heq', ← hmem p₂ x]
  have h1 : I.height = Order.height (⟨I, hI⟩ : PrimeSpectrum S) :=
    PrimeSpectrum.height_eq_orderHeight ⟨I, hI⟩
  have h2 : (I.map Polynomial.C).height = Order.height (f ⟨I, hI⟩) :=
    PrimeSpectrum.height_eq_orderHeight (f ⟨I, hI⟩)
  rw [h1, h2]
  exact Order.height_le_height_apply_of_strictMono f hf_strict ⟨I, hI⟩

lemma evalZeroKer_eq {S : Type*} [CommRing S] (m : Ideal S) :
    RingHom.ker ((Ideal.Quotient.mk m).comp (Polynomial.evalRingHom 0)) =
      m.map Polynomial.C ⊔ Ideal.span {Polynomial.X} := by
  ext g
  rw [RingHom.mem_ker]
  change Ideal.Quotient.mk m (g.eval 0) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hg_ev : g = Polynomial.C (g.eval 0) + Polynomial.X * g.divX := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, add_comm, Polynomial.X_mul_divX_add]
    rw [hg_ev]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hg))
      (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
  · rcases Submodule.mem_sup.mp hg with ⟨a, ha, b, hb, hab⟩
    rw [← hab, Polynomial.eval_add]
    have ha0 : a.eval 0 ∈ m := by
      rw [mem_map_C_iff] at ha
      simpa [Polynomial.coeff_zero_eq_eval_zero] using ha 0
    have hb0 : b.eval 0 = 0 := by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hb
      simp
    rw [hb0, add_zero]
    exact ha0

lemma not_mem_qmap_C
    (m : Ideal (MvPolynomial (Fin 4) ℂ)) (hm_ne_top : m ≠ ⊤)
    (Q : Ideal (Polynomial (MvPolynomial (Fin 4) ℂ))) (hQ : Q.IsPrime)
    (hQN : Q ≤ m.map Polynomial.C ⊔ Ideal.span {Polynomial.X})
    (hXQ : Polynomial.X ∉ Q) :
    ∀ (q : Polynomial ℂ), q ≠ 0 →
      q.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 4) ℂ) ∉ Q := by
  let R := MvPolynomial (Fin 4) ℂ
  have hN_ker := evalZeroKer_eq m
  have hbase : ∀ (q : Polynomial ℂ), q.eval 0 ≠ 0 → q.map (MvPolynomial.C : ℂ →+* R) ∉ Q := by
    intro q hq0 hmem
    have hmemN := hQN hmem
    rw [← hN_ker, RingHom.mem_ker] at hmemN
    change Ideal.Quotient.mk m ((q.map (MvPolynomial.C : ℂ →+* R)).eval 0) = 0 at hmemN
    rw [Ideal.Quotient.eq_zero_iff_mem] at hmemN
    have hev0 : (q.map (MvPolynomial.C : ℂ →+* R)).eval 0 = MvPolynomial.C (q.eval 0) := by
      simp only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    rw [hev0] at hmemN
    have h1 : (1 : R) ∈ m := by
      have hm := m.mul_mem_left (MvPolynomial.C (q.eval 0)⁻¹) hmemN
      rwa [← map_mul, inv_mul_cancel₀ hq0, map_one] at hm
    exact hm_ne_top ((Ideal.eq_top_iff_one m).mpr h1)
  have h_ind : ∀ (n : ℕ) (q : Polynomial ℂ), q.natDegree ≤ n → q ≠ 0 →
      q.map (MvPolynomial.C : ℂ →+* R) ∉ Q := by
    intro n
    induction n with
    | zero =>
      intro q hq_deg hq_ne hmem
      have hdeg0 : q.natDegree = 0 := Nat.le_zero.mp hq_deg
      have hq0 : q.eval 0 ≠ 0 := by
        intro h0
        rw [← Polynomial.coeff_zero_eq_eval_zero] at h0
        apply hq_ne
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero]
      exact hbase q hq0 hmem
    | succ n ih =>
      intro q hq_deg hq_ne hmem
      by_cases hq0 : q.eval 0 = 0
      · have hq_eq : q = Polynomial.X * q.divX := by
          have h := (Polynomial.X_mul_divX_add q).symm
          rwa [Polynomial.coeff_zero_eq_eval_zero, hq0, map_zero, add_zero] at h
        have hr_ne : q.divX ≠ 0 := by
          intro h0
          apply hq_ne
          rw [hq_eq, h0, mul_zero]
        have hr_deg : q.divX.natDegree ≤ n := by
          have hdeg := Polynomial.natDegree_X_mul hr_ne
          rw [← hq_eq] at hdeg
          omega
        rw [hq_eq, Polynomial.map_mul, Polynomial.map_X] at hmem
        rcases hQ.mem_or_mem hmem with hX | hr_mem
        · exact hXQ hX
        · exact ih q.divX hr_deg hr_ne hr_mem
      · exact hbase q hq0 hmem
  exact fun q hq_ne ↦ h_ind q.natDegree q le_rfl hq_ne

lemma height_ge_four_of_F_t_le (P : Fin 4 → MvPolynomial (Fin 4) ℂ)
    (hdim : ∀ p ∈ (Ideal.span (Set.range P)).minimalPrimes,
      ringKrullDim (MvPolynomial (Fin 4) ℂ ⧸ p) = 1)
    (d : Fin 4 → ℕ) (hd_deg : ∀ j, (P j).totalDegree ≤ d j) (hd_pos : ∀ j, 1 ≤ d j)
    (c : Fin 4 → ℂ)
    (m : Ideal (MvPolynomial (Fin 4) ℂ)) (hm_prime : m.IsPrime)
    (Q : Ideal (Polynomial (MvPolynomial (Fin 4) ℂ))) (hQ : Q.IsPrime)
    (hFtQ : Ideal.span (Set.range (fun j ↦ Polynomial.C (P j) +
      Polynomial.X * (Polynomial.C (MvPolynomial.C (c j)) + Polynomial.C (X j ^ d j)))) ≤ Q)
    (hQN : Q ≤ m.map Polynomial.C ⊔ Ideal.span {Polynomial.X}) :
    (4 : ℕ∞) ≤ Q.height := by
  let R := MvPolynomial (Fin 4) ℂ
  let I := Ideal.span (Set.range P)
  let F_t : Fin 4 → Polynomial R := fun j ↦
    Polynomial.C (P j) +
      Polynomial.X * (Polynomial.C (MvPolynomial.C (c j)) + Polynomial.C (X j ^ d j))
  by_cases hXQ : Polynomial.X ∈ Q
  · have hI_le_comap : I ≤ Q.comap Polynomial.C := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      change Polynomial.C (P j) ∈ Q
      have hFj := hFtQ (Ideal.subset_span ⟨j, rfl⟩)
      have hmul : Polynomial.X * (Polynomial.C (MvPolynomial.C (c j)) + Polynomial.C (X j ^ d j)) ∈ Q :=
        Q.mul_mem_right _ hXQ
      exact (Q.add_mem_iff_left hmul).mp hFj
    obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le hI_le_comap
    haveI hp_prime : p.IsPrime := hp_min.1.1
    have hp_ht : p.height = 3 := height_eq_three_of_ringKrullDim_quotient_eq_one p hp_prime (hdim p hp_min)
    obtain ⟨_, hp_ht_le⟩ := map_C_isPrime_and_height_le p hp_prime
    have hpC_le_Q : p.map Polynomial.C ≤ Q := Ideal.map_le_iff_le_comap.mpr hp_le
    have hX_not_pC : Polynomial.X ∉ p.map Polynomial.C := by
      intro hX
      have h1 : (1 : R) ∈ p := by simpa using (mem_map_C_iff p Polynomial.X).mp hX 1
      exact hp_prime.ne_top ((Ideal.eq_top_iff_one p).mpr h1)
    have hpC_lt_Q : p.map Polynomial.C < Q := lt_of_le_of_ne hpC_le_Q fun h ↦ hX_not_pC (h ▸ hXQ)
    have h3_le : (3 : ℕ∞) ≤ (p.map Polynomial.C).height := by
      rw [← hp_ht]
      exact hp_ht_le
    have h4_le := Ideal.height_add_one_le_of_lt_of_isPrime hpC_lt_Q
    exact le_trans (by norm_num) (le_trans (add_le_add h3_le le_rfl) h4_le)
  · let F := RatFunc ℂ
    let F_poly : Fin 4 → MvPolynomial (Fin 4) (Polynomial ℂ) := fun j ↦
      MvPolynomial.map Polynomial.C (P j) +
        MvPolynomial.C Polynomial.X * (MvPolynomial.C (Polynomial.C (c j)) + (MvPolynomial.X j) ^ (d j))
    let F_rat : Fin 4 → MvPolynomial (Fin 4) F := fun j ↦
      MvPolynomial.map (algebraMap (Polynomial ℂ) F) (F_poly j)
    let Q_mv : Ideal (MvPolynomial (Fin 4) (Polynomial ℂ)) := Q.map polyMvEquiv
    haveI hQ_mv_prime : Q_mv.IsPrime := Ideal.map_isPrime_of_equiv polyMvEquiv
    let M : Submonoid (MvPolynomial (Fin 4) (Polynomial ℂ)) :=
      (nonZeroDivisors (Polynomial ℂ)).map (MvPolynomial.C : Polynomial ℂ →+* MvPolynomial (Fin 4) (Polynomial ℂ))
    have hdisj : Disjoint (M : Set (MvPolynomial (Fin 4) (Polynomial ℂ))) (Q_mv : Set _) := by
      rw [Set.disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ hmem
      have hq_ne : q ≠ 0 := nonZeroDivisors.ne_zero hq
      have hmem' : polyMvEquiv.symm (MvPolynomial.C q) ∈ Q := by
        obtain ⟨y, hyQ, hy⟩ := (Ideal.mem_map_iff_of_surjective _ polyMvEquiv.surjective).mp hmem
        have : y = polyMvEquiv.symm (MvPolynomial.C q) := polyMvEquiv.injective (by simpa using hy)
        exact this ▸ hyQ
      rw [polyMvEquiv_symm_C] at hmem'
      exact not_mem_qmap_C m hm_prime.ne_top Q hQ hQN hXQ q hq_ne hmem'
    letI := MvPolynomial.algebraMvPolynomial (σ := Fin 4) (R := Polynomial ℂ) (S := F)
    haveI : IsLocalization M (MvPolynomial (Fin 4) F) :=
      MvPolynomial.isLocalization (nonZeroDivisors (Polynomial ℂ)) F
    let QF : Ideal (MvPolynomial (Fin 4) F) := Q_mv.map (algebraMap _ (MvPolynomial (Fin 4) F))
    haveI hQF_prime : QF.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint M (MvPolynomial (Fin 4) F) Q_mv hQ_mv_prime hdisj
    have hFrat_le_QF : Ideal.span (Set.range F_rat) ≤ QF := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have hFt_eq : polyMvEquiv (F_t j) = F_poly j := by
        simp [F_t, F_poly, polyMvEquiv_C, polyMvEquiv_X]
      have hmem_mv : F_poly j ∈ Q_mv := by
        rw [← hFt_eq]
        exact Ideal.mem_map_of_mem _ (hFtQ (Ideal.subset_span ⟨j, rfl⟩))
      have halg : algebraMap (MvPolynomial (Fin 4) (Polynomial ℂ)) (MvPolynomial (Fin 4) F) (F_poly j) =
          F_rat j := rfl
      rw [← halg]
      exact Ideal.mem_map_of_mem _ hmem_mv
    obtain ⟨hfin_Frat, _⟩ := bezout_finrank_le P d hd_deg hd_pos c
    haveI := hfin_Frat
    let qmap : (MvPolynomial (Fin 4) F ⧸ Ideal.span (Set.range F_rat)) →ₐ[F]
        (MvPolynomial (Fin 4) F ⧸ QF) :=
      Ideal.quotientMapₐ QF (AlgHom.id F (MvPolynomial (Fin 4) F)) hFrat_le_QF
    have hqmap_surj : Function.Surjective qmap := fun z ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩
    haveI : Module.Finite F (MvPolynomial (Fin 4) F ⧸ QF) :=
      Module.Finite.of_surjective qmap.toLinearMap hqmap_surj
    haveI : IsDomain (MvPolynomial (Fin 4) F ⧸ QF) := Ideal.Quotient.isDomain QF
    have hQF_field : IsField (MvPolynomial (Fin 4) F ⧸ QF) :=
      (Algebra.IsIntegral.isField_iff_isField (RingHom.injective (algebraMap F _))).mp
        (Field.toIsField F)
    haveI hQF_max : QF.IsMaximal := Ideal.Quotient.maximal_of_isField _ hQF_field
    have hht_QF : QF.height = 4 := isMaximal_height_mvPolynomial 4 F QF
    have hht_Qmv : Q_mv.height = QF.height :=
      (IsLocalization.height_map_of_disjoint (S := MvPolynomial (Fin 4) F) M Q_mv hdisj).symm
    have hht_Q : Q.height = Q_mv.height := (polyMvEquiv.height_map Q).symm
    rw [hht_Q, hht_Qmv, hht_QF]

private lemma exists_dominant_prime_contra (P : Fin 4 → MvPolynomial (Fin 4) ℂ)
    (hred : ∀ p ∈ (Ideal.span (Set.range P)).minimalPrimes, ∀ _ : p.IsPrime,
      IsReduced (Localization.AtPrime p ⧸
        (Ideal.span (Set.range P)).map (algebraMap _ (Localization.AtPrime p))))
    (d : Fin 4 → ℕ)
    (c : Fin 4 → ℂ)
    (hc : ∀ p ∈ (Ideal.span (Set.range P)).minimalPrimes, ∀ [p.IsPrime],
      ∃ u : Fin 4 → Localization.AtPrime p,
        (∑ j, u j * algebraMap (MvPolynomial (Fin 4) ℂ) (Localization.AtPrime p) (P j) = 0) ∧
        (∑ j, u j * algebraMap (MvPolynomial (Fin 4) ℂ) (Localization.AtPrime p)
          (MvPolynomial.C (c j) + X j ^ d j)) ∉
          maximalIdeal (Localization.AtPrime p))
    (m : Ideal (MvPolynomial (Fin 4) ℂ))
    (hm_ass : m ∈ associatedPrimes (MvPolynomial (Fin 4) ℂ)
      (MvPolynomial (Fin 4) ℂ ⧸ Ideal.span (Set.range P)))
    (hm_not_min : m ∉ (Ideal.span (Set.range P)).minimalPrimes)
    (hI_le_m : Ideal.span (Set.range P) ≤ m)
    (N : Ideal (Polynomial (MvPolynomial (Fin 4) ℂ))) [N.IsPrime]
    (hN_ker : RingHom.ker ((Ideal.Quotient.mk m).comp (Polynomial.evalRingHom 0)) = N)
    (S : Type) [CommRing S] [IsLocalRing S]
    [Algebra (Polynomial (MvPolynomial (Fin 4) ℂ)) S] [IsLocalization N.primeCompl S]
    (hass_IS : associatedPrimes S
      (S ⧸ (Ideal.span (Set.range (fun j ↦ Polynomial.C (P j) +
        Polynomial.X * (Polynomial.C (MvPolynomial.C (c j)) + Polynomial.C (X j ^ d j))))).map
          (algebraMap (Polynomial (MvPolynomial (Fin 4) ℂ)) S)) ⊆
      ((Ideal.span (Set.range (fun j ↦ Polynomial.C (P j) +
        Polynomial.X * (Polynomial.C (MvPolynomial.C (c j)) + Polynomial.C (X j ^ d j))))).map
          (algebraMap (Polynomial (MvPolynomial (Fin 4) ℂ)) S)).minimalPrimes)
    (h_all_X : ∀ (Q : Ideal (Polynomial (MvPolynomial (Fin 4) ℂ))), Q.IsPrime →
      Ideal.span (Set.range (fun j ↦ Polynomial.C (P j) +
        Polynomial.X * (Polynomial.C (MvPolynomial.C (c j)) + Polynomial.C (X j ^ d j)))) ≤ Q →
      Q ≤ N → Polynomial.X ∈ Q) : False := by
  let R := MvPolynomial (Fin 4) ℂ
  let I := Ideal.span (Set.range P)
  let F_t : Fin 4 → Polynomial R := fun j ↦
    Polynomial.C (P j) +
      Polynomial.X * (Polynomial.C (MvPolynomial.C (c j)) + Polynomial.C (X j ^ d j))
  let I_t := Ideal.span (Set.range F_t)
  let I_S : Ideal S := I_t.map (algebraMap (Polynomial R) S)
  haveI hm_prime : m.IsPrime := hm_ass.1
  let X_S : S := algebraMap (Polynomial R) S Polynomial.X
  have hXS_rad : X_S ∈ I_S.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P_S ⟨hle, hPS⟩
    let Q := P_S.comap (algebraMap (Polynomial R) S)
    have hQ_prime : Q.IsPrime := hPS.comap _
    have hIt_le_Q : I_t ≤ Q := Ideal.map_le_iff_le_comap.mp hle
    have hQN : Q ≤ N := by
      intro a ha
      by_contra haN
      obtain ⟨u, hu⟩ := IsLocalization.map_units S (⟨a, haN⟩ : N.primeCompl)
      have hm : (1 : S) ∈ P_S := by
        have h' : (↑u⁻¹ : S) * algebraMap (Polynomial R) S a ∈ P_S := P_S.mul_mem_left (↑u⁻¹ : S) ha
        rwa [← hu, Units.inv_mul] at h'
      exact hPS.ne_top ((Ideal.eq_top_iff_one P_S).mpr hm)
    obtain ⟨Q₀, hQ₀_min, hQ₀_le⟩ := Ideal.exists_minimalPrimes_le hIt_le_Q
    exact hQ₀_le (h_all_X Q₀ hQ₀_min.1.1 hQ₀_min.1.2 (hQ₀_le.trans hQN))
  have hIS_rad : I_S.radical ≤ I_S := by
    intro x hx_rad
    by_contra hx_not
    haveI : IsNoetherianRing S := IsLocalization.isNoetherianRing N.primeCompl S inferInstance
    have hmk_ne : Ideal.Quotient.mk I_S x ≠ 0 := by
      rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨P_S, hPS_ass, hle_PS⟩ :=
      exists_le_isAssociatedPrime_of_isNoetherianRing S (Ideal.Quotient.mk I_S x) hmk_ne
    have hPS_prime : P_S.IsPrime := hPS_ass.1
    have hPS_min : P_S ∈ I_S.minimalPrimes := hass_IS hPS_ass
    let Q := P_S.comap (algebraMap (Polynomial R) S)
    have hQ_prime : Q.IsPrime := hPS_prime.comap _
    have hIt_le_Q : I_t ≤ Q := Ideal.map_le_iff_le_comap.mp hPS_min.1.2
    have hQN : Q ≤ N := by
      intro a ha
      by_contra haN
      obtain ⟨u, hu⟩ := IsLocalization.map_units S (⟨a, haN⟩ : N.primeCompl)
      have hm : (1 : S) ∈ P_S := by
        have h' : (↑u⁻¹ : S) * algebraMap (Polynomial R) S a ∈ P_S := P_S.mul_mem_left (↑u⁻¹ : S) ha
        rwa [← hu, Units.inv_mul] at h'
      exact hPS_prime.ne_top ((Ideal.eq_top_iff_one _).mpr hm)
    obtain ⟨Q₀, hQ₀_min, hQ₀_le⟩ := Ideal.exists_minimalPrimes_le hIt_le_Q
    have hXQ : Polynomial.X ∈ Q := hQ₀_le (h_all_X Q₀ hQ₀_min.1.1 hQ₀_min.1.2 (hQ₀_le.trans hQN))
    have hI_le_comapQ : I ≤ Q.comap Polynomial.C := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      change Polynomial.C (P j) ∈ Q
      have hFj := hIt_le_Q (Ideal.subset_span ⟨j, rfl⟩)
      have hmul := Q.mul_mem_right (Polynomial.C (MvPolynomial.C (c j)) + Polynomial.C (X j ^ d j)) hXQ
      exact (Q.add_mem_iff_left hmul).mp hFj
    obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le hI_le_comapQ
    haveI hp_prime : p.IsPrime := hp_min.1.1
    let Qp : Ideal (Polynomial R) := p.map Polynomial.C ⊔ Ideal.span {Polynomial.X}
    have hQp_ker : RingHom.ker ((Ideal.Quotient.mk p).comp (Polynomial.evalRingHom 0)) = Qp :=
      evalZeroKer_eq p
    have hQp_prime : Qp.IsPrime := by
      rw [← hQp_ker]
      haveI : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
      exact RingHom.ker_isPrime _
    have hQp_le_Q : Qp ≤ Q := sup_le (Ideal.map_le_iff_le_comap.mpr hp_le)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hXQ))
    have hIt_le_Qp : I_t ≤ Qp := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (hp_min.1.2 (Ideal.subset_span ⟨j, rfl⟩))))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
    have hQp_disj : Disjoint (N.primeCompl : Set (Polynomial R)) (Qp : Set (Polynomial R)) :=
      Set.disjoint_left.mpr fun _ haN haQp ↦ haN ((hQp_le_Q.trans hQN) haQp)
    let Qp_S : Ideal S := Qp.map (algebraMap (Polynomial R) S)
    have hQpS_prime : Qp_S.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint N.primeCompl S Qp hQp_prime hQp_disj
    have hIS_le_QpS : I_S ≤ Qp_S := Ideal.map_mono hIt_le_Qp
    have hQpS_le_PS : Qp_S ≤ P_S := Ideal.map_le_iff_le_comap.mpr hQp_le_Q
    have hQpS_eq_PS : Qp_S = P_S := le_antisymm hQpS_le_PS (hPS_min.2 ⟨hQpS_prime, hIS_le_QpS⟩ hQpS_le_PS)
    have hQ_eq_Qp : Q = Qp := by
      apply le_antisymm _ hQp_le_Q
      intro a ha
      have haS : algebraMap (Polynomial R) S a ∈ Qp_S := hQpS_eq_PS.symm ▸ ha
      have hcm := IsLocalization.under_map_of_isPrime_disjoint N.primeCompl S hQp_prime hQp_disj
      rw [← hcm]
      exact haS
    obtain ⟨x₀, t₀, hx_eq⟩ := IsLocalization.exists_mk'_eq N.primeCompl x
    have hx_rad_k : ∃ k : ℕ, x ^ k ∈ I_S := hx_rad
    obtain ⟨k, hk⟩ := hx_rad_k
    let TQ := Localization.AtPrime Q
    letI : CommRing TQ := inferInstance
    have hN_le_Q : N.primeCompl ≤ Q.primeCompl := fun a ha hQ_mem ↦ ha (hQN hQ_mem)
    let fNQ : S →+* TQ := IsLocalization.map TQ (RingHom.id (Polynomial R)) (show N.primeCompl ≤ Q.primeCompl.comap (RingHom.id _) from hN_le_Q)
    let Rp := Localization.AtPrime p
    have hp_le_CQ : p.primeCompl ≤ (Q.primeCompl.comap Polynomial.C) := by
      intro a ha haQ
      change Polynomial.C a ∈ Q at haQ
      rw [hQ_eq_Qp, ← hQp_ker, RingHom.mem_ker] at haQ
      simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C] at haQ
      rw [Ideal.Quotient.eq_zero_iff_mem] at haQ
      exact ha haQ
    let C_loc : Rp →+* TQ := IsLocalization.map TQ Polynomial.C hp_le_CQ
    obtain ⟨u, hu0, hu_nmem⟩ := hc p hp_min
    let I_TQ : Ideal TQ := I_t.map (algebraMap (Polynomial R) TQ)
    have hX_TQ : algebraMap (Polynomial R) TQ Polynomial.X ∈ I_TQ := by
      let G_t : Fin 4 → Polynomial R := fun j ↦
        Polynomial.C (MvPolynomial.C (c j)) + Polynomial.C (X j ^ d j)
      have hsum_TQ : ∑ j, C_loc (u j) * algebraMap (Polynomial R) TQ (F_t j) =
          algebraMap (Polynomial R) TQ Polynomial.X *
            ∑ j, C_loc (u j) * C_loc (algebraMap R Rp (MvPolynomial.C (c j) + X j ^ d j)) := by
        have hC1 : ∀ j, algebraMap (Polynomial R) TQ (Polynomial.C (P j)) =
            C_loc (algebraMap R Rp (P j)) := fun j ↦ by
          change algebraMap (Polynomial R) TQ (Polynomial.C (P j)) =
            IsLocalization.map TQ Polynomial.C hp_le_CQ (algebraMap R Rp (P j))
          rw [IsLocalization.map_eq]
        have hC2 : ∀ j, algebraMap (Polynomial R) TQ (G_t j) =
            C_loc (algebraMap R Rp (MvPolynomial.C (c j) + X j ^ d j)) := fun j ↦ by
          have hG : G_t j = Polynomial.C (MvPolynomial.C (c j) + X j ^ d j) := by
            simp [G_t]
          rw [hG]
          change algebraMap (Polynomial R) TQ (Polynomial.C _) =
            IsLocalization.map TQ Polynomial.C hp_le_CQ (algebraMap R Rp _)
          rw [IsLocalization.map_eq]
        have h1 : ∑ j, C_loc (u j) * algebraMap (Polynomial R) TQ (F_t j) =
            ∑ j, C_loc (u j) * C_loc (algebraMap R Rp (P j)) +
              algebraMap (Polynomial R) TQ Polynomial.X *
                ∑ j, C_loc (u j) * C_loc (algebraMap R Rp (MvPolynomial.C (c j) + X j ^ d j)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hFt_j : F_t j = Polynomial.C (P j) + Polynomial.X * G_t j := rfl
          rw [hFt_j, map_add, map_mul, hC1 j, hC2 j]
          ring
        have h2 : ∑ j, C_loc (u j) * C_loc (algebraMap R Rp (P j)) = 0 := by
          have hmap : ∑ j, C_loc (u j) * C_loc (algebraMap R Rp (P j)) =
              C_loc (∑ j, u j * algebraMap R Rp (P j)) := by
            simp [map_sum, map_mul]
          rw [hmap, hu0, map_zero]
        rw [h1, h2, zero_add]
      have hv_unit : IsUnit (∑ j, C_loc (u j) *
          C_loc (algebraMap R Rp (MvPolynomial.C (c j) + X j ^ d j))) := by
        have hv_eq : ∑ j, C_loc (u j) * C_loc (algebraMap R Rp (MvPolynomial.C (c j) + X j ^ d j)) =
            C_loc (∑ j, u j * algebraMap R Rp (MvPolynomial.C (c j) + X j ^ d j)) := by
          simp [map_sum, map_mul]
        rw [hv_eq]
        exact ((notMem_maximalIdeal.mp hu_nmem)).map C_loc
      have hmem_prod : algebraMap (Polynomial R) TQ Polynomial.X *
          ∑ j, C_loc (u j) * C_loc (algebraMap R Rp (MvPolynomial.C (c j) + X j ^ d j)) ∈ I_TQ := by
        rw [← hsum_TQ]
        exact I_TQ.sum_mem fun j _ ↦ I_TQ.mul_mem_left _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩))
      obtain ⟨unit_v, hunit_v⟩ := hv_unit
      have hmul_u := I_TQ.mul_mem_right (↑unit_v⁻¹ : TQ) hmem_prod
      rwa [mul_assoc, ← hunit_v, Units.mul_inv, mul_one] at hmul_u
    let φ0 : TQ →+* Rp := IsLocalization.lift (M := Q.primeCompl) (S := TQ)
        (g := (algebraMap R Rp).comp (Polynomial.evalRingHom 0)) fun ⟨g, hg⟩ ↦ by
      have hg_eval : g.eval 0 ∉ p := by
        intro hmem
        apply hg
        change g ∈ Q
        rw [hQ_eq_Qp, ← hQp_ker, RingHom.mem_ker]
        change Ideal.Quotient.mk p (g.eval 0) = 0
        rwa [Ideal.Quotient.eq_zero_iff_mem]
      exact IsLocalization.map_units Rp (⟨g.eval 0, hg_eval⟩ : p.primeCompl)
    let I_Rp : Ideal Rp := I.map (algebraMap R Rp)
    let φ_bar : TQ →+* (Rp ⧸ I_Rp) := (Ideal.Quotient.mk I_Rp).comp φ0
    have hx₀_TQ : algebraMap (Polynomial R) TQ x₀ ∈ RingHom.ker φ_bar := by
      have hx_eq' : algebraMap (Polynomial R) S x₀ = x * algebraMap (Polynomial R) S t₀.1 := by
        rw [← hx_eq, IsLocalization.mk'_spec]
      have hx₀k_IS : (algebraMap (Polynomial R) S x₀) ^ k ∈ I_S := by
        rw [hx_eq', mul_pow]
        exact I_S.mul_mem_right _ hk
      have hx₀k_ITQ : (algebraMap (Polynomial R) TQ x₀) ^ k ∈ I_TQ := by
        have hf : (algebraMap (Polynomial R) TQ x₀) ^ k = fNQ ((algebraMap (Polynomial R) S x₀) ^ k) := by
          simp [fNQ, IsLocalization.map_eq, map_pow]
        rw [hf]
        have hIS_map : I_S.map fNQ ≤ I_TQ := by
          rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
          intro a ha
          change fNQ (algebraMap (Polynomial R) S a) ∈ I_TQ
          simp only [fNQ, IsLocalization.map_eq, RingHom.id_apply]
          exact Ideal.mem_map_of_mem _ ha
        exact hIS_map (Ideal.mem_map_of_mem fNQ hx₀k_IS)
      have hITQ_ker : I_TQ ≤ RingHom.ker φ_bar := by
        rw [Ideal.map_le_iff_le_comap]
        intro g hg
        rw [Ideal.mem_comap, RingHom.mem_ker]
        change Ideal.Quotient.mk I_Rp (φ0 (algebraMap (Polynomial R) TQ g)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        simp only [φ0, IsLocalization.lift_eq, RingHom.comp_apply, Polynomial.coe_evalRingHom]
        have hg_ev : g.eval 0 ∈ I := by
          induction hg using Submodule.span_induction with
          | mem y hy =>
            rcases hy with ⟨j, rfl⟩
            simpa [F_t] using Ideal.subset_span (Set.mem_range_self j)
          | zero => simp
          | add u v _ _ ihu ihv => rw [Polynomial.eval_add]; exact I.add_mem ihu ihv
          | smul r u _ ihu => rw [smul_eq_mul, Polynomial.eval_mul]; exact I.mul_mem_left _ ihu
        exact Ideal.mem_map_of_mem _ hg_ev
      have hpow0 : (φ_bar (algebraMap (Polynomial R) TQ x₀)) ^ k = 0 := by
        rw [← map_pow, ← RingHom.mem_ker]
        exact hITQ_ker hx₀k_ITQ
      haveI : IsReduced (Rp ⧸ I_Rp) := hred p hp_min hp_prime
      have hnil : IsNilpotent (φ_bar (algebraMap (Polynomial R) TQ x₀)) := ⟨k, hpow0⟩
      exact RingHom.mem_ker.mpr hnil.eq_zero
    have hx₀_ITQ : algebraMap (Polynomial R) TQ x₀ ∈ I_TQ := by
      have hx₀_ev : x₀ = Polynomial.C (x₀.eval 0) + Polynomial.X * x₀.divX := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, add_comm, Polynomial.X_mul_divX_add]
      rw [hx₀_ev, map_add, map_mul]
      refine I_TQ.add_mem ?_ (I_TQ.mul_mem_right _ hX_TQ)
      have hev0_IRp : algebraMap R Rp (x₀.eval 0) ∈ I_Rp := by
        have hker := RingHom.mem_ker.mp hx₀_TQ
        change Ideal.Quotient.mk I_Rp (φ0 (algebraMap (Polynomial R) TQ x₀)) = 0 at hker
        rw [Ideal.Quotient.eq_zero_iff_mem] at hker
        simpa [φ0, IsLocalization.lift_eq] using hker
      obtain ⟨w, hw_compl, hw_I⟩ :=
        (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl Rp I (x₀.eval 0)).mp hev0_IRp
      have hw_Q : Polynomial.C w ∉ Q := by
        intro hwQ
        rw [hQ_eq_Qp, ← hQp_ker, RingHom.mem_ker] at hwQ
        simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C] at hwQ
        rw [Ideal.Quotient.eq_zero_iff_mem] at hwQ
        exact hw_compl hwQ
      have hCw_unit : IsUnit (algebraMap (Polynomial R) TQ (Polynomial.C w)) :=
        IsLocalization.map_units TQ (⟨Polynomial.C w, hw_Q⟩ : Q.primeCompl)
      have hI_le_TQ : I ≤ (I_TQ.comap (algebraMap (Polynomial R) TQ)).comap Polynomial.C := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        change algebraMap (Polynomial R) TQ (Polynomial.C (P j)) ∈ I_TQ
        have hFj : algebraMap (Polynomial R) TQ (F_t j) ∈ I_TQ :=
          Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)
        have hmul : algebraMap (Polynomial R) TQ (Polynomial.X *
            (Polynomial.C (MvPolynomial.C (c j)) + Polynomial.C (X j ^ d j))) ∈ I_TQ := by
          rw [map_mul]
          exact I_TQ.mul_mem_right _ hX_TQ
        simpa [F_t, map_add] using Submodule.sub_mem I_TQ hFj hmul
      have hCw_I : algebraMap (Polynomial R) TQ (Polynomial.C (w * x₀.eval 0)) ∈ I_TQ :=
        hI_le_TQ hw_I
      obtain ⟨uw, huw⟩ := hCw_unit
      have hprod_eq : algebraMap (Polynomial R) TQ (Polynomial.C (x₀.eval 0)) =
          (↑uw⁻¹ : TQ) * algebraMap (Polynomial R) TQ (Polynomial.C (w * x₀.eval 0)) := by
        rw [map_mul, map_mul, ← mul_assoc, ← huw, Units.inv_mul, one_mul]
      rw [hprod_eq]
      exact I_TQ.mul_mem_left _ hCw_I
    obtain ⟨s, hsQ, hs_It⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl TQ I_t x₀).mp hx₀_ITQ
    have hst₀_PS : algebraMap (Polynomial R) S (s * t₀.1) ∈ P_S := by
      apply hle_PS
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      change Ideal.Quotient.mk I_S (algebraMap (Polynomial R) S (s * t₀.1) * x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hmul_eq : algebraMap (Polynomial R) S (s * t₀.1) * x =
          algebraMap (Polynomial R) S (s * x₀) := by
        have hx_eq' : x * algebraMap (Polynomial R) S t₀.1 = algebraMap (Polynomial R) S x₀ := by
          rw [← hx_eq, IsLocalization.mk'_spec]
        calc algebraMap (Polynomial R) S (s * t₀.1) * x
            = algebraMap (Polynomial R) S s * (x * algebraMap (Polynomial R) S t₀.1) := by
                rw [map_mul]; ring
          _ = algebraMap (Polynomial R) S s * algebraMap (Polynomial R) S x₀ := by rw [hx_eq']
          _ = algebraMap (Polynomial R) S (s * x₀) := by rw [map_mul]
      rw [hmul_eq]
      exact Ideal.mem_map_of_mem _ hs_It
    have hst₀_Q : s * t₀.1 ∈ Q := hst₀_PS
    exact Q.primeCompl.mul_mem hsQ (hN_le_Q t₀.2) hst₀_Q
  have hXS_in_IS : X_S ∈ I_S := hIS_rad hXS_rad
  have hIS_eq_N_base : I_S = (I.map Polynomial.C ⊔ Ideal.span {Polynomial.X}).map (algebraMap (Polynomial R) S) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.mem_map_of_mem _ (Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))))
    · rw [Ideal.map_le_iff_le_comap, sup_le_iff]
      refine ⟨?_, ?_⟩
      · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        change algebraMap (Polynomial R) S (Polynomial.C (P j)) ∈ I_S
        have hFj : algebraMap (Polynomial R) S (F_t j) ∈ I_S := Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)
        have hmul : algebraMap (Polynomial R) S (Polynomial.X *
            (Polynomial.C (MvPolynomial.C (c j)) + Polynomial.C (X j ^ d j))) ∈ I_S := by
          rw [map_mul]
          exact I_S.mul_mem_right _ hXS_in_IS
        simpa [F_t, map_add] using I_S.sub_mem hFj hmul
      · rw [Ideal.span_le]
        rintro _ rfl
        exact hXS_in_IS
  rcases isAssociatedPrime_iff.mp hm_ass with ⟨_, x_m, hx_m⟩
  obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective x_m
  have hm_colon : ∀ a : R, a ∈ m ↔ a * b₀ ∈ I := by
    intro a
    rw [hx_m, Submodule.mem_colon_singleton, Submodule.mem_bot]
    change Ideal.Quotient.mk I (a * b₀) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
  haveI : IsNoetherianRing S := IsLocalization.isNoetherianRing N.primeCompl S inferInstance
  have hmaxS_ass : maximalIdeal S ∈ associatedPrimes S (S ⧸ I_S) := by
    refine isAssociatedPrime_iff.mpr
      ⟨(maximalIdeal.isMaximal S).isPrime, Ideal.Quotient.mk I_S (algebraMap (Polynomial R) S (Polynomial.C b₀)), ?_⟩
    ext z
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq N.primeCompl z
    have hunit : IsUnit (IsLocalization.mk' S 1 t) := by
      refine isUnit_iff_exists_inv.mpr ⟨algebraMap (Polynomial R) S t, ?_⟩
      rw [← map_one (algebraMap (Polynomial R) S)]
      exact IsLocalization.mk'_spec S 1 t
    have hmem_max : IsLocalization.mk' S a t ∈ maximalIdeal S ↔ a ∈ N := by
      rw [IsLocalization.mk'_eq_mul_mk'_one, (maximalIdeal S).mul_unit_mem_iff_mem hunit]
      exact IsLocalization.AtPrime.to_map_mem_maximal_iff S N a
    have hmem_colon : (IsLocalization.mk' S a t) • Ideal.Quotient.mk I_S (algebraMap (Polynomial R) S (Polynomial.C b₀)) = 0 ↔
        a ∈ N := by
      change Ideal.Quotient.mk I_S (IsLocalization.mk' S a t * algebraMap (Polynomial R) S (Polynomial.C b₀)) = 0 ↔ a ∈ N
      rw [Ideal.Quotient.eq_zero_iff_mem, IsLocalization.mk'_eq_mul_mk'_one]
      have hmul_comm : algebraMap (Polynomial R) S a * IsLocalization.mk' S 1 t *
          algebraMap (Polynomial R) S (Polynomial.C b₀) =
          IsLocalization.mk' S 1 t * algebraMap (Polynomial R) S (a * Polynomial.C b₀) := by
        rw [map_mul]; ring
      rw [hmul_comm, I_S.unit_mul_mem_iff_mem hunit, hIS_eq_N_base,
        IsLocalization.algebraMap_mem_map_algebraMap_iff N.primeCompl S]
      refine ⟨fun ⟨w, hw, hw_mem⟩ ↦ ?_, fun haN ↦ ?_⟩
      · have heval : (w * (a * Polynomial.C b₀)).eval 0 ∈ I := by
          rcases Submodule.mem_sup.mp hw_mem with ⟨u, hu, v, hv, huv⟩
          rw [← huv, Polynomial.eval_add]
          have hu0 : u.eval 0 ∈ I := by
            rw [mem_map_C_iff] at hu
            simpa [Polynomial.coeff_zero_eq_eval_zero] using hu 0
          have hv0 : v.eval 0 = 0 := by
            obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hv
            simp
          rw [hv0, add_zero]
          exact hu0
        simp only [Polynomial.eval_mul, Polynomial.eval_C] at heval
        have hwa_m : w.eval 0 * a.eval 0 ∈ m := (hm_colon (w.eval 0 * a.eval 0)).mpr (by simpa [mul_assoc] using heval)
        have hw0_nm : w.eval 0 ∉ m := by
          intro hwm
          apply hw
          change w ∈ N
          rw [← hN_ker, RingHom.mem_ker]
          change Ideal.Quotient.mk m (w.eval 0) = 0
          rwa [Ideal.Quotient.eq_zero_iff_mem]
        have ha0_m : a.eval 0 ∈ m := (hm_prime.mem_or_mem hwa_m).resolve_left hw0_nm
        rw [← hN_ker, RingHom.mem_ker]
        change Ideal.Quotient.mk m (a.eval 0) = 0
        rwa [Ideal.Quotient.eq_zero_iff_mem]
      · refine ⟨1, N.primeCompl.one_mem, ?_⟩
        rw [one_mul]
        have ha0_m : a.eval 0 ∈ m := by
          have := hN_ker ▸ haN
          rw [RingHom.mem_ker] at this
          change Ideal.Quotient.mk m (a.eval 0) = 0 at this
          rwa [Ideal.Quotient.eq_zero_iff_mem] at this
        have hab0_I : a.eval 0 * b₀ ∈ I := (hm_colon (a.eval 0)).mp ha0_m
        have ha_ev : a = Polynomial.C (a.eval 0) + Polynomial.X * a.divX := by
          rw [← Polynomial.coeff_zero_eq_eval_zero, add_comm, Polynomial.X_mul_divX_add]
        rw [ha_ev, add_mul, mul_assoc]
        refine Ideal.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
        rw [← map_mul]
        exact Ideal.mem_map_of_mem _ hab0_I
    exact hmem_max.trans hmem_colon.symm
  have hmaxS_min : maximalIdeal S ∈ I_S.minimalPrimes := hass_IS hmaxS_ass
  obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le hI_le_m
  haveI hp_prime : p.IsPrime := hp_min.1.1
  have hp_lt_m : p < m := lt_of_le_of_ne hp_le (fun h ↦ hm_not_min (h ▸ hp_min))
  let Np : Ideal (Polynomial R) := p.map Polynomial.C ⊔ Ideal.span {Polynomial.X}
  have hNp_ker : RingHom.ker ((Ideal.Quotient.mk p).comp (Polynomial.evalRingHom 0)) = Np :=
    evalZeroKer_eq p
  have hNp_prime : Np.IsPrime := by
    rw [← hNp_ker]
    haveI : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
    exact RingHom.ker_isPrime _
  have hNp_le_N : Np ≤ N := by
    rw [← hNp_ker, ← hN_ker]
    intro g hg
    rw [RingHom.mem_ker, RingHom.comp_apply] at hg ⊢
    change Ideal.Quotient.mk m (g.eval 0) = 0
    change Ideal.Quotient.mk p (g.eval 0) = 0 at hg
    rw [Ideal.Quotient.eq_zero_iff_mem] at hg ⊢
    exact hp_le hg
  have hNp_lt_N : Np < N := by
    refine lt_of_le_of_ne hNp_le_N fun h ↦ hp_lt_m.not_ge ?_
    intro a ha
    have hCa : Polynomial.C a ∈ Np := by
      rw [h, ← hN_ker, RingHom.mem_ker]
      simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Ideal.Quotient.eq_zero_iff_mem]
      exact ha
    rw [← hNp_ker, RingHom.mem_ker] at hCa
    simpa only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Ideal.Quotient.eq_zero_iff_mem] using hCa
  have hNp_disj : Disjoint (N.primeCompl : Set (Polynomial R)) (Np : Set (Polynomial R)) :=
    Set.disjoint_left.mpr fun _ haN haNp ↦ haN (hNp_lt_N.le haNp)
  let Np_S : Ideal S := Np.map (algebraMap (Polynomial R) S)
  have hNpS_prime : Np_S.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint N.primeCompl S Np hNp_prime hNp_disj
  have hIS_le_NpS : I_S ≤ Np_S := by
    rw [hIS_eq_N_base]
    exact Ideal.map_mono (sup_le (le_sup_of_le_left (Ideal.map_mono hp_min.1.2)) le_sup_right)
  have hNpS_lt_max : Np_S < maximalIdeal S := by
    refine lt_of_le_of_ne ?_ fun h ↦ hNp_lt_N.ne ?_
    · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (R := Polynomial R) (Rₚ := S) (p := N)]
      exact Ideal.map_mono hNp_lt_N.le
    · have h1 := IsLocalization.under_map_of_isPrime_disjoint N.primeCompl S (I := Np) hNp_prime hNp_disj
      have h2 := IsLocalization.AtPrime.under_maximalIdeal S N
      rw [← h1]
      change Np_S.under (Polynomial R) = N
      rw [h, h2]
  exact hNpS_lt_max.not_ge (hmaxS_min.2 ⟨hNpS_prime, hIS_le_NpS⟩ hNpS_lt_max.le)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma exists_dominant_prime_above_embedded (P : Fin 4 → MvPolynomial (Fin 4) ℂ)
    (hdim : ∀ p ∈ (Ideal.span (Set.range P)).minimalPrimes,
      ringKrullDim (MvPolynomial (Fin 4) ℂ ⧸ p) = 1)
    (hred : ∀ p ∈ (Ideal.span (Set.range P)).minimalPrimes, ∀ _ : p.IsPrime,
      IsReduced (Localization.AtPrime p ⧸
        (Ideal.span (Set.range P)).map (algebraMap _ (Localization.AtPrime p))))
    (d : Fin 4 → ℕ) (hd_deg : ∀ j, (P j).totalDegree ≤ d j) (hd_pos : ∀ j, 1 ≤ d j)
    (c : Fin 4 → ℂ)
    (hc : ∀ p ∈ (Ideal.span (Set.range P)).minimalPrimes, ∀ [p.IsPrime],
      ∃ u : Fin 4 → Localization.AtPrime p,
        (∑ j, u j * algebraMap (MvPolynomial (Fin 4) ℂ) (Localization.AtPrime p) (P j) = 0) ∧
        (∑ j, u j * algebraMap (MvPolynomial (Fin 4) ℂ) (Localization.AtPrime p)
          (MvPolynomial.C (c j) + X j ^ d j)) ∉
          maximalIdeal (Localization.AtPrime p))
    (m : Ideal (MvPolynomial (Fin 4) ℂ))
    (hm_ass : m ∈ associatedPrimes (MvPolynomial (Fin 4) ℂ)
      (MvPolynomial (Fin 4) ℂ ⧸ Ideal.span (Set.range P)))
    (hm_not_min : m ∉ (Ideal.span (Set.range P)).minimalPrimes) :
    let R := MvPolynomial (Fin 4) ℂ
    let F_t : Fin 4 → Polynomial R := fun j ↦
      Polynomial.C (P j) +
        Polynomial.X * (Polynomial.C (MvPolynomial.C (c j)) + Polynomial.C (X j ^ d j))
    ∃ Q : Ideal (Polynomial R), Q.IsPrime ∧ Ideal.span (Set.range F_t) ≤ Q ∧
      Q ≤ m.map Polynomial.C ⊔ Ideal.span {Polynomial.X} ∧ Polynomial.X ∉ Q := by
  intro R F_t
  let I := Ideal.span (Set.range P)
  haveI hm_prime : m.IsPrime := hm_ass.1
  have hI_le_m : I ≤ m := by
    rcases isAssociatedPrime_iff.mp hm_ass with ⟨_, x, hx⟩
    intro a ha
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot]
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (a * b) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right b _ ha
  have hm_max : m.IsMaximal := by
    obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le hI_le_m
    have hp_lt : p < m := lt_of_le_of_ne hp_le (fun h ↦ hm_not_min (h ▸ hp_min))
    have hdim_p : ringKrullDim (R ⧸ p) = 1 := hdim p hp_min
    haveI : p.IsPrime := hp_min.1.1
    haveI : Ring.KrullDimLE 1 (R ⧸ p) := Ring.krullDimLE_iff.mpr (by rw [hdim_p]; exact le_rfl)
    haveI : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
    let m_bar : Ideal (R ⧸ p) := m.map (Ideal.Quotient.mk p)
    have hm_bar_prime : m_bar.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa [Ideal.mk_ker])
    have hm_bar_ne_bot : m_bar ≠ ⊥ := by
      intro hbot
      have : m ≤ p := by
        intro a ha
        have : Ideal.Quotient.mk p a ∈ m_bar := Ideal.mem_map_of_mem _ ha
        rw [hbot, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
        exact this
      exact hp_lt.not_ge this
    haveI hm_bar_max : m_bar.IsMaximal := hm_bar_prime.isMaximal_of_ne_bot hm_bar_ne_bot
    have hm_field : IsField (R ⧸ m) := by
      let e : R ⧸ m ≃+* (R ⧸ p) ⧸ m_bar :=
        (DoubleQuot.quotQuotEquivQuotOfLE hp_le).symm.trans
          (Ideal.quotEquivOfEq (by
            ext x
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
            simp [m_bar, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]))
      letI : Field ((R ⧸ p) ⧸ m_bar) := Ideal.Quotient.field m_bar
      exact e.toMulEquiv.isField (Field.toIsField _)
    exact Ideal.Quotient.maximal_of_isField _ hm_field
  let N : Ideal (Polynomial R) := m.map Polynomial.C ⊔ Ideal.span {Polynomial.X}
  have hN_ker : RingHom.ker ((Ideal.Quotient.mk m).comp (Polynomial.evalRingHom 0)) = N :=
    evalZeroKer_eq m
  have hN_max : N.IsMaximal := by
    have hsurj : Function.Surjective ((Ideal.Quotient.mk m).comp (Polynomial.evalRingHom 0)) :=
      Ideal.Quotient.mk_surjective.comp (fun r ↦ ⟨Polynomial.C r, by simp⟩)
    rw [← hN_ker]
    letI : Field (R ⧸ m) := Ideal.Quotient.field m
    exact RingHom.ker_isMaximal_of_surjective _ hsurj
  haveI : N.IsPrime := hN_max.isPrime
  let optEquiv : Option (Fin 4) ≃ Fin 5 :=
    { toFun := fun o ↦ Option.elim o 4 Fin.castSucc
      invFun := Fin.lastCases none some
      left_inv := fun o ↦ by fin_cases o <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  let e_Rt : Polynomial R ≃+* MvPolynomial (Fin 5) ℂ :=
    ((MvPolynomial.optionEquivLeft ℂ (Fin 4)).symm.trans
      (MvPolynomial.renameEquiv ℂ optEquiv)).toRingEquiv
  haveI : IsRegularRing (Polynomial R) := IsRegularRing.of_ringEquiv e_Rt.symm
  have hFt_le_N : Ideal.span (Set.range F_t) ≤ N := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    refine Ideal.add_mem _ ?_ ?_
    · exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (hI_le_m (Ideal.subset_span ⟨j, rfl⟩)))
    · exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  have h_ht_ge_4 : ∀ (Q : Ideal (Polynomial R)), Q.IsPrime →
      Ideal.span (Set.range F_t) ≤ Q → Q ≤ N → (4 : ℕ∞) ≤ Q.height :=
    fun Q hQ hFtQ hQN ↦ height_ge_four_of_F_t_le P hdim d hd_deg hd_pos c m hm_prime Q hQ hFtQ hQN
  by_contra h_all_X
  push_neg at h_all_X
  let SN := Localization.AtPrime N
  letI : CommRing SN := inferInstance
  let ISN : Ideal SN := (Ideal.span (Set.range F_t)).map (algebraMap (Polynomial R) SN)
  have hass_IS : associatedPrimes SN (SN ⧸ ISN) ⊆ ISN.minimalPrimes := by
    refine associatedPrimes_atPrime_subset_minimalPrimes F_t hFt_le_N fun P_S hPS hle ↦ ?_
    let Q := P_S.comap (algebraMap (Polynomial R) SN)
    have hQ_prime : Q.IsPrime := hPS.comap _
    have hIt_le_Q : Ideal.span (Set.range F_t) ≤ Q := Ideal.map_le_iff_le_comap.mp hle
    have hQN : Q ≤ N := by
      intro a ha
      by_contra haN
      obtain ⟨u, hu⟩ := IsLocalization.map_units SN (⟨a, haN⟩ : N.primeCompl)
      have hm : (1 : SN) ∈ P_S := by
        have h' : (↑u⁻¹ : SN) * algebraMap (Polynomial R) SN a ∈ P_S := P_S.mul_mem_left (↑u⁻¹ : SN) ha
        rwa [← hu, Units.inv_mul] at h'
      exact hPS.ne_top ((Ideal.eq_top_iff_one P_S).mpr hm)
    rw [← IsLocalization.height_under N.primeCompl P_S]
    exact h_ht_ge_4 Q hQ_prime hIt_le_Q hQN
  exact exists_dominant_prime_contra P hred d c hc m hm_ass hm_not_min hI_le_m
    N hN_ker SN hass_IS h_all_X


set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma valuationSubring_card_le_finrank
    (L : Type*) [Field L]
    [Algebra (Polynomial ℂ) L] [Algebra (RatFunc ℂ) L] [Algebra ℂ L]
    [IsScalarTower (Polynomial ℂ) (RatFunc ℂ) L]
    [IsScalarTower ℂ (Polynomial ℂ) L]
    [Module.Finite (RatFunc ℂ) L]
    (S_V : Finset (ValuationSubring L))
    (hsub : ∀ V ∈ S_V, ∀ q : Polynomial ℂ, algebraMap (Polynomial ℂ) L q ∈ V)
    (hX : ∀ V ∈ S_V, ∃ h : algebraMap (Polynomial ℂ) L Polynomial.X ∈ V,
      (⟨algebraMap (Polynomial ℂ) L Polynomial.X, h⟩ : V) ∈ maximalIdeal V) :
    S_V.card ≤ Module.finrank (RatFunc ℂ) L := by
  classical
  let A := Polynomial ℂ
  let F := RatFunc ℂ
  let C := integralClosure A L
  haveI : IsDedekindDomain A := inferInstance
  haveI : Module.IsTorsionFree A L := by
    have hinj : Function.Injective (algebraMap A L) := by
      rw [IsScalarTower.algebraMap_eq A F L]
      exact (RingHom.injective (algebraMap F L)).comp (IsFractionRing.injective A F)
    refine ⟨fun r hr x y hxy ↦ ?_⟩
    by_cases hr0 : r = 0
    · subst hr0
      exfalso
      exact one_ne_zero (hr.1 (by simp : (0 : A) * 1 = 0 * 0))
    · have hrm : algebraMap A L r ≠ 0 := fun h0 ↦ hr0 (hinj (by simpa using h0))
      dsimp only at hxy
      rw [Algebra.smul_def, Algebra.smul_def] at hxy
      exact mul_left_cancel₀ hrm hxy
  haveI : IsFractionRing C L := IsIntegralClosure.isFractionRing_of_finite_extension A F L C
  haveI : CharZero F := ⟨fun m n h ↦ by
    rw [← map_natCast (algebraMap A F), ← map_natCast (algebraMap A F)] at h
    exact Nat.cast_injective (IsFractionRing.injective A F h)⟩
  haveI : Algebra.IsSeparable F L := inferInstance
  haveI : IsDedekindDomain C := integralClosure.isDedekindDomain A F L
  haveI : Module.Free A C := IsIntegralClosure.module_free A F L C
  haveI : Module.Finite A C := IsIntegralClosure.finite A F L C
  have hCV_sub : ∀ V ∈ S_V, C.toSubring ≤ V.toSubring := by
    intro V hV c hc
    by_contra hcV
    have hinv_V : c⁻¹ ∈ V.toSubring := (V.mem_or_inv_mem c).resolve_left hcV
    have hinv_max : (⟨c⁻¹, hinv_V⟩ : V) ∈ maximalIdeal V := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨u, hu⟩
      have hc0 : c ≠ 0 := fun h0 ↦ hcV (h0 ▸ V.zero_mem)
      have hc_eq : c = ((u⁻¹ : Vˣ) : V).1 := by
        have h1 : (u : L) = c⁻¹ := congrArg Subtype.val hu
        have h2 : (u : L) * ((u⁻¹ : Vˣ) : V).1 = 1 :=
          congrArg Subtype.val (Units.mul_inv u)
        rw [h1] at h2
        exact (mul_left_cancel₀ (inv_ne_zero hc0) (h2.trans (inv_mul_cancel₀ hc0).symm)).symm
      exact hcV (hc_eq ▸ (u⁻¹ : Vˣ).1.2)
    have hint : IsIntegral A c := hc
    obtain ⟨p, hp_monic, hp_ev⟩ := hint
    let n := p.natDegree
    have hsum : ∑ i ∈ Finset.range (n + 1), algebraMap A L (p.coeff i) * c ^ i = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, n] using hp_ev
    have hmul := congrArg (· * (c⁻¹) ^ n) hsum
    rw [zero_mul, Finset.sum_mul] at hmul
    have hc0 : c ≠ 0 := fun h0 ↦ hcV (h0 ▸ V.zero_mem)
    have h1_mem : (1 : V) ∈ maximalIdeal V := by
      have hterm_n : algebraMap A L (p.coeff n) * c ^ n * (c⁻¹) ^ n = 1 := by
        have hpn : p.coeff n = 1 := hp_monic.leadingCoeff
        rw [hpn, map_one, one_mul, ← mul_pow, mul_inv_cancel₀ hc0, one_pow]
      have hsplit : ∑ i ∈ Finset.range (n + 1), algebraMap A L (p.coeff i) * c ^ i * (c⁻¹) ^ n =
          (∑ i ∈ Finset.range n, algebraMap A L (p.coeff i) * (c⁻¹) ^ (n - i)) + 1 := by
        rw [Finset.sum_range_succ, hterm_n]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < n := Finset.mem_range.mp hi
        have hpow : c ^ i * (c⁻¹) ^ n = (c⁻¹) ^ (n - i) := by
          have h1 : c ^ i * (c⁻¹) ^ n = c ^ ((i : ℤ) + -(n : ℤ)) := by
            rw [inv_pow, ← zpow_natCast c i, ← zpow_natCast c n, ← zpow_neg, ← zpow_add₀ hc0]
          have h2 : (c⁻¹) ^ (n - i) = c ^ (-((n - i : ℕ) : ℤ)) := by
            rw [inv_pow, ← zpow_natCast c (n - i), ← zpow_neg]
          rw [h1, h2]
          congr 1
          rw [Nat.cast_sub hi_lt.le]
          ring
        rw [mul_assoc, hpow]
      rw [hsplit] at hmul
      have h1_eq : (1 : L) = - ∑ i ∈ Finset.range n, algebraMap A L (p.coeff i) * (c⁻¹) ^ (n - i) :=
        eq_neg_of_add_eq_zero_right hmul
      have hsum_V : (∑ i ∈ Finset.range n,
          (⟨algebraMap A L (p.coeff i), hsub V hV (p.coeff i)⟩ : V) *
            (⟨c⁻¹, hinv_V⟩ : V) ^ (n - i)) ∈ maximalIdeal V := by
        refine (maximalIdeal V).sum_mem fun i hi ↦ ?_
        have hi_lt : i < n := Finset.mem_range.mp hi
        have hpow_max : (⟨c⁻¹, hinv_V⟩ : V) ^ (n - i) ∈ maximalIdeal V := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - i ≠ 0)
          rw [hm, pow_succ]
          exact (maximalIdeal V).mul_mem_left _ hinv_max
        exact (maximalIdeal V).mul_mem_left _ hpow_max
      have h1_eq_V : (1 : V) = - ∑ i ∈ Finset.range n,
          (⟨algebraMap A L (p.coeff i), hsub V hV (p.coeff i)⟩ : V) *
            (⟨c⁻¹, hinv_V⟩ : V) ^ (n - i) := by
        ext
        simpa using h1_eq
      rw [h1_eq_V]
      exact (maximalIdeal V).neg_mem hsum_V
    exact (maximalIdeal.isMaximal V).ne_top ((Ideal.eq_top_iff_one _).mpr h1_mem)
  let xC : C := algebraMap A C Polynomial.X
  have hxC_ne : xC ≠ 0 := by
    intro h0
    have h1 : algebraMap A L Polynomial.X = 0 := by
      have := congrArg Subtype.val h0
      simpa [xC] using this
    rw [IsScalarTower.algebraMap_eq A F L] at h1
    exact Polynomial.X_ne_zero (IsFractionRing.injective A F (RingHom.injective (algebraMap F L) (by simpa using h1)))
  let ιCV : ∀ V ∈ S_V, C →+* V := fun V hV ↦ Subring.inclusion (hCV_sub V hV)
  let P_of : ValuationSubring L → Ideal C := fun V ↦
    if hV : V ∈ S_V then (maximalIdeal V).comap (ιCV V hV) else ⊥
  have hP_prop : ∀ V ∈ S_V, (P_of V).IsMaximal ∧ xC ∈ P_of V := by
    intro V hV
    simp only [P_of, dif_pos hV]
    have hprime : ((maximalIdeal V).comap (ιCV V hV)).IsPrime := Ideal.IsPrime.comap _
    have hxC_mem : xC ∈ (maximalIdeal V).comap (ιCV V hV) := by
      obtain ⟨h_in, h_max⟩ := hX V hV
      exact h_max
    have hne_bot : (maximalIdeal V).comap (ιCV V hV) ≠ ⊥ :=
      fun hbot ↦ hxC_ne (by simpa [hbot] using hxC_mem)
    exact ⟨Ring.DimensionLEOne.maximalOfPrime hne_bot hprime, hxC_mem⟩
  have hV_inj : Set.InjOn P_of (S_V : Set (ValuationSubring L)) := by
    intro V₁ hV₁ V₂ hV₂ hPeq
    let P := P_of V₁
    have hP_max : P.IsMaximal := (hP_prop V₁ hV₁).1
    haveI hP_prime : P.IsPrime := hP_max.isPrime
    have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ by
      have hmem : xC ∈ (⊥ : Ideal C) := hbot ▸ (hP_prop V₁ hV₁).2
      exact hxC_ne ((Submodule.mem_bot C).mp hmem)
    let LP := Localization.AtPrime P
    letI : CommRing LP := inferInstance
    haveI : IsDiscreteValuationRing LP :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hP_ne_bot LP
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible LP
    have huL : ∀ y : P.primeCompl, IsUnit (algebraMap C L y) := fun ⟨s, hs⟩ ↦ by
      have hs0 : (s : L) ≠ 0 := by
        intro h0
        apply hs
        have : s = 0 := Subtype.ext h0
        rw [this]
        exact P.zero_mem
      exact hs0.isUnit
    let ιL : LP →+* L := IsLocalization.lift (M := P.primeCompl) (S := LP) (g := algebraMap C L) huL
    have h_mem_of_P : ∀ (V : ValuationSubring L) (hV : V ∈ S_V), P_of V = P →
        ∃ (φV : LP →+* V), (∀ x : LP, (φV x : L) = ιL x) ∧ IsLocalHom φV := by
      intro V hV hPV
      have hsub_unit : ∀ s : P.primeCompl, IsUnit (ιCV V hV s.1) := by
        rintro ⟨s, hs⟩
        rw [← notMem_maximalIdeal]
        intro hmem
        apply hs
        rw [← hPV]
        simp only [P_of, dif_pos hV]
        exact hmem
      let φV : LP →+* V := IsLocalization.lift (M := P.primeCompl) (S := LP)
        (g := ιCV V hV) hsub_unit
      have hcompat : ∀ x : LP, (φV x : L) = ιL x := by
        intro x
        obtain ⟨c, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl x
        have hs_ne : (s.1 : L) ≠ 0 := fun h0 ↦ s.2 ((Subtype.ext h0 : s.1 = 0) ▸ P.zero_mem)
        have h1 : φV (IsLocalization.mk' LP c s) * ιCV V hV s.1 = ιCV V hV c := by
          rw [← IsLocalization.lift_eq (M := P.primeCompl) (S := LP) (g := ιCV V hV) hsub_unit s.1,
            ← map_mul, IsLocalization.mk'_spec, IsLocalization.lift_eq]
        have h2 : ιL (IsLocalization.mk' LP c s) * (s.1 : L) = (c : L) := by
          change ιL (IsLocalization.mk' LP c s) * algebraMap C L s.1 = algebraMap C L c
          rw [← IsLocalization.lift_eq (M := P.primeCompl) (S := LP) (g := algebraMap C L) huL s.1,
            ← map_mul, IsLocalization.mk'_spec, IsLocalization.lift_eq]
        have h1' := congrArg Subtype.val h1
        change (φV (IsLocalization.mk' LP c s) : L) * (s.1 : L) = (c : L) at h1'
        exact mul_right_cancel₀ hs_ne (h1'.trans h2.symm)
      have hloc : IsLocalHom φV := by
        refine ⟨fun x hx ↦ ?_⟩
        obtain ⟨c, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl x
        have hc_nmem : c ∉ P := by
          intro hcP
          have hs_unit : IsUnit (ιCV V hV s.1) := hsub_unit s
          have hc_eq : ιCV V hV c = φV (IsLocalization.mk' LP c s) * ιCV V hV s.1 := by
            rw [← IsLocalization.lift_eq (M := P.primeCompl) (S := LP) (g := ιCV V hV) hsub_unit s.1,
              ← map_mul, IsLocalization.mk'_spec, IsLocalization.lift_eq]
          have hc_unit : IsUnit (ιCV V hV c) := hc_eq ▸ hx.mul hs_unit
          rw [← notMem_maximalIdeal] at hc_unit
          apply hc_unit
          rw [← hPV] at hcP
          simp only [P_of, dif_pos hV] at hcP
          exact hcP
        have hc_loc_unit : IsUnit (algebraMap C LP c) :=
          IsLocalization.map_units LP (⟨c, hc_nmem⟩ : P.primeCompl)
        have hs_loc_unit : IsUnit (IsLocalization.mk' LP 1 s) := by
          refine isUnit_iff_exists_inv.mpr ⟨algebraMap C LP s, ?_⟩
          rw [← map_one (algebraMap C LP)]
          exact IsLocalization.mk'_spec LP 1 s
        rw [IsLocalization.mk'_eq_mul_mk'_one]
        exact hc_loc_unit.mul hs_loc_unit
      exact ⟨φV, hcompat, hloc⟩
    obtain ⟨φV₁, hcompat₁, hloc₁⟩ := h_mem_of_P V₁ hV₁ rfl
    obtain ⟨φV₂, hcompat₂, hloc₂⟩ := h_mem_of_P V₂ hV₂ hPeq.symm
    have hV_sub_eq : ∀ (Va Vb : ValuationSubring L)
        (φa : LP →+* Va) (ha_c : ∀ x, (φa x : L) = ιL x) (ha_l : IsLocalHom φa)
        (φb : LP →+* Vb) (hb_c : ∀ x, (φb x : L) = ιL x) (hb_l : IsLocalHom φb),
        Va.toSubring ≤ Vb.toSubring := by
      intro Va Vb φa ha_c ha_l φb hb_c hb_l z hzVa
      obtain ⟨⟨c, d, hd_nz⟩, hz_eq⟩ := IsLocalization.surj (nonZeroDivisors C) z
      have hc0 : c = 0 ∨ c ≠ 0 := eq_or_ne c 0
      rcases hc0 with rfl | hc_ne
      · have hz0 : z = 0 := by
          have : z * (algebraMap C L d) = 0 := by simpa using hz_eq.symm
          exact (mul_eq_zero.mp this).resolve_right
            (fun h0 ↦ nonZeroDivisors.ne_zero hd_nz (Subtype.ext h0))
        rw [hz0]
        exact Vb.zero_mem
      · have hd_ne : d ≠ 0 := nonZeroDivisors.ne_zero hd_nz
        have hLP_inj : Function.Injective (algebraMap C LP) := by
          intro x y hxy
          have h0 : algebraMap C LP (x - y) = 0 := by rw [map_sub, hxy, sub_self]
          obtain ⟨⟨s, hs⟩, hsxy⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl LP _).mp h0
          have hs0 : s ≠ 0 := fun h ↦ hs (h ▸ P.zero_mem)
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsxy).resolve_left hs0)
        have hcd_LP : algebraMap C LP c ≠ 0 ∧ algebraMap C LP d ≠ 0 :=
          ⟨fun h0 ↦ hc_ne (hLP_inj (by simpa using h0)),
           fun h0 ↦ hd_ne (hLP_inj (by simpa using h0))⟩
        obtain ⟨k₁, u₁, hu₁⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hcd_LP.1 hϖ
        obtain ⟨k₂, u₂, hu₂⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hcd_LP.2 hϖ
        have hz_val : z = (c : L) / (d : L) := by
          apply eq_div_of_mul_eq (fun h0 ↦ hd_ne (Subtype.ext h0))
          exact hz_eq
        have hcL : (c : L) = ιL (u₁ : LP) * (ιL ϖ) ^ k₁ := by
          have := congrArg ιL hu₁
          simpa [ιL, IsLocalization.lift_eq, map_mul, map_pow] using this
        have hdL : (d : L) = ιL (u₂ : LP) * (ιL ϖ) ^ k₂ := by
          have := congrArg ιL hu₂
          simpa [ιL, IsLocalization.lift_eq, map_mul, map_pow] using this
        have hϖ_L_ne : ιL ϖ ≠ 0 := by
          intro h0
          have := h0
          have h_inj : Function.Injective ιL :=
            (injective_iff_map_eq_zero ιL).mpr fun y hy ↦ by
            obtain ⟨cy, sy, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl y
            have hcy0 : (cy : L) = 0 := by
              have h1 := congrArg (· * ιL (algebraMap C LP sy.1)) hy
              rw [zero_mul, ← map_mul, IsLocalization.mk'_spec] at h1
              simpa [ιL, IsLocalization.lift_eq] using h1
            have : cy = 0 := Subtype.ext hcy0
            simp [this]
          exact hϖ.ne_zero (h_inj (by simpa using h0))
        by_cases hk : k₂ ≤ k₁
        · let q : LP := (u₁ * u₂⁻¹ : LPˣ) * ϖ ^ (k₁ - k₂)
          have hzq : z = ιL q := by
            rw [hz_val, hcL, hdL]
            simp only [q, map_mul, map_pow, Units.val_mul]
            have hϖk : (ιL ϖ) ^ k₁ = (ιL ϖ) ^ (k₁ - k₂) * (ιL ϖ) ^ k₂ := by
              rw [← pow_add, Nat.sub_add_cancel hk]
            rw [hϖk]
            have hu₂_ne : ιL (u₂ : LP) ≠ 0 := (u₂.isUnit.map ιL).ne_zero
            have hd_ne' : ιL (u₂ : LP) * (ιL ϖ) ^ k₂ ≠ 0 := mul_ne_zero hu₂_ne (pow_ne_zero k₂ hϖ_L_ne)
            symm
            apply eq_div_of_mul_eq hd_ne'
            have hinv : ιL ((u₂⁻¹ : LPˣ) : LP) * ιL (u₂ : LP) = 1 := by
              rw [← map_mul, Units.inv_mul, map_one]
            calc ιL (u₁ : LP) * ιL ((u₂⁻¹ : LPˣ) : LP) * (ιL ϖ) ^ (k₁ - k₂) *
                  (ιL (u₂ : LP) * (ιL ϖ) ^ k₂)
                = ιL (u₁ : LP) * (ιL ((u₂⁻¹ : LPˣ) : LP) * ιL (u₂ : LP)) *
                    ((ιL ϖ) ^ (k₁ - k₂) * (ιL ϖ) ^ k₂) := by ring
              _ = ιL (u₁ : LP) * ((ιL ϖ) ^ (k₁ - k₂) * (ιL ϖ) ^ k₂) := by rw [hinv, mul_one]
          rw [hzq, ← hb_c q]
          exact (φb q).2
        · exfalso
          push_neg at hk
          let qinv : LP := (u₂ * u₁⁻¹ : LPˣ) * ϖ ^ (k₂ - k₁)
          have hz_inv : z⁻¹ = ιL qinv := by
            rw [hz_val, inv_div, hcL, hdL]
            simp only [qinv, map_mul, map_pow, Units.val_mul]
            have hϖk : (ιL ϖ) ^ k₂ = (ιL ϖ) ^ (k₂ - k₁) * (ιL ϖ) ^ k₁ := by
              rw [← pow_add, Nat.sub_add_cancel hk.le]
            rw [hϖk]
            have hu₁_ne : ιL (u₁ : LP) ≠ 0 := (u₁.isUnit.map ιL).ne_zero
            have hc_ne' : ιL (u₁ : LP) * (ιL ϖ) ^ k₁ ≠ 0 := mul_ne_zero hu₁_ne (pow_ne_zero k₁ hϖ_L_ne)
            symm
            apply eq_div_of_mul_eq hc_ne'
            have hinv : ιL ((u₁⁻¹ : LPˣ) : LP) * ιL (u₁ : LP) = 1 := by
              rw [← map_mul, Units.inv_mul, map_one]
            calc ιL (u₂ : LP) * ιL ((u₁⁻¹ : LPˣ) : LP) * (ιL ϖ) ^ (k₂ - k₁) *
                  (ιL (u₁ : LP) * (ιL ϖ) ^ k₁)
                = ιL (u₂ : LP) * (ιL ((u₁⁻¹ : LPˣ) : LP) * ιL (u₁ : LP)) *
                    ((ιL ϖ) ^ (k₂ - k₁) * (ιL ϖ) ^ k₁) := by ring
              _ = ιL (u₂ : LP) * ((ιL ϖ) ^ (k₂ - k₁) * (ιL ϖ) ^ k₁) := by rw [hinv, mul_one]
          have hqinv_max : qinv ∈ maximalIdeal LP := by
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
            intro hu
            have hϖ_mem : ϖ ∈ maximalIdeal LP := (IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit
            have hpow_mem : ϖ ^ (k₂ - k₁) ∈ maximalIdeal LP := by
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₂ - k₁ ≠ 0)
              rw [hm, pow_succ]
              exact (maximalIdeal LP).mul_mem_left _ hϖ_mem
            have : qinv ∈ maximalIdeal LP := (maximalIdeal LP).mul_mem_left _ hpow_mem
            exact (maximalIdeal.isMaximal LP).ne_top ((Ideal.eq_top_iff_one _).mpr
              (by simpa using (maximalIdeal LP).mul_mem_right (↑hu.unit⁻¹ : LP) this))
          have hφa_nonunit : ¬ IsUnit (φa qinv) := fun hunit ↦
            ((IsLocalRing.mem_maximalIdeal _).mp hqinv_max) (ha_l.map_nonunit qinv hunit)
          have h1_mem : (1 : Va) ∈ maximalIdeal Va := by
            have h1_eq : (1 : Va) = ⟨z, hzVa⟩ * φa qinv := by
              ext
              have hz_ne0 : z ≠ 0 := by
                intro hz0
                apply hc_ne
                rw [hz0, zero_mul] at hz_eq
                exact Subtype.ext hz_eq.symm
              simp [ha_c qinv, ← hz_inv, mul_inv_cancel₀ hz_ne0]
            rw [h1_eq]
            exact (maximalIdeal Va).mul_mem_left _ ((IsLocalRing.mem_maximalIdeal _).mpr hφa_nonunit)
          exact (maximalIdeal.isMaximal Va).ne_top ((Ideal.eq_top_iff_one _).mpr h1_mem)
    exact ValuationSubring.ext V₁ V₂ fun x ↦
      ⟨fun hx ↦ hV_sub_eq V₁ V₂ φV₁ hcompat₁ hloc₁ φV₂ hcompat₂ hloc₂ hx,
       fun hx ↦ hV_sub_eq V₂ V₁ φV₂ hcompat₂ hloc₂ φV₁ hcompat₁ hloc₁ hx⟩
  let P_Set := S_V.image P_of
  have hSV_card : S_V.card ≤ P_Set.card := Finset.card_le_card_of_injOn P_of
    (fun V hV ↦ Finset.mem_image_of_mem P_of hV) hV_inj
  have hP_Set_prop : ∀ P ∈ P_Set, P.IsMaximal ∧ xC ∈ P := by
    intro P hP
    rw [Finset.mem_image] at hP
    rcases hP with ⟨V, hV, rfl⟩
    exact hP_prop V hV
  let I_xC : Ideal C := Ideal.span {xC}
  let ι := (P_Set : Set (Ideal C))
  have hcop : Pairwise fun p₁ p₂ : ι ↦ IsCoprime p₁.1 p₂.1 := by
    intro p₁ p₂ hne
    haveI := (hP_Set_prop p₁.1 p₁.2).1
    haveI := (hP_Set_prop p₂.1 p₂.2).1
    exact Ideal.isCoprime_of_isMaximal (Subtype.coe_ne_coe.mpr hne)
  have hI_le_inf : I_xC ≤ ⨅ p : ι, p.1 := by
    rw [le_iInf_iff]
    intro p
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (hP_Set_prop p.1 p.2).2
  let b := Module.Free.chooseBasis A C
  let ι_b := Module.Free.ChooseBasisIndex A C
  have hcard_b : Fintype.card ι_b = Module.finrank F L :=
    (Module.finrank_eq_card_chooseBasisIndex A C).symm.trans (IsIntegralClosure.rank A F L C)
  have hspan_C : Submodule.span ℂ
      (Set.range fun i : ι_b ↦ Ideal.Quotient.mk I_xC (b i)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hc_sum : c = ∑ i : ι_b, (b.repr c i) • b i := (b.sum_repr c).symm
    have hterm : ∀ i : ι_b, Ideal.Quotient.mk I_xC ((b.repr c i) • b i) =
        ((b.repr c i).eval 0) • Ideal.Quotient.mk I_xC (b i) := by
      intro i
      let q := b.repr c i
      have hq_ev : q = Polynomial.C (q.eval 0) + Polynomial.X * q.divX := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, add_comm, Polynomial.X_mul_divX_add]
      change Ideal.Quotient.mk I_xC (q • b i) = _
      conv_lhs => rw [hq_ev, add_smul, map_add]
      have hzero : Ideal.Quotient.mk I_xC ((Polynomial.X * q.divX) • b i) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, Algebra.smul_def, map_mul, mul_assoc]
        exact I_xC.mul_mem_right _ (Ideal.subset_span rfl)
      rw [hzero, add_zero]
      have hC_smul : (Polynomial.C (q.eval 0)) • b i = (q.eval 0) • b i := by
        rw [← algebraMap_smul A (q.eval 0) (b i)]
        rfl
      rw [hC_smul]
      exact (Ideal.Quotient.mkₐ ℂ I_xC).toLinearMap.map_smul (q.eval 0) (b i)
    rw [hc_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [hterm i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  haveI hfin_C : Module.Finite ℂ (C ⧸ I_xC) := by
    refine Module.finite_def.mpr ⟨Finset.univ.image (fun i : ι_b ↦ Ideal.Quotient.mk I_xC (b i)), ?_⟩
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hspan_C
  have hfinrank_C : Module.finrank ℂ (C ⧸ I_xC) ≤ Module.finrank F L := by
    rw [← finrank_top ℂ (C ⧸ I_xC), ← hspan_C]
    exact (finrank_range_le_card _).trans hcard_b.le
  let q_inf : (C ⧸ I_xC) →ₐ[ℂ] (C ⧸ ⨅ p : ι, p.1) :=
    Ideal.quotientMapₐ (⨅ p : ι, p.1) (AlgHom.id ℂ C) hI_le_inf
  have hq_inf_surj : Function.Surjective q_inf := fun z ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  let e_crt : (C ⧸ ⨅ p : ι, p.1) ≃ₐ[ℂ] Π p : ι, C ⧸ p.1 :=
    { toRingEquiv := Ideal.quotientInfRingEquivPiQuotient (fun p : ι ↦ p.1) hcop
      commutes' := fun _ ↦ rfl }
  let f_surj : (C ⧸ I_xC) →ₗ[ℂ] Π p : ι, C ⧸ p.1 := e_crt.toLinearEquiv.toLinearMap.comp q_inf.toLinearMap
  have hf_surj : Function.Surjective f_surj := e_crt.surjective.comp hq_inf_surj
  haveI : ∀ p : ι, Module.Finite ℂ (C ⧸ p.1) := by
    intro p
    let π_p : (Π q : ι, C ⧸ q.1) →ₗ[ℂ] (C ⧸ p.1) := LinearMap.proj p
    haveI : Module.Finite ℂ (Π q : ι, C ⧸ q.1) := Module.Finite.of_surjective f_surj hf_surj
    exact Module.Finite.of_surjective π_p (Function.surjective_eval p)
  have hcard_le_sum : P_Set.card ≤ ∑ p : ι, Module.finrank ℂ (C ⧸ p.1) := by
    have h1 : P_Set.card = ∑ _p : ι, 1 := by simp [ι]
    rw [h1]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    haveI : Nontrivial (C ⧸ p.1) := Ideal.Quotient.nontrivial_iff.mpr (hP_Set_prop p.1 p.2).1.ne_top
    exact Module.finrank_pos.nat_succ_le
  have hsum_eq : ∑ p : ι, Module.finrank ℂ (C ⧸ p.1) = Module.finrank ℂ (Π p : ι, C ⧸ p.1) :=
    (Module.finrank_pi_fintype ℂ).symm
  have hfinrank_le : Module.finrank ℂ (Π p : ι, C ⧸ p.1) ≤ Module.finrank ℂ (C ⧸ I_xC) :=
    f_surj.finrank_le_finrank_of_surjective hf_surj
  exact hSV_card.trans (hcard_le_sum.trans (hsum_eq ▸ hfinrank_le.trans hfinrank_C))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma main_solution (P : Fin 4 → MvPolynomial (Fin 4) ℂ)
    (hdim : ∀ p ∈ (Ideal.span (Set.range P)).minimalPrimes,
      ringKrullDim (MvPolynomial (Fin 4) ℂ ⧸ p) = 1)
    (hred : ∀ p ∈ (Ideal.span (Set.range P)).minimalPrimes, ∀ _ : p.IsPrime,
      IsReduced (Localization.AtPrime p ⧸
        (Ideal.span (Set.range P)).map (algebraMap _ (Localization.AtPrime p)))) :
    (associatedPrimes (MvPolynomial (Fin 4) ℂ) (MvPolynomial (Fin 4) ℂ ⧸ Ideal.span (Set.range P)) \
      (Ideal.span (Set.range P)).minimalPrimes).ncard ≤ ∏ j, (P j).totalDegree := by
  classical
  let R := MvPolynomial (Fin 4) ℂ
  let I := Ideal.span (Set.range P)
  by_cases hI_top : I = ⊤
  · have hsub : Subsingleton (R ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr hI_top
    have hass_empty : associatedPrimes R (R ⧸ I) = ∅ := associatedPrimes.eq_empty_of_subsingleton
    simp [I, R, hass_empty]
  by_cases hdeg0 : ∃ j₀ : Fin 4, (P j₀).totalDegree = 0
  · obtain ⟨j₀, hj₀⟩ := hdeg0
    have hP_const : P j₀ = MvPolynomial.C ((P j₀).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hj₀
    have hc0 : (P j₀).coeff 0 = 0 := by
      by_contra hne
      apply hI_top
      rw [Ideal.eq_top_iff_one]
      have hmem : MvPolynomial.C ((P j₀).coeff 0) ∈ I := hP_const ▸ Ideal.subset_span ⟨j₀, rfl⟩
      have h1 := I.mul_mem_left (MvPolynomial.C ((P j₀).coeff 0)⁻¹) hmem
      rwa [← map_mul, inv_mul_cancel₀ hne, map_one] at h1
    have hPj₀ : P j₀ = 0 := by rw [hP_const, hc0, map_zero]
    let P3 : Fin 3 → R := fun i ↦ P (j₀.succAbove i)
    have hI_eq3 : I = Ideal.span (Set.range P3) := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        by_cases hj : j = j₀
        · subst hj; rw [hPj₀]; exact Ideal.zero_mem _
        · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj
          rw [← hi]
          exact Ideal.subset_span ⟨i, rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.subset_span ⟨j₀.succAbove i, rfl⟩
    have hht3 : ∀ p ∈ (Ideal.span (Set.range P3)).minimalPrimes, (3 : ℕ∞) ≤ p.height := by
      intro p hp
      rw [← hI_eq3] at hp
      haveI := hp.1.1
      rw [height_eq_three_of_ringKrullDim_quotient_eq_one p hp.1.1 (hdim p hp)]
    have hass_sub := associatedPrimes_subset_minimalPrimes_of_height_ge P3 hht3
    rw [← hI_eq3] at hass_sub
    have hdiff : associatedPrimes R (R ⧸ I) \ I.minimalPrimes = ∅ := Set.diff_eq_empty.mpr hass_sub
    simp [I, R, hdiff]
  have hd_pos : ∀ j, 1 ≤ (P j).totalDegree := by
    intro j
    have hne : (P j).totalDegree ≠ 0 := fun h0 ↦ hdeg0 ⟨j, h0⟩
    omega
  let S_emb := associatedPrimes R (R ⧸ I) \ I.minimalPrimes
  by_cases hfin : S_emb.Finite
  swap
  · rw [Set.Infinite.ncard hfin]
    exact Nat.zero_le _
  let T : Finset (Ideal R) := hfin.toFinset
  have hncard_T : S_emb.ncard = T.card := by
    rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  rw [hncard_T]
  let d : Fin 4 → ℕ := fun j ↦ (P j).totalDegree
  have hd_deg : ∀ j, (P j).totalDegree ≤ d j := fun _ ↦ le_rfl
  obtain ⟨c, hc⟩ := exists_good_coeffs P hdim hred d
  let F := RatFunc ℂ
  let F_t : Fin 4 → Polynomial R := fun j ↦
    Polynomial.C (P j) + Polynomial.X * (Polynomial.C (MvPolynomial.C (c j)) + Polynomial.C (X j ^ d j))
  let F_poly : Fin 4 → MvPolynomial (Fin 4) (Polynomial ℂ) := fun j ↦
    MvPolynomial.map Polynomial.C (P j) +
      MvPolynomial.C Polynomial.X * (MvPolynomial.C (Polynomial.C (c j)) + (MvPolynomial.X j) ^ (d j))
  let F_rat : Fin 4 → MvPolynomial (Fin 4) F := fun j ↦
    MvPolynomial.map (algebraMap (Polynomial ℂ) F) (F_poly j)
  let J_rat : Ideal (MvPolynomial (Fin 4) F) := Ideal.span (Set.range F_rat)
  obtain ⟨hfin_J, hfinrank_J⟩ := bezout_finrank_le P d hd_deg hd_pos c
  haveI := hfin_J
  have hQ_exists : ∀ m ∈ T, ∃ Q : Ideal (Polynomial R), Q.IsPrime ∧ Ideal.span (Set.range F_t) ≤ Q ∧
      Q ≤ m.map Polynomial.C ⊔ Ideal.span {Polynomial.X} ∧ Polynomial.X ∉ Q := by
    intro m hm
    have hm_mem : m ∈ S_emb := (hfin.mem_toFinset).mp hm
    exact exists_dominant_prime_above_embedded P hdim hred d hd_deg hd_pos c hc m hm_mem.1 hm_mem.2
  choose Q_of hQ_prime hFt_le_Q hQ_le_N hX_not_Q using fun m hm ↦ hQ_exists m hm
  let toF : Polynomial R →+* MvPolynomial (Fin 4) F :=
    (MvPolynomial.map (algebraMap (Polynomial ℂ) F)).comp polyMvEquiv.toRingHom
  let M : Submonoid (MvPolynomial (Fin 4) (Polynomial ℂ)) :=
    (nonZeroDivisors (Polynomial ℂ)).map (MvPolynomial.C : Polynomial ℂ →+* MvPolynomial (Fin 4) (Polynomial ℂ))
  letI := MvPolynomial.algebraMvPolynomial (σ := Fin 4) (R := Polynomial ℂ) (S := F)
  haveI : IsLocalization M (MvPolynomial (Fin 4) F) :=
    MvPolynomial.isLocalization (nonZeroDivisors (Polynomial ℂ)) F
  have hnot_mem_qmap : ∀ (m : Ideal R) (hm : m ∈ T) (q : Polynomial ℂ), q ≠ 0 →
      q.map (MvPolynomial.C : ℂ →+* R) ∉ Q_of m hm := by
    intro m hm
    have hm_mem : m ∈ S_emb := (hfin.mem_toFinset).mp hm
    exact not_mem_qmap_C m hm_mem.1.1.ne_top (Q_of m hm) (hQ_prime m hm) (hQ_le_N m hm) (hX_not_Q m hm)
  let QF_of : Ideal R → Ideal (MvPolynomial (Fin 4) F) := fun m ↦
    if hm : m ∈ T then (Q_of m hm).map toF else ⊤
  have hQF_prop : ∀ m ∈ T, (QF_of m).IsMaximal ∧ J_rat ≤ QF_of m := by
    intro m hm
    simp only [QF_of, dif_pos hm]
    let Q_mv := (Q_of m hm).map polyMvEquiv
    haveI : Q_mv.IsPrime := Ideal.map_isPrime_of_equiv polyMvEquiv
    have hdisj : Disjoint (M : Set (MvPolynomial (Fin 4) (Polynomial ℂ))) (Q_mv : Set _) := by
      rw [Set.disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ hmem
      have hq_ne : q ≠ 0 := nonZeroDivisors.ne_zero hq
      have hmem' : polyMvEquiv.symm (MvPolynomial.C q) ∈ Q_of m hm := by
        obtain ⟨y, hyQ, hy⟩ := (Ideal.mem_map_iff_of_surjective _ polyMvEquiv.surjective).mp hmem
        have hy_eq : y = polyMvEquiv.symm (MvPolynomial.C q) :=
          polyMvEquiv.injective (hy.trans (polyMvEquiv.apply_symm_apply _).symm)
        exact hy_eq ▸ hyQ
      rw [polyMvEquiv_symm_C] at hmem'
      exact hnot_mem_qmap m hm q hq_ne hmem'
    have hQF_eq : (Q_of m hm).map toF = Q_mv.map (algebraMap _ (MvPolynomial (Fin 4) F)) := by
      change (Q_of m hm).map ((MvPolynomial.map (algebraMap (Polynomial ℂ) F)).comp polyMvEquiv.toRingHom) =
        ((Q_of m hm).map polyMvEquiv.toRingHom).map (MvPolynomial.map (algebraMap (Polynomial ℂ) F))
      rw [Ideal.map_map]
    haveI hprime : ((Q_of m hm).map toF).IsPrime := by
      rw [hQF_eq]
      exact IsLocalization.isPrime_of_isPrime_disjoint M (MvPolynomial (Fin 4) F) Q_mv ‹_› hdisj
    have hle : J_rat ≤ (Q_of m hm).map toF := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have htoF_Ft : toF (F_t j) = F_rat j := by
        have h1 : polyMvEquiv (F_t j) = F_poly j := by
          simp [F_t, F_poly, polyMvEquiv_C, polyMvEquiv_X]
        simp only [toF, F_rat, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, h1]
      rw [← htoF_Ft]
      exact Ideal.mem_map_of_mem _ (hFt_le_Q m hm (Ideal.subset_span ⟨j, rfl⟩))
    let qmap : (MvPolynomial (Fin 4) F ⧸ J_rat) →ₐ[F]
        (MvPolynomial (Fin 4) F ⧸ (Q_of m hm).map toF) :=
      Ideal.quotientMapₐ ((Q_of m hm).map toF) (AlgHom.id F (MvPolynomial (Fin 4) F)) hle
    have hqmap_surj : Function.Surjective qmap := fun z ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩
    haveI : Module.Finite F (MvPolynomial (Fin 4) F ⧸ (Q_of m hm).map toF) :=
      Module.Finite.of_surjective qmap.toLinearMap hqmap_surj
    haveI : IsDomain (MvPolynomial (Fin 4) F ⧸ (Q_of m hm).map toF) := Ideal.Quotient.isDomain _
    have hfield : IsField (MvPolynomial (Fin 4) F ⧸ (Q_of m hm).map toF) :=
      (Algebra.IsIntegral.isField_iff_isField (RingHom.injective (algebraMap F _))).mp
        (Field.toIsField F)
    exact ⟨Ideal.Quotient.maximal_of_isField _ hfield, hle⟩
  have hker_toF : ∀ m (hm : m ∈ T), RingHom.ker ((Ideal.Quotient.mk (QF_of m)).comp toF) = Q_of m hm := by
    intro m hm
    let Q_mv := (Q_of m hm).map polyMvEquiv
    haveI : Q_mv.IsPrime := Ideal.map_isPrime_of_equiv polyMvEquiv
    have hdisj : Disjoint (M : Set (MvPolynomial (Fin 4) (Polynomial ℂ))) (Q_mv : Set _) := by
      rw [Set.disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ hmem
      have hmem' : polyMvEquiv.symm (MvPolynomial.C q) ∈ Q_of m hm := by
        obtain ⟨y, hyQ, hy⟩ := (Ideal.mem_map_iff_of_surjective _ polyMvEquiv.surjective).mp hmem
        have hy_eq : y = polyMvEquiv.symm (MvPolynomial.C q) :=
          polyMvEquiv.injective (hy.trans (polyMvEquiv.apply_symm_apply _).symm)
        exact hy_eq ▸ hyQ
      rw [polyMvEquiv_symm_C] at hmem'
      exact hnot_mem_qmap m hm q (nonZeroDivisors.ne_zero hq) hmem'
    have hcomap : (QF_of m).comap (algebraMap (MvPolynomial (Fin 4) (Polynomial ℂ)) (MvPolynomial (Fin 4) F)) =
        Q_mv := by
      simp only [QF_of, dif_pos hm]
      have hQF_eq : (Q_of m hm).map toF = Q_mv.map (algebraMap _ (MvPolynomial (Fin 4) F)) := by
        change (Q_of m hm).map ((MvPolynomial.map (algebraMap (Polynomial ℂ) F)).comp polyMvEquiv.toRingHom) =
          ((Q_of m hm).map polyMvEquiv.toRingHom).map (MvPolynomial.map (algebraMap (Polynomial ℂ) F))
        rw [Ideal.map_map]
      rw [hQF_eq]
      exact IsLocalization.under_map_of_isPrime_disjoint M (MvPolynomial (Fin 4) F) (I := Q_mv) ‹_› hdisj
    ext g
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    change toF g ∈ QF_of m ↔ g ∈ Q_of m hm
    change (algebraMap (MvPolynomial (Fin 4) (Polynomial ℂ)) (MvPolynomial (Fin 4) F)) (polyMvEquiv g) ∈
      QF_of m ↔ _
    rw [← Ideal.mem_comap, hcomap]
    exact ⟨fun hg ↦ by
      obtain ⟨y, hyQ, hy⟩ := (Ideal.mem_map_iff_of_surjective _ polyMvEquiv.surjective).mp hg
      exact (polyMvEquiv.injective hy) ▸ hyQ,
      fun hg ↦ Ideal.mem_map_of_mem _ hg⟩
  let QSet := T.image QF_of
  have hT_fiber : T.card = ∑ Q' ∈ QSet, (T.filter fun m ↦ QF_of m = Q').card :=
    Finset.card_eq_sum_card_fiberwise (fun m hm ↦ Finset.mem_image_of_mem QF_of hm)
  have hfiber_le : ∀ Q' ∈ QSet, (T.filter fun m ↦ QF_of m = Q').card ≤
      Module.finrank F (MvPolynomial (Fin 4) F ⧸ Q') := by
    intro Q' hQ'
    have hQ'_max : Q'.IsMaximal := by
      rw [Finset.mem_image] at hQ'
      rcases hQ' with ⟨m, hm, rfl⟩
      exact (hQF_prop m hm).1
    have hJ_le_Q' : J_rat ≤ Q' := by
      rw [Finset.mem_image] at hQ'
      rcases hQ' with ⟨m, hm, rfl⟩
      exact (hQF_prop m hm).2
    let L := MvPolynomial (Fin 4) F ⧸ Q'
    letI : Field L := Ideal.Quotient.field Q'
    have : Module.Finite F L :=
      Module.Finite.of_surjective
        (Ideal.quotientMapₐ Q' (AlgHom.id F (MvPolynomial (Fin 4) F)) hJ_le_Q').toLinearMap
        (fun z ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          exact ⟨Ideal.Quotient.mk _ a, rfl⟩)
    let φ : Polynomial R →+* L := (Ideal.Quotient.mk Q').comp toF
    have hV_ex : ∀ m ∈ T.filter (fun m ↦ QF_of m = Q'),
        ∃ V : ValuationSubring L,
          (∀ q : Polynomial ℂ, algebraMap (Polynomial ℂ) L q ∈ V) ∧
          (∃ h : algebraMap (Polynomial ℂ) L Polynomial.X ∈ V,
            (⟨algebraMap (Polynomial ℂ) L Polynomial.X, h⟩ : V) ∈ maximalIdeal V) ∧
          (∀ r : R, r ∈ m ↔ ∃ h : φ (Polynomial.C r) ∈ V,
            (⟨φ (Polynomial.C r), h⟩ : V) ∈ maximalIdeal V) := by
      intro m hm_filt
      have hm : m ∈ T := (Finset.mem_filter.mp hm_filt).1
      have hm_eq : QF_of m = Q' := (Finset.mem_filter.mp hm_filt).2
      let A_m : Subring L := φ.range
      let N_m : Ideal (Polynomial R) := m.map Polynomial.C ⊔ Ideal.span {Polynomial.X}
      have hQ_ker : RingHom.ker φ = Q_of m hm := by
        have h1 := hker_toF m hm
        rw [hm_eq] at h1
        exact h1
      have hm_mem : m ∈ S_emb := (hfin.mem_toFinset).mp hm
      have hm_prime : m.IsPrime := hm_mem.1.1
      have hN_ker : RingHom.ker ((Ideal.Quotient.mk m).comp (Polynomial.evalRingHom 0)) = N_m := by
        ext g
        rw [RingHom.mem_ker]
        change Ideal.Quotient.mk m (g.eval 0) = 0 ↔ _
        rw [Ideal.Quotient.eq_zero_iff_mem]
        refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
        · have hg_ev : g = Polynomial.C (g.eval 0) + Polynomial.X * g.divX := by
            rw [← Polynomial.coeff_zero_eq_eval_zero, add_comm, Polynomial.X_mul_divX_add]
          rw [hg_ev]
          exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hg))
            (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
        · rcases Submodule.mem_sup.mp hg with ⟨a, ha, b, hb, hab⟩
          rw [← hab, Polynomial.eval_add]
          have ha0 : a.eval 0 ∈ m := by
            rw [mem_map_C_iff] at ha
            simpa [Polynomial.coeff_zero_eq_eval_zero] using ha 0
          have hb0 : b.eval 0 = 0 := by
            obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hb
            simp
          rw [hb0, add_zero]
          exact ha0
      have hN_prime : N_m.IsPrime := by
        rw [← hN_ker]
        have : IsDomain (R ⧸ m) := Ideal.Quotient.isDomain m
        exact RingHom.ker_isPrime _
      let PN_m : Ideal A_m := N_m.map φ.rangeRestrict
      have hPN_prime : PN_m.IsPrime := by
        refine Ideal.map_isPrime_of_surjective φ.rangeRestrict_surjective ?_
        rw [φ.ker_rangeRestrict, hQ_ker]
        exact hQ_le_N m hm
      have hPN_comap : PN_m.comap φ.rangeRestrict = N_m := by
        ext g
        rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ φ.rangeRestrict_surjective]
        refine ⟨?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
        rintro ⟨g', hg', hgg'⟩
        have hdiff : g - g' ∈ RingHom.ker φ.rangeRestrict := by
          rw [RingHom.mem_ker, map_sub, hgg', sub_self]
        rw [φ.ker_rangeRestrict, hQ_ker] at hdiff
        have hle := hQ_le_N m hm hdiff
        simpa using N_m.add_mem hle hg'
      let LocN := LocalSubring.ofPrime A_m PN_m
      obtain ⟨V, hle⟩ := LocalSubring.exists_le_valuationSubring LocN
      obtain ⟨hsub_loc, hloc_hom⟩ := LocalSubring.le_def.mp hle
      have hAm_le_V : A_m ≤ V.toSubring := (LocalSubring.le_ofPrime A_m PN_m).trans hsub_loc
      have halg_q : ∀ q : Polynomial ℂ, algebraMap (Polynomial ℂ) L q = φ (q.map (MvPolynomial.C : ℂ →+* R)) := by
        intro q
        simp only [φ, RingHom.comp_apply, toF, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        have heq : polyMvEquiv (q.map (MvPolynomial.C : ℂ →+* R)) = MvPolynomial.C q :=
          polyMvEquiv.apply_eq_iff_eq_symm_apply.mpr (polyMvEquiv_symm_C q).symm
        rw [heq, MvPolynomial.map_C]
        rfl
      have hmem_max_iff : ∀ g : Polynomial R, g ∈ N_m ↔
          (⟨φ g, hAm_le_V ⟨g, rfl⟩⟩ : V) ∈ maximalIdeal V := by
        intro g
        let gA : A_m := φ.rangeRestrict g
        let gL : LocN.toSubring := ⟨φ g, LocalSubring.le_ofPrime A_m PN_m ⟨g, rfl⟩⟩
        have hloc_unit_iff : IsUnit (⟨φ g, hAm_le_V ⟨g, rfl⟩⟩ : V) ↔ IsUnit gL :=
          ⟨fun h ↦ hloc_hom.map_nonunit gL h, fun h ↦ h.map (Subring.inclusion hsub_loc)⟩
        have hunit_gL : IsUnit gL ↔ gA ∉ PN_m := by
          change IsUnit (algebraMap A_m LocN.toSubring gA) ↔ gA ∉ PN_m
          rw [← notMem_maximalIdeal, IsLocalization.AtPrime.to_map_mem_maximal_iff LocN.toSubring PN_m]
        have hg_PN : gA ∈ PN_m ↔ g ∈ N_m := by
          change φ.rangeRestrict g ∈ PN_m ↔ g ∈ N_m
          rw [← Ideal.mem_comap, hPN_comap]
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hloc_unit_iff,
          hunit_gL, hg_PN, not_not]
      refine ⟨V, fun q ↦ halg_q q ▸ hAm_le_V ⟨_, rfl⟩, ?_, ?_⟩
      · have hX_eq : algebraMap (Polynomial ℂ) L Polynomial.X = φ Polynomial.X := by
          simpa using halg_q Polynomial.X
        have hX_mem : (⟨φ Polynomial.X, hAm_le_V ⟨Polynomial.X, rfl⟩⟩ : V) ∈ maximalIdeal V :=
          (hmem_max_iff Polynomial.X).mp (Ideal.mem_sup_right (Ideal.subset_span rfl))
        refine ⟨hX_eq ▸ hAm_le_V ⟨Polynomial.X, rfl⟩, ?_⟩
        have hsub_eq : (⟨algebraMap (Polynomial ℂ) L Polynomial.X, hX_eq ▸ hAm_le_V ⟨Polynomial.X, rfl⟩⟩ : V) =
            ⟨φ Polynomial.X, hAm_le_V ⟨Polynomial.X, rfl⟩⟩ := Subtype.ext hX_eq
        rw [hsub_eq]
        exact hX_mem
      · intro r
        have hr_Nm : r ∈ m ↔ Polynomial.C r ∈ N_m := by
          rw [← hN_ker, RingHom.mem_ker]
          simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C,
            Ideal.Quotient.eq_zero_iff_mem]
        rw [hr_Nm, hmem_max_iff (Polynomial.C r)]
        exact ⟨fun h ↦ ⟨hAm_le_V ⟨Polynomial.C r, rfl⟩, h⟩, fun ⟨_, h⟩ ↦ h⟩
    choose V_of hV_sub hV_X hV_m using fun m hm ↦ hV_ex m hm
    let fib := T.filter fun m ↦ QF_of m = Q'
    let SV := fib.attach.image fun m ↦ V_of m.1 m.2
    have hV_inj_fib : ∀ m₁ ∈ fib, ∀ m₂ ∈ fib, ∀ (hm₁ : m₁ ∈ fib) (hm₂ : m₂ ∈ fib),
        V_of m₁ hm₁ = V_of m₂ hm₂ → m₁ = m₂ := by
      intro m₁ _ m₂ _ hm₁ hm₂ hVeq
      ext r
      have h1 := hV_m m₁ hm₁ r
      have h2 := hV_m m₂ hm₂ r
      rw [h1, h2, hVeq]
    have hfib_le_SV : fib.card ≤ SV.card := by
      have h1 : fib.card = fib.attach.card := Finset.card_attach.symm
      rw [h1]
      refine Finset.card_le_card_of_injOn (fun m ↦ V_of m.1 m.2)
        (fun m hm ↦ Finset.mem_image_of_mem _ hm) ?_
      intro m₁ _ m₂ _ heq
      exact Subtype.ext (hV_inj_fib m₁.1 m₁.2 m₂.1 m₂.2 m₁.2 m₂.2 heq)
    have hSV_le : SV.card ≤ Module.finrank F L := by
      have : IsScalarTower (Polynomial ℂ) F L := IsScalarTower.of_algebraMap_eq' rfl
      have : IsScalarTower ℂ (Polynomial ℂ) L := IsScalarTower.of_algebraMap_eq' rfl
      refine valuationSubring_card_le_finrank L SV ?_ ?_
      · intro V hV q
        rw [Finset.mem_image] at hV
        rcases hV with ⟨⟨m, hm⟩, _, rfl⟩
        exact hV_sub m hm q
      · intro V hV
        rw [Finset.mem_image] at hV
        rcases hV with ⟨⟨m, hm⟩, _, rfl⟩
        exact hV_X m hm
    exact hfib_le_SV.trans hSV_le
  have hsum_le : ∑ Q' ∈ QSet, Module.finrank F (MvPolynomial (Fin 4) F ⧸ Q') ≤ ∏ j, d j := by
    let ι := (QSet : Set (Ideal (MvPolynomial (Fin 4) F)))
    have hQSet_prop : ∀ Q' ∈ QSet, Q'.IsMaximal ∧ J_rat ≤ Q' := by
      intro Q' hQ'
      rw [Finset.mem_image] at hQ'
      rcases hQ' with ⟨m, hm, rfl⟩
      exact hQF_prop m hm
    have hcop : Pairwise fun p₁ p₂ : ι ↦ IsCoprime p₁.1 p₂.1 := by
      intro p₁ p₂ hne
      have := (hQSet_prop p₁.1 p₁.2).1
      have := (hQSet_prop p₂.1 p₂.2).1
      exact Ideal.isCoprime_of_isMaximal (Subtype.coe_ne_coe.mpr hne)
    have hJ_le_inf : J_rat ≤ ⨅ p : ι, p.1 := by
      rw [le_iInf_iff]
      intro p
      exact (hQSet_prop p.1 p.2).2
    let q_inf : (MvPolynomial (Fin 4) F ⧸ J_rat) →ₐ[F] (MvPolynomial (Fin 4) F ⧸ ⨅ p : ι, p.1) :=
      Ideal.quotientMapₐ (⨅ p : ι, p.1) (AlgHom.id F (MvPolynomial (Fin 4) F)) hJ_le_inf
    let e_crt : (MvPolynomial (Fin 4) F ⧸ ⨅ p : ι, p.1) ≃ₐ[F]
        Π p : ι, (MvPolynomial (Fin 4) F ⧸ p.1) :=
      { toRingEquiv := Ideal.quotientInfRingEquivPiQuotient (fun p : ι ↦ p.1) hcop
        commutes' := fun _ ↦ rfl }
    let f_surj : (MvPolynomial (Fin 4) F ⧸ J_rat) →ₗ[F]
        Π p : ι, (MvPolynomial (Fin 4) F ⧸ p.1) :=
      e_crt.toLinearEquiv.toLinearMap.comp q_inf.toLinearMap
    have hf_surj : Function.Surjective f_surj :=
      e_crt.surjective.comp (fun z ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨Ideal.Quotient.mk _ a, rfl⟩)
    have : ∀ p : ι, Module.Finite F (MvPolynomial (Fin 4) F ⧸ p.1) := by
      intro p
      have : Module.Finite F (Π q : ι, MvPolynomial (Fin 4) F ⧸ q.1) :=
        Module.Finite.of_surjective f_surj hf_surj
      let π_p : (Π q : ι, MvPolynomial (Fin 4) F ⧸ q.1) →ₗ[F] (MvPolynomial (Fin 4) F ⧸ p.1) :=
        LinearMap.proj p
      exact Module.Finite.of_surjective π_p (Function.surjective_eval p)
    have hsum_eq : ∑ Q' ∈ QSet, Module.finrank F (MvPolynomial (Fin 4) F ⧸ Q') =
        Module.finrank F (Π p : ι, MvPolynomial (Fin 4) F ⧸ p.1) := by
      rw [Module.finrank_pi_fintype F]
      exact (Finset.sum_coe_sort QSet (fun Q' ↦ Module.finrank F (MvPolynomial (Fin 4) F ⧸ Q'))).symm
    rw [hsum_eq]
    exact (f_surj.finrank_le_finrank_of_surjective hf_surj).trans hfinrank_J
  rw [hT_fiber]
  exact (Finset.sum_le_sum hfiber_le).trans hsum_le

end OMA.P_mo_130013

theorem OMA.solution : type_of% @OMA.S_mo_130013.main := OMA.P_mo_130013.main_solution
