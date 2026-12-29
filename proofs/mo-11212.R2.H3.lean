import OMAReductions.R_mo_11212_R2
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: https://github.com/rwst/Subspace-Theorems (c98e05f).
Adapted for Lean 4.33.1. Unused declarations removed, module boundaries
flattened, and interfaces specialized for the reduction of mo-11212.
-/

-- DiophantineApproximation.PlacesOverFinite
section
open IsDedekindDomain NumberField
namespace NumberField.FinitePlace
variable {F : Type*} [Field F] [NumberField F]
end NumberField.FinitePlace
namespace AbsoluteValue
section Ideal
variable {F : Type*} [Field F] {w : AbsoluteValue F ℝ}
end Ideal
variable {F : Type*} [Field F] [NumberField F] {w : AbsoluteValue F ℝ}
end AbsoluteValue
namespace AbsoluteValue
theorem apply_algebraMap_of_liesOver {K F : Type*} [Field K] [Field F] [Algebra K F]
    {v : AbsoluteValue K ℝ} (w : AbsoluteValue F ℝ) [w.LiesOver v] (y : K) :
    w (algebraMap K F y) = v y := by
  conv_rhs => rw [← AbsoluteValue.LiesOver.comp_eq w v]
  rfl
end AbsoluteValue
namespace NumberField
variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
end NumberField
namespace NumberField
variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
end NumberField
end

-- ArithmeticHeights.Affine
section
open Function Real
namespace Height
variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι ι' : Type*}
noncomputable def mulHeightAff (x : ι → K) : ℝ := mulHeight fun o : Option ι ↦ o.elim 1 x
noncomputable def logHeightAff (x : ι → K) : ℝ := log (mulHeightAff x)
theorem logHeightAff_eq_log_mulHeightAff (x : ι → K) :
    logHeightAff x = log (mulHeightAff x) :=
  rfl
omit [AdmissibleAbsValues K] in
theorem optionElim_one_ne_zero (x : ι → K) : (fun o : Option ι ↦ o.elim 1 x) ≠ 0 :=
  fun h ↦ one_ne_zero (congrFun h none)
section Affine
variable [Finite ι]
theorem mulHeightAff_ne_zero (x : ι → K) : mulHeightAff x ≠ 0 := mulHeight_ne_zero _
theorem logHeightAff_nonneg (x : ι → K) : 0 ≤ logHeightAff x := logHeight_nonneg _
theorem mulHeight_le_mulHeightAff (x : ι → K) : mulHeight x ≤ mulHeightAff x :=
  mulHeight_comp_le some fun o : Option ι ↦ o.elim 1 x
theorem logHeight_le_logHeightAff (x : ι → K) : logHeight x ≤ logHeightAff x :=
  log_le_log (mulHeight_pos _) (mulHeight_le_mulHeightAff x)
end Affine
end Height
end

-- ArithmeticHeights.LinearForm
section
open Finset Function Height AdmissibleAbsValues Real
namespace AbsoluteValue
variable {K : Type*} [Field K] {α ι κ : Type*}
theorem iSup_abv_sum_comp_le' [Nonempty ι] [Finite κ] (v : AbsoluteValue K ℝ) {n : ℕ}
    {s : ι → Finset α} (hs : ∀ i, #(s i) ≤ n) (f : α → ι → κ) (w : κ → K) :
    ⨆ i, v (∑ a ∈ s i, w (f a i)) ≤ n * ⨆ k, v (w k) := by
  have hw : (0 : ℝ) ≤ ⨆ k, v (w k) := Real.iSup_nonneg_of_nonnegHomClass v _
  refine ciSup_le fun i ↦ ?_
  calc v (∑ a ∈ s i, w (f a i))
      ≤ ∑ a ∈ s i, v (w (f a i)) := v.sum_le _ _
    _ ≤ ∑ _a ∈ s i, ⨆ k, v (w k) :=
        Finset.sum_le_sum fun a _ ↦ Finite.le_ciSup_of_le (f a i) le_rfl
    _ = #(s i) * ⨆ k, v (w k) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n * ⨆ k, v (w k) := by gcongr; exact_mod_cast hs i
end AbsoluteValue
namespace IsNonarchimedean
variable {K : Type*} [Field K] {α ι κ : Type*}
theorem iSup_abv_sum_comp_le' [Nonempty ι] [Finite κ] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (s : ι → Finset α) (f : α → ι → κ) (w : κ → K) :
    ⨆ i, v (∑ a ∈ s i, w (f a i)) ≤ ⨆ k, v (w k) := by
  have hw : (0 : ℝ) ≤ ⨆ k, v (w k) := Real.iSup_nonneg_of_nonnegHomClass v _
  refine ciSup_le fun i ↦ (hv.apply_sum_le).trans ?_
  rcases isEmpty_or_nonempty (s i : Type _) with h | h
  · simpa using hw
  exact ciSup_le fun a ↦ Finite.le_ciSup_of_le (f a.val i) le_rfl
end IsNonarchimedean
namespace Height
variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α ι κ : Type*}
theorem mulHeight_sum_comp_le' [Finite ι] [Finite κ] {n : ℕ} (hn : 0 < n) {s : ι → Finset α}
    (hs : ∀ i, #(s i) ≤ n) (f : α → ι → κ) (w : κ → K) :
    mulHeight (fun i ↦ ∑ a ∈ s i, w (f a i)) ≤ (n : ℝ) ^ totalWeight K * mulHeight w := by
  have hcard : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs1 : (1 : ℝ) ≤ (n : ℝ) ^ totalWeight K := one_le_pow₀ hcard
  rcases eq_or_ne (fun i ↦ ∑ a ∈ s i, w (f a i)) (0 : ι → K) with h0 | h0
  · rw [h0, mulHeight_zero]
    exact hs1.trans <| le_mul_of_one_le_right (by positivity) (one_le_mulHeight w)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp h0
  have hι : Nonempty ι := ⟨i₀⟩
  have hw : w ≠ 0 := by
    rintro rfl
    exact hi₀ (by simp)
  rw [mulHeight_eq h0, mulHeight_eq hw]
  have hconst : ((n : ℝ)) ^ totalWeight K
      = (Multiset.map (fun _ : AbsoluteValue K ℝ ↦ (n : ℝ)) archAbsVal).prod := by
    rw [Multiset.map_const', Multiset.prod_replicate]
    rfl
  rw [hconst, ← mul_assoc, ← Multiset.prod_map_mul]
  refine mul_le_mul ?_ ?_ ?_ ?_
  · exact Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ ↦ v.iSup_abv_sum_comp_le' hs f w
  · exact finprod_le_finprod (by fun_prop (disch := assumption))
      (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
      (by fun_prop (disch := assumption)) fun v ↦
        (isNonarchimedean _ v.prop).iSup_abv_sum_comp_le' s f w
  · exact finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _
  · exact Multiset.prod_map_nonneg fun v _ ↦
      mul_nonneg (by positivity) (Real.iSup_nonneg_of_nonnegHomClass v _)
theorem mulHeight₁_sum_mul_le [Fintype ι] [Nonempty ι] (a x : ι → K) :
    mulHeight₁ (∑ i, a i * x i)
      ≤ (Nat.card ι : ℝ) ^ totalWeight K * (mulHeightAff a * mulHeightAff x) := by
  classical
  have hpos : 0 < Nat.card ι := Nat.card_pos
  set A : Option ι → K := fun o ↦ o.elim 1 a with hA
  set X : Option ι → K := fun o ↦ o.elim 1 x with hX
  set w : Option ι × Option ι → K := fun p ↦ A p.1 * X p.2 with hw
  set s : Fin 2 → Finset (Option ι) :=
    ![(Finset.univ : Finset ι).image some, {none}] with hs
  have hcard : ∀ j, #(s j) ≤ Nat.card ι := by
    intro j
    fin_cases j
    · simp [hs, Finset.card_image_of_injective _ (Option.some_injective ι),
        Nat.card_eq_fintype_card]
    · simpa [hs] using hpos.nat_succ_le
  have key : (fun j : Fin 2 ↦ ∑ o ∈ s j, w (o, o)) = ![∑ i, a i * x i, 1] := by
    ext j
    fin_cases j
    · simp [hs, hw, hA, hX, Finset.sum_image, Option.some_injective ι]
    · simp [hs, hw, hA, hX]
  have hbound := mulHeight_sum_comp_le' (K := K) hpos hcard (fun o (_ : Fin 2) ↦ (o, o)) w
  rw [key] at hbound
  rw [mulHeight₁_eq_mulHeight]
  refine hbound.trans ?_
  gcongr
  exact le_of_eq (mulHeight_fun_mul_eq (optionElim_one_ne_zero a) (optionElim_one_ne_zero x))
theorem logHeight₁_sum_mul_le [Fintype ι] [Nonempty ι] (a x : ι → K) :
    logHeight₁ (∑ i, a i * x i)
      ≤ totalWeight K * log (Nat.card ι) + (logHeightAff a + logHeightAff x) := by
  have hpos : (0 : ℝ) < Nat.card ι := by exact_mod_cast Nat.card_pos (α := ι)
  simp only [logHeight₁_eq_log_mulHeight₁, logHeightAff_eq_log_mulHeightAff]
  refine (log_le_log (mulHeight₁_pos _) (mulHeight₁_sum_mul_le a x)).trans_eq ?_
  rw [log_mul (pow_ne_zero _ hpos.ne') (mul_ne_zero (mulHeightAff_ne_zero a)
      (mulHeightAff_ne_zero x)),
    log_mul (mulHeightAff_ne_zero a) (mulHeightAff_ne_zero x), log_pow]
end Height
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {ι ι' : Type*} [Fintype ι] [Fintype ι']
end NumberField
section Examples
open Height NumberField
end Examples
end

-- ArithmeticHeights.FinitePlaceIdeal
section
open Ideal IsDedekindDomain
namespace NumberField.FinitePlace
variable {K : Type*} [Field K] [NumberField K] {σ : Type*} [Finite σ]
private theorem one_lt_absNorm_real (v : FinitePlace K) :
    (1 : ℝ) < (absNorm v.maximalIdeal.asIdeal : ℝ) := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
private theorem apply_eq_inv_pow (v : FinitePlace K) {x : 𝓞 K} (hx : x ≠ 0) :
    v (x : K) = (((absNorm v.maximalIdeal.asIdeal : ℝ))
      ^ (multiplicity v.maximalIdeal.asIdeal (span {x})))⁻¹ :=
  eq_inv_of_mul_eq_one_left (FinitePlace.apply_mul_absNorm_pow_eq_one v hx)
theorem apply_le_one (v : FinitePlace K) (z : 𝓞 K) : v ((z : K)) ≤ 1 := by
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  · rw [apply_eq_inv_pow v h,
      inv_le_one₀ (pow_pos (lt_trans zero_lt_one (one_lt_absNorm_real v)) _)]
    exact one_le_pow₀ (one_lt_absNorm_real v).le
omit [Finite σ] in
private theorem mem_pow_of_le (v : FinitePlace K) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : v ((x : K)) ≤ v ((y : K))) :
    x ∈ v.maximalIdeal.asIdeal ^ (multiplicity v.maximalIdeal.asIdeal (span {y})) := by
  set 𝔭 := v.maximalIdeal.asIdeal
  set n := multiplicity 𝔭 (span {y})
  set m := multiplicity 𝔭 (span {x})
  have hN := one_lt_absNorm_real v
  rw [apply_eq_inv_pow v hx, apply_eq_inv_pow v hy] at h
  have hnm : n ≤ m := by
    have h2 : ((absNorm 𝔭 : ℝ)) ^ n ≤ ((absNorm 𝔭 : ℝ)) ^ m := by
      have hp : (0 : ℝ) < ((absNorm 𝔭 : ℝ)) ^ n := by positivity
      have hq : (0 : ℝ) < ((absNorm 𝔭 : ℝ)) ^ m := by positivity
      rwa [inv_le_inv₀ hq hp] at h
    exact (pow_le_pow_iff_right₀ hN).1 h2
  have hdvd : 𝔭 ^ n ∣ span {x} := dvd_trans (pow_dvd_pow _ hnm) (pow_multiplicity_dvd _ _)
  exact (Ideal.span_singleton_le_iff_mem _).1 (Ideal.dvd_iff_le.1 hdvd)
omit [Finite σ] in
private theorem multiplicity_span_range (v : FinitePlace K) {x : σ → 𝓞 K} {i₀ : σ}
    (hi₀ : x i₀ ≠ 0) (hmax : ∀ i, v ((x i : K)) ≤ v ((x i₀ : K))) :
    multiplicity v.maximalIdeal.asIdeal (span (Set.range x))
      = multiplicity v.maximalIdeal.asIdeal (span {x i₀}) := by
  set 𝔭 := v.maximalIdeal.asIdeal with h𝔭
  have hprime : Prime 𝔭 := v.maximalIdeal.prime
  have hI0 : span (Set.range x) ≠ (⊥ : Ideal (𝓞 K)) := fun h ↦
    hi₀ (by simpa using (Ideal.span_eq_bot.1 h) (x i₀) ⟨i₀, rfl⟩)
  have hs0 : span {x i₀} ≠ (⊥ : Ideal (𝓞 K)) := by
    simpa using mt Ideal.span_singleton_eq_bot.mp hi₀
  have hfI : FiniteMultiplicity 𝔭 (span (Set.range x)) :=
    FiniteMultiplicity.of_prime_left hprime hI0
  have hf0 : FiniteMultiplicity 𝔭 (span {x i₀}) := FiniteMultiplicity.of_prime_left hprime hs0
  refine le_antisymm (hf0.pow_dvd_iff_le_multiplicity.1 ?_) (hfI.pow_dvd_iff_le_multiplicity.1 ?_)
  · exact dvd_trans (pow_multiplicity_dvd _ _) (Ideal.dvd_iff_le.2
      (Ideal.span_le.2 (Set.singleton_subset_iff.2 (Ideal.subset_span ⟨i₀, rfl⟩))))
  · refine Ideal.dvd_iff_le.2 (Ideal.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    rcases eq_or_ne (x i) 0 with h | h
    · simp [h]
    · exact mem_pow_of_le v h hi₀ (hmax i)
private theorem iSup_mul_absNorm_pow_eq_one (v : FinitePlace K) {x : σ → 𝓞 K}
    (hx : ∃ i, x i ≠ 0) :
    (⨆ i, v ((x i : K))) * ((absNorm v.maximalIdeal.asIdeal : ℝ)
      ^ (multiplicity v.maximalIdeal.asIdeal (span (Set.range x)))) = 1 := by
  have : Nonempty σ := ⟨hx.choose⟩
  obtain ⟨i₀, hmax⟩ := Finite.exists_max (fun i ↦ v ((x i : K)))
  have hi₀ : x i₀ ≠ 0 := by
    obtain ⟨j, hj⟩ := hx
    intro h
    have hle : v ((x j : K)) ≤ v ((x i₀ : K)) := hmax j
    rw [h] at hle
    have hpos : 0 < v ((x j : K)) := FinitePlace.pos_iff.2 (by simpa using hj)
    simp only [map_zero] at hle
    linarith
  have hsup : (⨆ i, v ((x i : K))) = v ((x i₀ : K)) :=
    le_antisymm (ciSup_le hmax)
      (le_ciSup (f := fun i ↦ v ((x i : K))) (Finite.bddAbove_range _) i₀)
  rw [hsup, multiplicity_span_range v hi₀ hmax]
  exact FinitePlace.apply_mul_absNorm_pow_eq_one v hi₀
theorem finprod_iSup_eq_inv_absNorm {x : σ → 𝓞 K} (hx : ∃ i, x i ≠ 0) :
    ∏ᶠ v : FinitePlace K, (⨆ i, v ((x i : K))) = ((absNorm (span (Set.range x)) : ℝ))⁻¹ := by
  have : Nonempty σ := ⟨hx.choose⟩
  obtain ⟨i₁, hi₁⟩ := hx
  have hI : span (Set.range x) ≠ (⊥ : Ideal (𝓞 K)) := fun h ↦
    hi₁ (by simpa using (Ideal.span_eq_bot.1 h) (x i₁) ⟨i₁, rfl⟩)
  have h1 : (Function.mulSupport fun v : FinitePlace K ↦ ⨆ i, v ((x i : K))).Finite := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport_int hi₁) ?_
    intro v hv
    simp only [Function.mem_mulSupport] at hv ⊢
    intro hcon
    exact hv (le_antisymm (ciSup_le fun i ↦ apply_le_one v (x i))
      (hcon ▸ le_ciSup (f := fun i ↦ v ((x i : K))) (Finite.bddAbove_range _) i₁))
  have h2 : (Function.mulSupport fun v : FinitePlace K ↦
      ((absNorm v.maximalIdeal.asIdeal : ℝ) ^
        multiplicity v.maximalIdeal.asIdeal (span (Set.range x)))).Finite :=
    FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity hI (fun J ↦ ((absNorm J : ℝ)))
  refine eq_inv_of_mul_eq_one_left ?_
  have habs : ((absNorm (span (Set.range x)) : ℕ) : ℝ) = ∏ᶠ v : FinitePlace K,
      ((absNorm v.maximalIdeal.asIdeal : ℝ) ^
        multiplicity v.maximalIdeal.asIdeal (span (Set.range x))) := by
    have key := ((Nat.castRingHom ℝ).toMonoidHom.comp
        absNorm.toMonoidHom).map_finprod_of_preimage_one (by simp)
      (fun v : FinitePlace K ↦
        v.maximalIdeal.asIdeal ^ multiplicity v.maximalIdeal.asIdeal (span (Set.range x)))
    rw [FinitePlace.finprod_finitePlace_pow_multiplicity hI] at key
    simpa using key
  rw [habs, ← finprod_mul_distrib h1 h2]
  exact finprod_eq_one_of_forall_eq_one fun v ↦ iSup_mul_absNorm_pow_eq_one v ⟨i₁, hi₁⟩
end NumberField.FinitePlace
end

-- DiophantineApproximation.FundamentalInequality
section
open Height
namespace NumberField
section Finprod
variable {α : Type*}
private theorem hasFiniteMulSupport_mulIndicator (s : Finset α) (f : α → ℝ) :
    Function.HasFiniteMulSupport ((s : Set α).mulIndicator f) := by
  refine Set.Finite.subset s.finite_toSet fun a ha ↦ ?_
  simp only [Function.mem_mulSupport, Set.mulIndicator_apply_ne_one] at ha
  exact ha.1
private theorem finprod_mulIndicator_eq_prod (s : Finset α) (f : α → ℝ) :
    (∏ᶠ a, (s : Set α).mulIndicator f a) = ∏ a ∈ s, f a := by
  rw [← finprod_mem_def, finprod_mem_coe_finset]
private theorem prod_le_finprod_of_one_le {f : α → ℝ} (s : Finset α) (hf : ∀ a, 1 ≤ f a)
    (hfin : Function.HasFiniteMulSupport f) : ∏ a ∈ s, f a ≤ ∏ᶠ a, f a := by
  rw [← finprod_mulIndicator_eq_prod s f]
  exact finprod_le_finprod (hasFiniteMulSupport_mulIndicator s f)
    (fun a ↦ le_trans zero_le_one (Set.one_le_mulIndicator (fun b _ ↦ hf b) a)) hfin
    (Set.mulIndicator_le_self' fun b _ ↦ hf b)
end Finprod
variable {K : Type*} [Field K] [NumberField K]
theorem FinitePlace.hasFiniteMulSupport_max_one {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v x) 1 :=
  Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v hv ↦ by
    simp only [Function.mem_mulSupport] at hv ⊢
    exact fun h ↦ hv (by rw [h, max_self])
variable (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
theorem prod_apply_le_mulHeight₁ {x : K} (hx : x ≠ 0) :
    (∏ v ∈ Sinf, v x ^ v.mult) * ∏ v ∈ Sfin, v x ≤ mulHeight₁ x := by
  rw [mulHeight₁_eq]
  have hinf : (∏ v ∈ Sinf, v x ^ v.mult) ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult :=
    calc (∏ v ∈ Sinf, v x ^ v.mult) ≤ ∏ v ∈ Sinf, max (v x) 1 ^ v.mult :=
          Finset.prod_le_prod (fun v _ ↦ pow_nonneg (apply_nonneg _ _) _)
            fun v _ ↦ pow_le_pow_left₀ (apply_nonneg _ _) (le_max_left _ _) _
      _ ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
            (fun v _ ↦ pow_nonneg (le_trans (apply_nonneg _ _) (le_max_left _ _)) _)
            fun v _ _ ↦ one_le_pow₀ (le_max_right _ _)
  have hfin : (∏ v ∈ Sfin, v x) ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 :=
    calc (∏ v ∈ Sfin, v x) ≤ ∏ v ∈ Sfin, max (v x) 1 :=
          Finset.prod_le_prod (fun v _ ↦ apply_nonneg _ _) fun v _ ↦ le_max_left _ _
      _ ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 :=
          prod_le_finprod_of_one_le _ (fun _ ↦ le_max_right _ _)
            (FinitePlace.hasFiniteMulSupport_max_one hx)
  exact mul_le_mul hinf hfin (Finset.prod_nonneg fun v _ ↦ apply_nonneg _ _)
    (Finset.prod_nonneg fun v _ ↦ pow_nonneg (le_trans (apply_nonneg _ _) (le_max_left _ _)) _)
section OnePlace
variable {F : Type*} [Field F] [NumberField F]
variable [Algebra K F]
end OnePlace
end NumberField
end

-- ArithmeticHeights.UnitHeight
section
open Height Module NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem Real
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem FinitePlace.apply_units_eq_one (v : FinitePlace K) (u : (𝓞 K)ˣ) :
    v ((u : 𝓞 K) : K) = 1 := by
  have hmul : v ((u : 𝓞 K) : K) * v (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    rw [← map_mul]; norm_num
  have hu := FinitePlace.apply_le_one v (u : 𝓞 K)
  have hu' := FinitePlace.apply_le_one v ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  nlinarith [v.pos_iff.mpr (Units.coe_ne_zero u), v.pos_iff.mpr (Units.coe_ne_zero u⁻¹)]
namespace Units
theorem logHeight₁_eq_sum_infinitePlace (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K)
      = ∑ w : InfinitePlace K, w.mult * log⁺ (w ((u : 𝓞 K) : K)) := by
  rw [NumberField.logHeight₁_eq]
  simp [FinitePlace.apply_units_eq_one]
private theorem two_mul_mul_max_eq (c a : ℝ) (hc : 0 ≤ c) :
    2 * (c * max 0 a) = |c * a| + c * a := by
  rw [mul_max_of_nonneg _ _ hc, mul_zero, abs_mul, abs_of_nonneg hc]
  rcases le_or_gt 0 a with h | h
  · rw [abs_of_nonneg h, max_eq_right (mul_nonneg hc h)]; ring
  · rw [abs_of_neg h, max_eq_left (by nlinarith)]; ring
theorem two_mul_logHeight₁_eq_sum_abs (u : (𝓞 K)ˣ) :
    2 * logHeight₁ ((u : 𝓞 K) : K)
      = ∑ w : InfinitePlace K, |(w.mult : ℝ) * log (w ((u : 𝓞 K) : K))| := by
  have key : ∀ w : InfinitePlace K,
      2 * ((w.mult : ℝ) * log⁺ (w ((u : 𝓞 K) : K)))
        = |(w.mult : ℝ) * log (w ((u : 𝓞 K) : K))| + (w.mult : ℝ) * log (w ((u : 𝓞 K) : K)) :=
    fun w ↦ by rw [posLog_apply]; exact two_mul_mul_max_eq _ _ (Nat.cast_nonneg _)
  rw [logHeight₁_eq_sum_infinitePlace, Finset.mul_sum, Finset.sum_congr rfl fun w _ ↦ key w,
    Finset.sum_add_distrib, sum_mult_mul_log u, add_zero]
open scoped Classical in
private theorem mult_w₀_mul_log_eq (u : (𝓞 K)ˣ) :
    ((w₀ : InfinitePlace K).mult : ℝ) * log (w₀ ((u : 𝓞 K) : K))
      = -∑ w : {w : InfinitePlace K // w ≠ w₀}, logEmbedding K (Additive.ofMul u) w := by
  rw [sum_logEmbedding_component u]; ring
open scoped Classical in
theorem two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum (u : (𝓞 K)ˣ) :
    2 * logHeight₁ ((u : 𝓞 K) : K)
      = (∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w|)
        + |∑ w : {w : InfinitePlace K // w ≠ w₀}, logEmbedding K (Additive.ofMul u) w| := by
  rw [two_mul_logHeight₁_eq_sum_abs,
    Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), mult_w₀_mul_log_eq u, abs_neg,
    add_comm]
  rfl
open scoped Classical in
theorem logHeight₁_le_sum_abs_logEmbedding (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K)
      ≤ ∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w| := by
  have htri := Finset.abs_sum_le_sum_abs
    (fun w : {w : InfinitePlace K // w ≠ w₀} ↦ logEmbedding K (Additive.ofMul u) w) Finset.univ
  have h := two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum u
  linarith
theorem finite_setOf_logHeight₁_le (B : ℝ) :
    {u : (𝓞 K)ˣ | logHeight₁ ((u : 𝓞 K) : K) ≤ B}.Finite := by
  refine Set.Finite.of_finite_image (f := fun u : (𝓞 K)ˣ ↦ ((u : 𝓞 K) : K)) ?_ ?_
  · exact (NumberField.finite_setOfPred_logHeight₁_le K B).subset
      (by rintro _ ⟨u, hu, rfl⟩; exact hu)
  · exact Set.injOn_of_injective (Units.coe_injective K)
section Examples
end Examples
end Units
end NumberField
end

-- ArithmeticHeights.SUnit
section
open Function Height IsDedekindDomain Module Real
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
namespace FinitePlace
theorem mk_apply_le_one_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    mk v x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  rw [mk_apply, norm_embedding, HeightOneSpectrum.adicAbv_def,
    show (1 : ℝ) = ((1 : NNReal) : ℝ) from rfl, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)
theorem mk_apply_eq_one_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    mk v x = 1 ↔ v.valuation K x = 1 := by
  rw [mk_apply, norm_embedding, HeightOneSpectrum.adicAbv_def,
    show (1 : ℝ) = ((1 : NNReal) : ℝ) from rfl, NNReal.coe_inj]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ (HeightOneSpectrum.absNorm_ne_zero v)
    (HeightOneSpectrum.one_lt_absNorm_nnreal v).ne'
end FinitePlace
theorem _root_.Set.mem_unit_iff_finitePlace (S : Set (HeightOneSpectrum (𝓞 K))) (x : Kˣ) :
    x ∈ S.unit K ↔ ∀ v ∉ S, FinitePlace.mk v (x : K) = 1 :=
  forall₂_congr fun v _ ↦ (FinitePlace.mk_apply_eq_one_iff v (x : K)).symm
theorem _root_.Set.mem_integer_of_mem_unit {S : Set (HeightOneSpectrum (𝓞 K))} {x : Kˣ}
    (hx : x ∈ S.unit K) : (x : K) ∈ S.integer K :=
  fun v hv ↦ (hx v hv).le
section Height
variable (S : Set (HeightOneSpectrum (𝓞 K)))
private theorem max_mk_apply_one_eq_one {x : K} (hx : x ∈ S.integer K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) : max (FinitePlace.mk v x) 1 = 1 :=
  max_eq_right ((FinitePlace.mk_apply_le_one_iff v x).mpr (hx v hv))
theorem logHeight₁_eq_of_mem_integer {x : K} (hx : x ∈ S.integer K) :
    logHeight₁ x
      = (∑ w : InfinitePlace K, w.mult * log⁺ (w x))
        + ∑ᶠ v ∈ S, log⁺ (FinitePlace.mk v x) := by
  rw [NumberField.logHeight₁_eq]
  congr 1
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply]
  rw [← finsum_mem_univ]
  refine finsum_mem_inter_support_eq' _ Set.univ S fun v hv ↦ ?_
  simp only [Set.mem_univ, true_iff]
  by_contra hvS
  refine hv ?_
  change log⁺ (FinitePlace.mk v x) = 0
  rw [posLog_eq_log_max_one (apply_nonneg _ _), max_comm,
    max_mk_apply_one_eq_one S hx hvS, log_one]
end Height
namespace Units
theorem valuation_eq_one (v : HeightOneSpectrum (𝓞 K)) (u : (𝓞 K)ˣ) :
    v.valuation K ((u : 𝓞 K) : K) = 1 :=
  (FinitePlace.mk_apply_eq_one_iff v _).mp (FinitePlace.apply_units_eq_one (FinitePlace.mk v) u)
end Units
namespace FinitePlace
end FinitePlace
section Examples
variable {K : Type*} [Field K] [NumberField K]
end Examples
end NumberField
end

-- ArithmeticHeights.SUnitTheorem
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
noncomputable def _root_.Set.unitValuation : Additive ↥(S.unit K) →+ (↥S → ℤ) :=
  AddMonoidHom.mk'
    (fun x v => Multiplicative.toAdd ((v : HeightOneSpectrum (𝓞 K)).valuationOfNeZero
      ((Additive.toMul x : ↥(S.unit K)) : Kˣ)))
    (fun x y => by funext v; simp [map_mul])
theorem _root_.Set.unitValuation_apply_eq_zero_iff (x : ↥(S.unit K)) (v : ↥S) :
    S.unitValuation (Additive.ofMul x) v = 0 ↔
      (v : HeightOneSpectrum (𝓞 K)).valuation K ((x : Kˣ) : K) = 1 := by
  have h : S.unitValuation (Additive.ofMul x) v = 0 ↔
      (v : HeightOneSpectrum (𝓞 K)).valuationOfNeZero (x : Kˣ) = 1 := Iff.rfl
  rw [h, ← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, WithZero.coe_one]
noncomputable def _root_.Set.unitOfUnits : (𝓞 K)ˣ →* ↥(S.unit K) :=
  MonoidHom.codRestrict (Units.map (algebraMap (𝓞 K) K : (𝓞 K) →* K)) (S.unit K)
    fun u _ _ => NumberField.Units.valuation_eq_one _ u
theorem exists_mem_asIdeal_iff_eq (v₀ : HeightOneSpectrum (𝓞 K)) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ ∀ w : HeightOneSpectrum (𝓞 K), a ∈ w.asIdeal ↔ w = v₀ := by
  have hI0 : v₀.asIdeal ≠ 0 := v₀.ne_bot
  have hImem : v₀.asIdeal ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hI0
  set c := ClassGroup.mk0 (⟨v₀.asIdeal, hImem⟩ : (Ideal (𝓞 K))⁰) with hc
  have hpos : 0 < orderOf c := orderOf_pos c
  have hprin : (v₀.asIdeal ^ orderOf c).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hImem (orderOf c)), ← SubmonoidClass.mk_pow, map_pow]
    exact pow_orderOf_eq_one c
  obtain ⟨a, ha⟩ := hprin
  have hpowne : v₀.asIdeal ^ orderOf c ≠ ⊥ := pow_ne_zero _ hI0
  have hane : a ≠ 0 := by
    rintro rfl
    rw [Submodule.span_singleton_eq_bot.mpr rfl] at ha
    exact hpowne ha
  refine ⟨a, hane, fun w ↦ ⟨fun hmem ↦ ?_, fun hw ↦ ?_⟩⟩
  · have hle : v₀.asIdeal ^ orderOf c ≤ w.asIdeal := by
      rw [ha]; exact (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
    exact HeightOneSpectrum.ext
      (v₀.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)).symm
  · subst hw
    have hle : (𝓞 K ∙ a) ≤ w.asIdeal := by
      rw [← ha]; exact Ideal.pow_le_self hpos.ne'
    exact hle (Submodule.mem_span_singleton_self a)
theorem _root_.Set.exists_unitValuation_apply_ne_zero (v₀ : ↥S) :
    ∃ y : Additive ↥(S.unit K), S.unitValuation y v₀ ≠ 0 ∧
      ∀ v : ↥S, v ≠ v₀ → S.unitValuation y v = 0 := by
  obtain ⟨a, hane, ha⟩ := exists_mem_asIdeal_iff_eq (K := K) (v₀ : HeightOneSpectrum (𝓞 K))
  have hmem : a ∈ (v₀ : HeightOneSpectrum (𝓞 K)).asIdeal := (ha _).mpr rfl
  have hnot : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ (v₀ : HeightOneSpectrum (𝓞 K)) →
      a ∉ w.asIdeal := fun w hw hw' ↦ hw ((ha w).mp hw')
  have hK : algebraMap (𝓞 K) K a ≠ 0 :=
    fun h => hane ((injective_iff_map_eq_zero _).mp
      (FaithfulSMul.algebraMap_injective (𝓞 K) K) a h)
  have hx : (Units.mk0 (algebraMap (𝓞 K) K a) hK) ∈ S.unit K := fun w hw =>
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr (hnot w fun h => hw (h ▸ v₀.2))
  refine ⟨Additive.ofMul ⟨_, hx⟩, ?_, ?_⟩
  · rw [Ne, S.unitValuation_apply_eq_zero_iff ⟨_, hx⟩ v₀]
    exact fun h => ((HeightOneSpectrum.valuation_eq_one_iff_notMem _).mp h) hmem
  · intro v hv
    rw [S.unitValuation_apply_eq_zero_iff ⟨_, hx⟩ v]
    exact (HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr
      (hnot v fun h => hv (Subtype.ext h))
theorem _root_.Set.exists_mem_unit_finitePlace (v₀ : ↥S) :
    ∃ y : ↥(S.unit K),
      NumberField.FinitePlace.mk (v₀ : HeightOneSpectrum (𝓞 K)) ((y : Kˣ) : K) ≠ 1 ∧
      ∀ v : ↥S, v ≠ v₀ →
        NumberField.FinitePlace.mk (v : HeightOneSpectrum (𝓞 K)) ((y : Kˣ) : K) = 1 := by
  obtain ⟨y, hy0, hy⟩ := S.exists_unitValuation_apply_ne_zero v₀
  refine ⟨Additive.toMul y, ?_, ?_⟩
  · exact fun h => hy0 ((S.unitValuation_apply_eq_zero_iff _ v₀).mpr
      ((FinitePlace.mk_apply_eq_one_iff _ _).mp h))
  · exact fun v hv => (FinitePlace.mk_apply_eq_one_iff _ _).mpr
      ((S.unitValuation_apply_eq_zero_iff _ v).mp (hy v hv))
section Examples
variable {K : Type*} [Field K] [NumberField K]
end Examples
end NumberField
end

-- ArithmeticHeights.SRegulator
section
open Height IsDedekindDomain MeasureTheory Module NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem Real
namespace NumberField.SUnit
variable {K : Type*} [Field K] [NumberField K]
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
abbrev logSpace : Type _ := ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) → ℝ
noncomputable def logHom : Additive Kˣ →+ logSpace S :=
  AddMonoidHom.mk'
    (fun x => Sum.elim (fun w => (w.1.mult : ℝ) * Real.log (w.1 ((x.toMul : Kˣ) : K)))
      (fun v => Real.log (FinitePlace.mk v.1 ((x.toMul : Kˣ) : K))))
    (fun x y => by
      have hx : (x.toMul : Kˣ).val ≠ 0 := Units.ne_zero _
      have hy : (y.toMul : Kˣ).val ≠ 0 := Units.ne_zero _
      funext i
      cases i with
      | inl w =>
        simp only [Sum.elim_inl, Pi.add_apply]
        rw [show ((x + y).toMul : Kˣ) = (x.toMul : Kˣ) * (y.toMul : Kˣ) from rfl,
          Units.val_mul, map_mul,
          Real.log_mul (InfinitePlace.pos_iff.mpr hx).ne' (InfinitePlace.pos_iff.mpr hy).ne',
          mul_add]
      | inr v =>
        simp only [Sum.elim_inr, Pi.add_apply]
        rw [show ((x + y).toMul : Kˣ) = (x.toMul : Kˣ) * (y.toMul : Kˣ) from rfl,
          Units.val_mul, map_mul,
          Real.log_mul (FinitePlace.pos_iff.mpr hx).ne' (FinitePlace.pos_iff.mpr hy).ne'])
noncomputable def logEmbedding :
    Additive ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K) →+ logSpace S :=
  (logHom S).comp
    (MonoidHom.toAdditive ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K).subtype)
variable {S}
@[simp]
theorem logEmbedding_apply_inl
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K))
    (w : {w : InfinitePlace K // w ≠ w₀}) :
    logEmbedding S (Additive.ofMul x) (Sum.inl w)
      = (w.1.mult : ℝ) * Real.log (w.1 ((x : Kˣ) : K)) := rfl
@[simp]
theorem logEmbedding_apply_inr
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K))
    (v : ↥S) :
    logEmbedding S (Additive.ofMul x) (Sum.inr v)
      = Real.log (FinitePlace.mk v.1 ((x : Kˣ) : K)) := rfl
theorem logEmbedding_unitOfUnits (u : (𝓞 K)ˣ) :
    logEmbedding S
        (Additive.ofMul ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits u))
      = Sum.elim (Units.logEmbedding K (Additive.ofMul u)) 0 := by
  funext i
  cases i with
  | inl w =>
    rw [logEmbedding_apply_inl, Sum.elim_inl,
      Units.dirichletUnitTheorem.logEmbedding_component]
    rfl
  | inr v =>
    rw [logEmbedding_apply_inr, Sum.elim_inr, Pi.zero_apply,
      show FinitePlace.mk v.1
          (((((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits u) :
            ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) : Kˣ) : K)
        = FinitePlace.mk v.1 ((u : 𝓞 K) : K) from rfl,
      NumberField.FinitePlace.apply_units_eq_one _ u, Real.log_one]
theorem finprod_apply_eq_prod
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    ∏ᶠ w : FinitePlace K, w ((x : Kˣ) : K)
      = ∏ v ∈ S, FinitePlace.mk v ((x : Kˣ) : K) := by
  rw [← finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← FinitePlace.mk_apply]
  rw [← finprod_mem_univ, finprod_mem_inter_mulSupport_eq' _ Set.univ
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) ?_, finprod_mem_coe_finset]
  intro v hv
  simp only [Set.mem_univ, true_iff]
  by_contra hvS
  exact hv ((FinitePlace.mk_apply_eq_one_iff v _).mpr (x.2 v hvS))
theorem sum_mult_mul_log_add_sum_log
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w ((x : Kˣ) : K)))
      + ∑ v ∈ S, Real.log (FinitePlace.mk v ((x : Kˣ) : K)) = 0 := by
  have hx : (((x : Kˣ) : K)) ≠ 0 := Units.ne_zero _
  have key := NumberField.prod_abs_eq_one hx
  rw [finprod_apply_eq_prod x] at key
  have h1 : (∏ w : InfinitePlace K, w ((x : Kˣ) : K) ^ w.mult) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'
  have h2 : (∏ v ∈ S, FinitePlace.mk v ((x : Kˣ) : K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr hx).ne'
  have hlog := congrArg Real.log key
  rw [Real.log_mul h1 h2, Real.log_one,
    Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'),
    Real.log_prod (fun v _ => (FinitePlace.pos_iff.mpr hx).ne')] at hlog
  simpa only [Real.log_pow] using hlog
theorem logHeight₁_eq_sum (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    logHeight₁ ((x : Kˣ) : K)
      = (∑ w : InfinitePlace K, (w.mult : ℝ) * log⁺ (w ((x : Kˣ) : K)))
        + ∑ v ∈ S, log⁺ (FinitePlace.mk v ((x : Kˣ) : K)) := by
  rw [NumberField.logHeight₁_eq_of_mem_integer _ (Set.mem_integer_of_mem_unit x.2),
    finsum_mem_coe_finset]
private theorem mul_posLog_eq_posPart {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    c * log⁺ t = (c * Real.log t)⁺ := by
  rw [posLog_apply, posPart_def, mul_max_of_nonneg _ _ hc, mul_zero, max_comm]
private theorem two_mul_posPart (a : ℝ) : 2 * a⁺ = |a| + a := by
  rw [posPart_def]
  rcases le_total 0 a with h | h
  · rw [sup_eq_left.mpr h, abs_of_nonneg h]; ring
  · rw [sup_eq_right.mpr h, abs_of_nonpos h]; ring
theorem two_mul_logHeight₁_eq_sum_abs
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    2 * logHeight₁ ((x : Kˣ) : K)
      = (∑ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w ((x : Kˣ) : K))|)
        + ∑ v ∈ S, |Real.log (FinitePlace.mk v ((x : Kˣ) : K))| := by
  have hinf : ∀ w : InfinitePlace K,
      2 * ((w.mult : ℝ) * log⁺ (w ((x : Kˣ) : K)))
        = |(w.mult : ℝ) * Real.log (w ((x : Kˣ) : K))|
          + (w.mult : ℝ) * Real.log (w ((x : Kˣ) : K)) := fun w => by
    rw [mul_posLog_eq_posPart (Nat.cast_nonneg w.mult), two_mul_posPart]
  have hfin : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      2 * log⁺ (FinitePlace.mk v ((x : Kˣ) : K))
        = |Real.log (FinitePlace.mk v ((x : Kˣ) : K))|
          + Real.log (FinitePlace.mk v ((x : Kˣ) : K)) := fun v => by
    rw [show log⁺ (FinitePlace.mk v ((x : Kˣ) : K))
        = 1 * log⁺ (FinitePlace.mk v ((x : Kˣ) : K)) from (one_mul _).symm,
      mul_posLog_eq_posPart zero_le_one, two_mul_posPart, one_mul]
  rw [logHeight₁_eq_sum, mul_add, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_congr rfl fun w _ => hinf w, Finset.sum_congr rfl fun v _ => hfin v,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hzero := sum_mult_mul_log_add_sum_log x
  linarith
open scoped Classical in
theorem sum_logEmbedding_eq
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    ∑ i, logEmbedding S (Additive.ofMul x) i
      = -((w₀ : InfinitePlace K).mult : ℝ) * Real.log (w₀ ((x : Kˣ) : K)) := by
  rw [Fintype.sum_sum_type]
  simp only [logEmbedding_apply_inl, logEmbedding_apply_inr]
  rw [Finset.sum_coe_sort S (fun v => Real.log (FinitePlace.mk v ((x : Kˣ) : K)))]
  have h := sum_mult_mul_log_add_sum_log x
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)] at h
  linarith
open scoped Classical in
theorem two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    2 * logHeight₁ ((x : Kˣ) : K)
      = (∑ i, |logEmbedding S (Additive.ofMul x) i|)
        + |∑ i, logEmbedding S (Additive.ofMul x) i| := by
  rw [two_mul_logHeight₁_eq_sum_abs, Fintype.sum_sum_type]
  simp only [logEmbedding_apply_inl, logEmbedding_apply_inr]
  rw [Finset.sum_coe_sort S (fun v => |Real.log (FinitePlace.mk v ((x : Kˣ) : K))|),
    sum_logEmbedding_eq, neg_mul, abs_neg,
    Fintype.sum_eq_add_sum_subtype_ne
      (fun w : InfinitePlace K => |(w.mult : ℝ) * Real.log (w ((x : Kˣ) : K))|)
      (w₀ : InfinitePlace K)]
  ring
open scoped Classical in
theorem logHeight₁_le_sum_abs_logEmbedding
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    logHeight₁ ((x : Kˣ) : K) ≤ ∑ i, |logEmbedding S (Additive.ofMul x) i| := by
  have htri := Finset.abs_sum_le_sum_abs
    (fun i => logEmbedding S (Additive.ofMul x) i) Finset.univ
  have h := two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum x
  linarith
open scoped Classical in
theorem logHeight₁_le_card_mul_norm_logEmbedding
    (x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    logHeight₁ ((x : Kˣ) : K)
      ≤ (Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) : ℝ)
          * ‖logEmbedding S (Additive.ofMul x)‖ := by
  refine (logHeight₁_le_sum_abs_logEmbedding x).trans ?_
  have h := Finset.sum_le_card_nsmul
    (Finset.univ : Finset ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S))
    (fun i => |logEmbedding S (Additive.ofMul x) i|) ‖logEmbedding S (Additive.ofMul x)‖
    fun i _ => by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (logEmbedding S (Additive.ofMul x)) i
  rwa [Finset.card_univ, nsmul_eq_mul] at h
noncomputable def unitLattice (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Submodule ℤ (logSpace S) :=
  Submodule.map (logEmbedding S).toIntLinearMap ⊤
theorem mem_unitLattice_iff {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))}
    {z : logSpace S} : z ∈ unitLattice S ↔ ∃ x, logEmbedding S x = z := by
  rw [unitLattice, Submodule.map_top]
  rfl
theorem finite_setOf_logHeight₁_le (B : ℝ) :
    {x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K) |
      logHeight₁ ((x : Kˣ) : K) ≤ B}.Finite := by
  refine Set.Finite.of_finite_image
    (f := fun x : ↥((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K) =>
      ((x : Kˣ) : K)) ?_ ?_
  · exact (NumberField.finite_setOfPred_logHeight₁_le K B).subset
      (by rintro _ ⟨x, hx, rfl⟩; exact hx)
  · exact Set.injOn_of_injective fun a b h => Subtype.ext (Units.ext h)
open scoped Classical in
theorem unitLattice_inter_ball_finite (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (r : ℝ) :
    ((unitLattice S : Set (logSpace S)) ∩ Metric.closedBall 0 r).Finite := by
  obtain hr | hr := lt_or_ge r 0
  · convert! Set.finite_empty
    rw [Metric.closedBall_eq_empty.mpr hr]
    exact Set.inter_empty _
  refine ((finite_setOf_logHeight₁_le
    ((Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) : ℝ) * r)).image
      (fun x => logEmbedding S (Additive.ofMul x))).subset ?_
  rintro z ⟨⟨y, -, rfl⟩, hz⟩
  refine ⟨Additive.toMul y, ?_, rfl⟩
  refine (logHeight₁_le_card_mul_norm_logEmbedding (Additive.toMul y)).trans ?_
  have hnorm : ‖logEmbedding S (Additive.ofMul (Additive.toMul y))‖ ≤ r :=
    mem_closedBall_zero_iff.mp hz
  have hcard : (0 : ℝ) ≤ (Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S) : ℝ) :=
    Nat.cast_nonneg _
  exact mul_le_mul_of_nonneg_left hnorm hcard
open scoped Classical in
instance instDiscrete_unitLattice
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    DiscreteTopology (unitLattice S) := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  refine isOpen_singleton_of_finite_mem_nhds 0 (s := Metric.closedBall 0 1) ?_ ?_
  · exact Metric.closedBall_mem_nhds _ (by simp)
  · refine Set.Finite.of_finite_image ?_ (Set.injOn_of_injective Subtype.val_injective)
    convert! unitLattice_inter_ball_finite S 1
    ext z
    refine ⟨?_, fun ⟨h1, h2⟩ => ⟨⟨z, h1⟩, h2, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨Subtype.mem y, hy⟩
def inlₗ (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ({w : InfinitePlace K // w ≠ w₀} → ℝ) →ₗ[ℝ] logSpace S where
  toFun a := Sum.elim a 0
  map_add' a b := by funext i; cases i <;> simp
  map_smul' c a := by funext i; cases i <;> simp
def inrₗ (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    (↥S → ℝ) →ₗ[ℝ] logSpace S where
  toFun b := Sum.elim 0 b
  map_add' a b := by funext i; cases i <;> simp
  map_smul' c a := by funext i; cases i <;> simp
private theorem inlₗ_mem_span (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (a : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    inlₗ S a ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
  have hmap : (inlₗ S) '' (Units.unitLattice K : Set ({w : InfinitePlace K // w ≠ w₀} → ℝ))
      ⊆ (unitLattice S : Set (logSpace S)) := by
    rintro _ ⟨z, ⟨u, -, rfl⟩, rfl⟩
    refine ⟨Additive.ofMul
        ((S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits (Additive.toMul u)),
      trivial, ?_⟩
    have h := logEmbedding_unitOfUnits (S := S) (Additive.toMul u)
    exact h
  have hle : Submodule.map (inlₗ S)
        (Submodule.span ℝ (Units.unitLattice K : Set ({w : InfinitePlace K // w ≠ w₀} → ℝ)))
      ≤ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
    rw [← Submodule.span_image]
    exact Submodule.span_mono hmap
  rw [NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top] at hle
  exact hle ⟨a, trivial, rfl⟩
open scoped Classical in
private theorem inrₗ_single_mem_span (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (v₀ : ↥S) :
    inrₗ S (Pi.single v₀ 1) ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
  obtain ⟨y, hy0, hy⟩ :=
    Set.exists_mem_unit_finitePlace (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
      ⟨v₀.1, Finset.mem_coe.mpr v₀.2⟩
  set c : ℝ := Real.log (FinitePlace.mk (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    ((y : Kˣ) : K)) with hc
  have hcne : c ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (FinitePlace.pos_iff.mpr (Units.ne_zero _)) hy0
  have hsplit : inrₗ S (Pi.single v₀ c)
      = logEmbedding S (Additive.ofMul y)
        - inlₗ S (fun w => logEmbedding S (Additive.ofMul y) (Sum.inl w)) := by
    funext i
    cases i with
    | inl w =>
      simp only [inrₗ, inlₗ, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.sub_apply,
        Pi.zero_apply, sub_self]
    | inr v =>
      simp only [inrₗ, inlₗ, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Pi.sub_apply,
        Pi.zero_apply, sub_zero, logEmbedding_apply_inr]
      by_cases hv : v = v₀
      · subst hv; rw [Pi.single_eq_same, hc]
      · rw [Pi.single_eq_of_ne hv,
          hy ⟨v.1, Finset.mem_coe.mpr v.2⟩ (fun h => hv (Subtype.ext (congrArg Subtype.val h))),
          Real.log_one]
  have hmem : logEmbedding S (Additive.ofMul y)
      ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) :=
    Submodule.subset_span ⟨Additive.ofMul y, trivial, rfl⟩
  have hdiff : inrₗ S (Pi.single v₀ c)
      ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
    rw [hsplit]
    exact Submodule.sub_mem _ hmem (inlₗ_mem_span S _)
  have hsm := Submodule.smul_mem _ c⁻¹ hdiff
  rwa [← LinearMap.map_smul, show c⁻¹ • (Pi.single v₀ c : ↥S → ℝ) = Pi.single v₀ 1 by
    rw [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hcne]] at hsm
open scoped Classical in
theorem unitLattice_span_eq_top (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    Submodule.span ℝ (unitLattice S : Set (logSpace S)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hsplit : f = inlₗ S (fun w => f (Sum.inl w)) + inrₗ S (fun v => f (Sum.inr v)) := by
    funext i; cases i <;> simp [inlₗ, inrₗ]
  have hB : ∀ b : ↥S → ℝ, inrₗ S b ∈ Submodule.span ℝ (unitLattice S : Set (logSpace S)) := by
    intro b
    have hb : b = ∑ v : ↥S, b v • Pi.single v 1 := by
      funext v
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hb, map_sum]
    refine Submodule.sum_mem _ fun v _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (inrₗ_single_mem_span S v)
  rw [hsplit]
  exact Submodule.add_mem _ (inlₗ_mem_span S _) (hB _)
open scoped Classical in
instance instZLattice_unitLattice (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    IsZLattice ℝ (unitLattice S) where
  span_top := unitLattice_span_eq_top S
section Examples
end Examples
end NumberField.SUnit
end

-- DiophantineApproximation.SIntegerLocalization
section
open IsDedekindDomain
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
def _root_.Set.integerSubmonoid : Submonoid (𝓞 K) where
  carrier := {a | a ≠ 0 ∧ ∀ v ∉ S, a ∉ v.asIdeal}
  mul_mem' := by
    rintro a b ⟨ha0, ha⟩ ⟨hb0, hb⟩
    exact ⟨mul_ne_zero ha0 hb0, fun v hv hmem ↦
      (v.isPrime.mem_or_mem hmem).elim (ha v hv) (hb v hv)⟩
  one_mem' := ⟨one_ne_zero, fun v _ h ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)⟩
variable {S}
private noncomputable def ord (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) : ℤ :=
  Multiplicative.toAdd (v.valuationOfNeZero x)
private theorem ord_mul (v : HeightOneSpectrum (𝓞 K)) (x y : Kˣ) :
    ord v (x * y) = ord v x + ord v y := by
  simp only [ord, map_mul]
  rfl
private theorem ord_pow (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) (n : ℕ) :
    ord v (x ^ n) = n * ord v x := by
  simp only [ord, map_pow]
  simp
private theorem valuation_le_one_iff_ord (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    v.valuation K (x : K) ≤ 1 ↔ ord v x ≤ 0 := by
  rw [← v.valuationOfNeZero_eq x, ← WithZero.coe_one, WithZero.coe_le_coe]
  rfl
private theorem valuation_eq_one_iff_ord (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    v.valuation K (x : K) = 1 ↔ ord v x = 0 := by
  rw [← v.valuationOfNeZero_eq x, ← WithZero.coe_one, WithZero.coe_inj]
  rfl
private theorem valuation_lt_one_iff_ord (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    v.valuation K (x : K) < 1 ↔ ord v x < 0 := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, valuation_le_one_iff_ord,
    ne_eq, ne_eq, valuation_eq_one_iff_ord]
variable (S)
theorem exists_mem_integerSubmonoid (hS : S.Finite) {z : K} (hz : ∀ v ∉ S, v.valuation K z ≤ 1) :
    ∃ m : 𝓞 K, m ∈ S.integerSubmonoid ∧
      ∃ a : 𝓞 K, z * algebraMap (𝓞 K) K m = algebraMap (𝓞 K) K a := by
  classical
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨1, one_mem _, 0, by simp⟩
  choose π hπ0 hπ using exists_mem_asIdeal_iff_eq (K := K)
  have hπK : ∀ v, algebraMap (𝓞 K) K (π v) ≠ 0 := fun v ↦ by
    simpa using (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr (hπ0 v)
  set T := hS.toFinset with hT
  set k : HeightOneSpectrum (𝓞 K) → ℕ := fun v ↦ (ord v (Units.mk0 z hz0)).toNat with hk
  set m : 𝓞 K := ∏ v ∈ T, π v ^ k v with hm
  have hprod : ∀ (U : Finset (HeightOneSpectrum (𝓞 K))) (w : HeightOneSpectrum (𝓞 K)),
      w ∉ U → (∏ v ∈ U, π v ^ k v) ∉ w.asIdeal := by
    intro U w hw
    have : (∏ v ∈ U, π v ^ k v) ∈ Ideal.primeCompl w.asIdeal :=
      Submonoid.prod_mem _ fun v hv ↦
        pow_mem (show π v ∉ w.asIdeal from fun h ↦ hw ((hπ v w).mp h ▸ hv)) _
    exact this
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ (hπ0 v)
  have hmS : ∀ w ∉ S, m ∉ w.asIdeal := fun w hw ↦ hprod T w (by simpa [hT] using hw)
  refine ⟨m, ⟨hm0, hmS⟩, ?_⟩
  have hint : ∀ w : HeightOneSpectrum (𝓞 K),
      w.valuation K (z * algebraMap (𝓞 K) K m) ≤ 1 := fun w ↦ ?_
  · obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K
      (z * algebraMap (𝓞 K) K m) hint
    exact ⟨a, ha.symm⟩
  by_cases hwS : w ∈ S
  · have hwT : w ∈ T := by simpa [hT] using hwS
    set m' : 𝓞 K := ∏ v ∈ T.erase w, π v ^ k v with hm'
    have hm'mem : m' ∉ w.asIdeal := hprod _ w (Finset.notMem_erase w T)
    have hm'0 : m' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ (hπ0 v)
    have hm'K : algebraMap (𝓞 K) K m' ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr hm'0
    have hsplit : π w ^ k w * m' = m := Finset.mul_prod_erase T (fun v ↦ π v ^ k v) hwT
    set uz := Units.mk0 z hz0
    set up := Units.mk0 (algebraMap (𝓞 K) K (π w)) (hπK w)
    set um' := Units.mk0 (algebraMap (𝓞 K) K m') hm'K
    have hcast : z * algebraMap (𝓞 K) K m = ((uz * up ^ k w * um' : Kˣ) : K) := by
      rw [← hsplit]
      push_cast [Units.val_mul, Units.val_pow_eq_pow_val]
      simp only [uz, up, um', Units.val_mk0]
      ring
    rw [hcast, valuation_le_one_iff_ord, ord_mul, ord_mul, ord_pow]
    have hup : ord w up ≤ -1 := by
      have h1 : w.valuation K ((up : Kˣ) : K) < 1 := by
        simp only [up, Units.val_mk0]
        exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) w (π w)).mpr ((hπ w w).mpr rfl)
      rw [valuation_lt_one_iff_ord] at h1
      omega
    have hum' : ord w um' = 0 := by
      rw [← valuation_eq_one_iff_ord]
      simpa [um'] using (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) w).mpr hm'mem
    have hkz : ord w uz ≤ (k w : ℤ) := by
      simp only [hk, uz]
      exact Int.self_le_toNat _
    have := mul_le_mul_of_nonneg_left hup (Int.natCast_nonneg (k w))
    omega
  · rw [map_mul, (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) w).mpr (hmS w hwS),
      mul_one]
    exact hz w hwS
theorem coe_algebraMap_integer (a : 𝓞 K) :
    ((algebraMap (𝓞 K) ↥(S.integer K) a : ↥(S.integer K)) : K) = algebraMap (𝓞 K) K a := rfl
theorem isUnit_algebraMap_integer {a : 𝓞 K} (ha : a ∈ S.integerSubmonoid) :
    IsUnit (algebraMap (𝓞 K) ↥(S.integer K) a) := by
  have h0 : algebraMap (𝓞 K) K a ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr ha.1
  have hinv : (algebraMap (𝓞 K) K a)⁻¹ ∈ S.integer K := fun v hv ↦ by
    rw [map_inv₀, (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) v).mpr (ha.2 v hv),
      inv_one]
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (by
    simpa [coe_algebraMap_integer] using mul_inv_cancel₀ h0))
theorem isLocalization_integer (hS : S.Finite) :
    IsLocalization S.integerSubmonoid ↥(S.integer K) := by
  refine (_root_.isLocalization_iff _ _).mpr ⟨fun m ↦ isUnit_algebraMap_integer S m.2, fun z ↦ ?_,
    ?_⟩
  · obtain ⟨m, hm, a, ha⟩ := exists_mem_integerSubmonoid S hS (z := (z : K)) z.2
    exact ⟨⟨a, ⟨m, hm⟩⟩, Subtype.ext (by simpa [coe_algebraMap_integer] using ha)⟩
  · intro x y h
    refine ⟨1, congrArg _ (FaithfulSMul.algebraMap_injective (𝓞 K) K ?_)⟩
    simpa [coe_algebraMap_integer] using congrArg (fun t : ↥(S.integer K) ↦ (t : K)) h
theorem finite_setOf_mem_asIdeal {g : 𝓞 K} (hg : g ≠ 0) :
    {w : HeightOneSpectrum (𝓞 K) | g ∈ w.asIdeal}.Finite := by
  have h : {w : HeightOneSpectrum (𝓞 K) | g ∈ w.asIdeal}
      = {w : HeightOneSpectrum (𝓞 K) | w.asIdeal ∣ Ideal.span {g}} := by
    ext w
    simp only [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
  rw [h]
  exact Ideal.finite_factors (by simpa using hg)
theorem exists_finite_superset_isPrincipalIdealRing (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : S.Finite) :
    ∃ S' : Set (HeightOneSpectrum (𝓞 K)), S ⊆ S' ∧ S'.Finite ∧
      IsPrincipalIdealRing ↥(S'.integer K) := by
  classical
  choose I hI using (ClassGroup.mk0_surjective (R := 𝓞 K))
  have hIne : ∀ c : ClassGroup (𝓞 K), (I c : Ideal (𝓞 K)) ≠ ⊥ := fun c ↦
    nonZeroDivisors.ne_zero (I c).2
  choose g hgmem hgne using fun c : ClassGroup (𝓞 K) ↦
    Submodule.exists_mem_ne_zero_of_ne_bot (p := (I c : Ideal (𝓞 K))) (hIne c)
  set T : Set (HeightOneSpectrum (𝓞 K)) :=
    ⋃ c : ClassGroup (𝓞 K), {w | g c ∈ w.asIdeal} with hT
  have hTfin : T.Finite := Set.finite_iUnion fun c ↦ finite_setOf_mem_asIdeal (hgne c)
  set S' : Set (HeightOneSpectrum (𝓞 K)) := S ∪ T with hS'def
  have hS'fin : S'.Finite := hS.union hTfin
  refine ⟨S', Set.subset_union_left, hS'fin, ?_⟩
  have := isLocalization_integer S' hS'fin
  set f := algebraMap (𝓞 K) ↥(S'.integer K) with hf
  have hgM : ∀ c, g c ∈ S'.integerSubmonoid := fun c ↦
    ⟨hgne c, fun w hw hmem ↦ hw (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨c, hmem⟩))⟩
  have hmapI : ∀ c, Ideal.map f (I c : Ideal (𝓞 K)) = ⊤ := fun c ↦
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f (hgmem c))
      (isUnit_algebraMap_integer S' (hgM c))
  constructor
  intro 𝔞
  rcases eq_or_ne 𝔞 ⊥ with rfl | h𝔞
  · exact ⟨0, by simp⟩
  obtain ⟨z, hz𝔞, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := 𝔞) h𝔞
  obtain ⟨⟨a, m⟩, hzm⟩ := IsLocalization.surj (M := S'.integerSubmonoid) z
  set J := 𝔞.under (𝓞 K) with hJdef
  have haJ : a ∈ J := by
    rw [hJdef, Ideal.mem_under, ← hzm]
    exact Ideal.mul_mem_right _ _ hz𝔞
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hzm
    exact hz0 ((mul_eq_zero.mp hzm).resolve_right
      (IsUnit.ne_zero (IsLocalization.map_units ↥(S'.integer K) m)))
  have hJne : J ≠ ⊥ := fun h ↦ ha0 (by simpa [h] using haJ)
  have hJmem : J ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hJne
  set c := (ClassGroup.mk0 (⟨J, hJmem⟩ : (Ideal (𝓞 K))⁰))⁻¹ with hc
  have hprin : (J * (I c : Ideal (𝓞 K))).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (Submonoid.mul_mem _ hJmem (I c).2)]
    have he : (⟨J * (I c : Ideal (𝓞 K)), Submonoid.mul_mem _ hJmem (I c).2⟩ :
        (Ideal (𝓞 K))⁰) = (⟨J, hJmem⟩ : (Ideal (𝓞 K))⁰) * I c := rfl
    rw [he, map_mul, hI c, hc, mul_inv_cancel]
  obtain ⟨b, hb⟩ := hprin
  refine ⟨⟨f b, ?_⟩⟩
  calc 𝔞 = Ideal.map f J := (IsLocalization.map_under (M := S'.integerSubmonoid) _ 𝔞).symm
    _ = Ideal.map f J * ⊤ := (Ideal.mul_top _).symm
    _ = Ideal.map f J * Ideal.map f (I c : Ideal (𝓞 K)) := by rw [hmapI c]
    _ = Ideal.map f (J * (I c : Ideal (𝓞 K))) := (Ideal.map_mul f _ _).symm
    _ = Ideal.map f (Ideal.span {b}) := by rw [hb]
    _ = _ := by rw [Ideal.map_span, Set.image_singleton]
end NumberField
end

-- DiophantineApproximation.SAdicHeight
section
open Height IsDedekindDomain
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))
omit [Finite ι] in
theorem iSup_mk_le_one {x : ι → K} (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    (⨆ i, FinitePlace.mk v (x i)) ≤ 1 :=
  Real.iSup_le (fun i ↦ (FinitePlace.mk_apply_le_one_iff v (x i)).mpr (hxS i v (by simpa using hv)))
    zero_le_one
omit [Finite ι] in
def _root_.Set.IsPrimitive (S : Set (HeightOneSpectrum (𝓞 K))) (x : ι → K) : Prop :=
  (∀ i, x i ∈ S.integer K) ∧ (1 : K) ∈ Submodule.span ↥(S.integer K) (Set.range x)
omit [Finite ι] in
theorem _root_.Set.isPrimitive_iff [Fintype ι] (S : Set (HeightOneSpectrum (𝓞 K))) (x : ι → K) :
    S.IsPrimitive x ↔ (∀ i, x i ∈ S.integer K) ∧
      ∃ c : ι → K, (∀ i, c i ∈ S.integer K) ∧ ∑ i, c i * x i = 1 := by
  refine and_congr_right fun _ ↦ ?_
  rw [Submodule.mem_span_range_iff_exists_fun ↥(S.integer K)]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i ↦ (c i : K), fun i ↦ (c i).2, by simpa [Algebra.smul_def] using hc⟩
  · rintro ⟨c, hcmem, hc⟩
    exact ⟨fun i ↦ ⟨c i, hcmem i⟩, by simpa [Algebra.smul_def] using hc⟩
omit [Finite ι] in
theorem _root_.Set.IsPrimitive.ne_zero {S : Set (HeightOneSpectrum (𝓞 K))} {x : ι → K}
    (h : S.IsPrimitive x) : x ≠ 0 := by
  rintro rfl
  have hle : Submodule.span ↥(S.integer K) (Set.range (0 : ι → K)) ≤ ⊥ :=
    Submodule.span_le.mpr (by rintro y ⟨i, rfl⟩; simp)
  simpa using hle h.2
theorem iSup_mk_eq_one_of_isPrimitive {x : ι → K}
    (hprim : (S : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive x)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    (⨆ i, FinitePlace.mk v (x i)) = 1 := by
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨hxS, c, hcS, hc⟩ := (Set.isPrimitive_iff _ x).mp hprim
  have hι : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    simp at hc
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  refine le_antisymm (iSup_mk_le_one S hxS hv) ?_
  have hna : IsNonarchimedean (FinitePlace.mk v : K → ℝ) := map_add_le_max _
  have h1 : (1 : ℝ) = FinitePlace.mk v (∑ i, c i * x i) := by rw [hc, map_one]
  obtain ⟨i, -, hi⟩ := hna.finset_image_add_of_nonempty (g := fun i ↦ c i * x i) hne
  rw [← h1] at hi
  refine hi.trans ?_
  rw [map_mul]
  refine le_trans (mul_le_of_le_one_left (apply_nonneg _ _)
    ((FinitePlace.mk_apply_le_one_iff v (c i)).mpr (hcS i v (by simpa using hv)))) ?_
  exact Finite.le_ciSup_of_le i le_rfl
theorem exists_isPrimitive_mul (S : Set (HeightOneSpectrum (𝓞 K)))
    [IsPrincipalIdealRing ↥(S.integer K)] {x : ι → K} (hx : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ S.IsPrimitive fun i ↦ c * x i := by
  classical
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ (Finset.univ : Finset ι) x
  set d : K := algebraMap (𝓞 K) K (b : 𝓞 K) with hd
  have hd0 : d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr
      (nonZeroDivisors.ne_zero b.2)
  have hy : ∀ i, d * x i ∈ S.integer K := fun i ↦ by
    obtain ⟨a, ha⟩ := hb i (Finset.mem_univ i)
    have hdx : d * x i = algebraMap (𝓞 K) K a := by rw [ha, hd, Algebra.smul_def]
    rw [hdx]
    exact Subalgebra.algebraMap_mem _ a
  set Y : ι → ↥(S.integer K) := fun i ↦ ⟨d * x i, hy i⟩ with hY
  obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal (Ideal.span (Set.range Y))
  have hY0 : Y i₀ ≠ 0 := fun h ↦
    mul_ne_zero hd0 hi₀ (by simpa [hY] using congrArg (fun t : ↥(S.integer K) ↦ (t : K)) h)
  have hgmem : Y i₀ ∈ Ideal.span (Set.range Y) := Submodule.subset_span ⟨i₀, rfl⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hg, Submodule.span_singleton_eq_bot.mpr rfl] at hgmem
    exact hY0 hgmem
  have hgK : (g : K) ≠ 0 := fun h ↦ hg0 (Subtype.ext h)
  refine ⟨(g : K)⁻¹ * d, mul_ne_zero (inv_ne_zero hgK) hd0, (Set.isPrimitive_iff _ _).mpr ⟨?_, ?_⟩⟩
  · intro i
    have hmem : Y i ∈ (↥(S.integer K) ∙ g) := by
      rw [← hg]; exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have haK : (g : K) * (a : K) = d * x i := by
      simpa [hY, Algebra.smul_def, mul_comm] using congrArg (fun t : ↥(S.integer K) ↦ (t : K)) ha
    have hval : (g : K)⁻¹ * d * x i = (a : K) := by
      have hassoc : (g : K)⁻¹ * d * x i = (g : K)⁻¹ * (d * x i) := by ring
      rw [hassoc, ← haK, ← mul_assoc, inv_mul_cancel₀ hgK, one_mul]
    rw [hval]
    exact a.2
  · have hgspan : g ∈ Ideal.span (Set.range Y) := by
      rw [hg]; exact Submodule.mem_span_singleton_self g
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ↥(S.integer K)).mp hgspan
    refine ⟨fun i ↦ (c i : K), fun i ↦ (c i).2, ?_⟩
    have hcK : ∑ i, (c i : K) * (d * x i) = (g : K) := by
      have := congrArg (fun t : ↥(S.integer K) ↦ (t : K)) hc
      simpa [hY, Algebra.smul_def] using this
    calc ∑ i, (c i : K) * ((g : K)⁻¹ * d * x i)
        = (g : K)⁻¹ * ∑ i, (c i : K) * (d * x i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 1 := by rw [hcK, inv_mul_cancel₀ hgK]
end NumberField
end

-- DiophantineApproximation.ApproxProd
section
open Height Module
namespace Height
variable {K : Type*} [Field K] [AdmissibleAbsValues K]
end Height
namespace NumberField
variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι]
noncomputable def approxProd (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) : ℝ :=
  (∏ v ∈ Sinf, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) ^ v.mult) *
    ∏ v ∈ Sfin, ∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)
theorem approxProd_smul (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) {c : K} (hc : c ≠ 0) :
    approxProd Sinf Sfin w L (c • x) = approxProd Sinf Sfin w L x := by
  have hfac : ∀ (v : AbsoluteValue K ℝ) (W : AbsoluteValue F ℝ), W.LiesOver v →
      (∏ i, W (L v i fun j ↦ algebraMap K F ((c • x) j)) / ⨆ j, v ((c • x) j))
        = ∏ i, W (L v i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) := by
    intro v W hW
    have : W.LiesOver v := hW
    have hcv : 0 < v c := v.pos hc
    have hnum : ∀ i, W (L v i fun j ↦ algebraMap K F ((c • x) j))
        = v c * W (L v i fun j ↦ algebraMap K F (x j)) := by
      intro i
      have harg : (fun j ↦ algebraMap K F ((c • x) j))
          = algebraMap K F c • fun j ↦ algebraMap K F (x j) := by
        funext j
        simp
      rw [harg, map_smul, smul_eq_mul, map_mul,
        AbsoluteValue.apply_algebraMap_of_liesOver (v := v) W c]
    have hden : (⨆ j, v ((c • x) j)) = v c * ⨆ j, v (x j) := by
      have : ∀ j, v ((c • x) j) = v c * v (x j) := fun j ↦ by
        simp [smul_eq_mul, map_mul]
      simp only [this]
      exact Real.mul_iSup_of_nonneg (v.nonneg c) _ |>.symm
    simp only [hnum, hden]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [mul_div_mul_left _ _ hcv.ne']
  rw [approxProd, approxProd]
  congr 1
  · exact Finset.prod_congr rfl fun v hv ↦
      congrArg (fun t : ℝ ↦ t ^ v.mult) (hfac v.1 (w v.1) (hwInf v hv))
  · exact Finset.prod_congr rfl fun v hv ↦ hfac v.1 (w v.1) (hwFin v hv)
end NumberField
end

-- DiophantineApproximation.ApproximationDomain
section
open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Filter
  Topology
open scoped Pointwise
namespace LinearMap
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
end LinearMap
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
def approxDomain (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Set (ι → K) :=
  {x | (∀ (v : InfinitePlace K) (i : ι), v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
    (∀ v ∈ Sfin, ∀ i : ι, v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
    ∀ v : FinitePlace K, v ∉ Sfin → ∀ j : ι, v (x j) ≤ 1}
variable [Fintype ι]
noncomputable def approxWeight (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    ℝ :=
  ∑ v : InfinitePlace K, v.mult * ∑ i, c v.1 i + ∑ v ∈ Sfin, ∑ i, c v.1 i
end NumberField
end

-- DiophantineApproximation.UnitNormalization
section
open Height IsDedekindDomain NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open scoped Real
namespace NumberField.SUnit
variable {K : Type*} [Field K] [NumberField K]
open scoped Classical in
theorem exists_forall_abs_log_sub_le (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (a : InfinitePlace K → ℝ) (b : S → ℝ), ∑ w, a w + ∑ v, b v = 0 →
      ∃ u : ↥((S : Set (HeightOneSpectrum (𝓞 K))).unit K),
        (∀ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w ((u : Kˣ) : K)) - a w| ≤ R) ∧
        ∀ v : S, |Real.log (FinitePlace.mk v.1 ((u : Kˣ) : K)) - b v| ≤ R := by
  set Λ := unitLattice S
  let b₀ := Module.Free.chooseBasis ℤ Λ
  let B := b₀.ofZLatticeBasis ℝ Λ
  set R₀ : ℝ := ∑ i, ‖B i‖ with hR₀
  have hR₀0 : 0 ≤ R₀ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  set M : ℕ := Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ ↥S)
  refine ⟨(M + 1) * R₀, by positivity, fun a b hab ↦ ?_⟩
  set t : logSpace S := Sum.elim (fun w ↦ a w.1) b with ht
  have hmem : (ZSpan.floor B t : logSpace S) ∈ Λ := by
    have h := (ZSpan.floor B t).2
    have hs : Submodule.span ℤ (Set.range B) = Λ := b₀.ofZLatticeBasis_span ℝ Λ
    exact hs.le h
  obtain ⟨u, hu⟩ := mem_unitLattice_iff.1 hmem
  set ℓ : logSpace S := (ZSpan.floor B t : logSpace S)
  have hdist : ∀ j, |t j - ℓ j| ≤ R₀ := by
    intro j
    have h1 : ‖t - ℓ‖ ≤ R₀ := by
      have := ZSpan.norm_fract_le B t
      rwa [ZSpan.fract_apply] at this
    have h2 := norm_le_pi_norm (t - ℓ) j
    simp only [Pi.sub_apply, Real.norm_eq_abs] at h2
    linarith
  refine ⟨Additive.toMul u, fun w ↦ ?_, fun v ↦ ?_⟩
  · have hle : R₀ ≤ (M + 1) * R₀ := le_mul_of_one_le_left hR₀0 (by norm_cast; omega)
    by_cases hw : w = w₀
    · subst hw
      have hsum := sum_logEmbedding_eq (S := S) (Additive.toMul u)
      simp only [ofMul_toMul] at hsum
      have hu' : (logEmbedding S u : logSpace S) = ℓ := hu
      rw [hu'] at hsum
      have hsplit : a w₀ = -∑ j, t j := by
        rw [Fintype.sum_sum_type, ht]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hab
        linarith
      have hsum' : ((w₀ : InfinitePlace K).mult : ℝ) * Real.log (w₀ (((Additive.toMul u :
          ↥((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) : Kˣ) : K)) = -∑ j, ℓ j := by
        rw [hsum]; ring
      rw [hsum', hsplit]
      have : |∑ j, (t j - ℓ j)| ≤ M * R₀ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun j _ ↦ hdist j).trans ?_
        simp [M]
      rw [Finset.sum_sub_distrib] at this
      rw [show -∑ j, ℓ j - -∑ j, t j = ∑ j, t j - ∑ j, ℓ j by ring]
      nlinarith
    · have := hdist (Sum.inl ⟨w, hw⟩)
      rw [← hu] at this
      change |a w - logEmbedding S (Additive.ofMul (Additive.toMul u)) (Sum.inl ⟨w, hw⟩)| ≤ R₀
        at this
      rw [abs_sub_comm, logEmbedding_apply_inl] at this
      linarith
  · have := hdist (Sum.inr v)
    rw [← hu] at this
    change |b v - logEmbedding S (Additive.ofMul (Additive.toMul u)) (Sum.inr v)| ≤ R₀ at this
    rw [abs_sub_comm, logEmbedding_apply_inr] at this
    linarith [this, le_mul_of_one_le_left hR₀0 (by norm_cast; omega : (1:ℝ) ≤ M + 1)]
end NumberField.SUnit
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem exists_forall_abs_log_apply_sub_le (Sfin : Finset (FinitePlace K)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (a : InfinitePlace K → ℝ) (b : FinitePlace K → ℝ),
      ∑ w, a w + ∑ v ∈ Sfin, b v = 0 →
      ∃ u : K, u ≠ 0 ∧ (∀ v : FinitePlace K, v ∉ Sfin → v u = 1) ∧
        (∀ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w u) - a w| ≤ R) ∧
        ∀ v ∈ Sfin, |Real.log (v u) - b v| ≤ R := by
  classical
  set S : Finset (HeightOneSpectrum (𝓞 K)) := Sfin.image FinitePlace.maximalIdeal with hS
  have hmemS : ∀ v : FinitePlace K, v.maximalIdeal ∈ S ↔ v ∈ Sfin := by
    intro v
    rw [hS, Finset.mem_image]
    refine ⟨fun ⟨w, hw, hwv⟩ ↦ ?_, fun h ↦ ⟨v, h, rfl⟩⟩
    rwa [← FinitePlace.mk_maximalIdeal v, ← hwv, FinitePlace.mk_maximalIdeal]
  obtain ⟨R, hR0, hR⟩ := SUnit.exists_forall_abs_log_sub_le S
  refine ⟨R, hR0, fun a b hab ↦ ?_⟩
  have hsum : ∑ v : S, b (FinitePlace.mk v.1) = ∑ v ∈ Sfin, b v := by
    rw [Finset.sum_coe_sort S (fun p ↦ b (FinitePlace.mk p)), hS,
      Finset.sum_image fun v _ w _ h ↦ by
        rw [← FinitePlace.mk_maximalIdeal v, h, FinitePlace.mk_maximalIdeal]]
    simp [FinitePlace.mk_maximalIdeal]
  obtain ⟨u, hinf, hfin⟩ := hR a (fun v ↦ b (FinitePlace.mk v.1)) (by rw [hsum]; exact hab)
  refine ⟨((u : Kˣ) : K), Units.ne_zero _, fun v hv ↦ ?_, hinf, fun v hv ↦ ?_⟩
  · have h := (Set.mem_unit_iff_finitePlace _ (u : Kˣ)).1 u.2 v.maximalIdeal
      (by simpa [hmemS] using hv)
    rwa [FinitePlace.mk_maximalIdeal] at h
  · have h := hfin ⟨v.maximalIdeal, (hmemS v).2 hv⟩
    simpa [FinitePlace.mk_maximalIdeal] using h
variable {ι : Type*}
theorem mulHeight_eq_prod_of_forall_iSup_eq_one {Sfin : Finset (FinitePlace K)} {x : ι → K}
    (hx : x ≠ 0) (h : ∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v (x i) = 1) :
    mulHeight x = (∏ w : InfinitePlace K, (⨆ i, w (x i)) ^ w.mult) * ∏ v ∈ Sfin, ⨆ i, v (x i) := by
  rw [NumberField.mulHeight_eq hx]
  congr 1
  exact finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ by
    by_contra hvS
    exact hv (h v hvS)
theorem logHeightAff_le_sum_posLog [Finite ι] {Sfin : Finset (FinitePlace K)} {x : ι → K}
    (h : ∀ v : FinitePlace K, v ∉ Sfin → ∀ i, v (x i) ≤ 1) :
    logHeightAff x ≤ ∑ w : InfinitePlace K, w.mult * log⁺ (⨆ i, w (x i)) +
      ∑ v ∈ Sfin, log⁺ (⨆ i, v (x i)) := by
  set z : Option ι → K := fun o ↦ o.elim 1 x with hz
  have hbdd : ∀ f : Option ι → ℝ, BddAbove (Set.range f) := fun f ↦ Finite.bddAbove_range f
  have hone : ∀ v : AbsoluteValue K ℝ, 1 ≤ ⨆ o, v (z o) := fun v ↦
    le_ciSup_of_le (hbdd _) none (by simp [hz])
  have honeI : ∀ w : InfinitePlace K, 1 ≤ ⨆ o, w (z o) := fun w ↦ hone w.1
  have honeF : ∀ v : FinitePlace K, 1 ≤ ⨆ o, v (z o) := fun v ↦ hone v.1
  have hle : ∀ v : AbsoluteValue K ℝ, (⨆ o, v (z o)) ≤ max 1 (⨆ i, v (x i)) := by
    intro v
    refine ciSup_le fun o ↦ ?_
    cases o with
    | none => simp [hz]
    | some i =>
      exact le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) i le_rfl)
  have hfin : ∀ v : FinitePlace K, v ∉ Sfin → ⨆ o, v (z o) = 1 := by
    intro v hv
    refine le_antisymm (ciSup_le fun o ↦ ?_) (hone v.1)
    cases o with
    | none => simp [hz]
    | some i => exact h v hv i
  have hlog : ∀ v : AbsoluteValue K ℝ, Real.log (⨆ o, v (z o)) ≤ log⁺ (⨆ i, v (x i)) := by
    intro v
    rw [Real.posLog_eq_log_max_one (Real.iSup_nonneg fun i ↦ v.nonneg _)]
    exact Real.log_le_log (by linarith [hone v]) (hle v)
  rw [logHeightAff_eq_log_mulHeightAff, mulHeightAff,
    mulHeight_eq_prod_of_forall_iSup_eq_one (optionElim_one_ne_zero x) hfin,
    Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (by linarith [honeI w]))
      (Finset.prod_ne_zero_iff.2 fun v _ ↦ by linarith [honeF v]),
    Real.log_prod (fun w _ ↦ pow_ne_zero _ (by linarith [honeI w])),
    Real.log_prod (fun v _ ↦ by linarith [honeF v])]
  simp only [Real.log_pow]
  gcongr with w _ v _
  · exact hlog w.1
  · exact hlog v.1
theorem exists_finset_superset_forall_exists_iSup_eq_one (Sfin : Finset (FinitePlace K)) :
    ∃ Sfin' : Finset (FinitePlace K), Sfin ⊆ Sfin' ∧
      ∀ {ι : Type*} [Finite ι] (x : ι → K), x ≠ 0 →
        ∃ t : K, t ≠ 0 ∧ ∀ v : FinitePlace K, v ∉ Sfin' → ⨆ i, v ((t • x) i) = 1 := by
  classical
  obtain ⟨T, hST, hTfin, hTprin⟩ := exists_finite_superset_isPrincipalIdealRing
    ((Sfin.image FinitePlace.maximalIdeal : Finset _) : Set (HeightOneSpectrum (𝓞 K)))
    (Finset.finite_toSet _)
  refine ⟨hTfin.toFinset.image FinitePlace.mk, fun v hv ↦ ?_, fun {ι} _ x hx ↦ ?_⟩
  · refine Finset.mem_image.2 ⟨v.maximalIdeal, hTfin.mem_toFinset.2 (hST ?_),
      FinitePlace.mk_maximalIdeal v⟩
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv)
  have : IsPrincipalIdealRing ↥(T.integer K) := hTprin
  obtain ⟨c, hc0, hprim⟩ := exists_isPrimitive_mul T hx
  refine ⟨c, hc0, fun v hv ↦ ?_⟩
  have hvT : v.maximalIdeal ∉ hTfin.toFinset := fun h ↦
    hv (Finset.mem_image.2 ⟨_, h, FinitePlace.mk_maximalIdeal v⟩)
  have h := iSup_mk_eq_one_of_isPrimitive hTfin.toFinset (by rwa [hTfin.coe_toFinset]) hvT
  simpa [FinitePlace.mk_maximalIdeal] using h
omit [NumberField K] in
private theorem mul_posLog_le {m t B : ℝ} (hB : 0 ≤ B) (h : m * Real.log t ≤ B) :
    m * log⁺ t ≤ B := by
  change m * max 0 (Real.log t) ≤ B
  rcases le_total (Real.log t) 0 with ht | ht
  · rw [max_eq_left ht, mul_zero]; exact hB
  · rwa [max_eq_right ht]
theorem exists_forall_logHeightAff_smul_le (Sfin : Finset (FinitePlace K)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [Finite ι] (x : ι → K), x ≠ 0 →
      (∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v (x i) = 1) →
      ∃ u : K, u ≠ 0 ∧ (∀ v : FinitePlace K, v ∉ Sfin → v u = 1) ∧
        logHeight x ≤ logHeightAff (u • x) ∧ logHeightAff (u • x) ≤ logHeight x + C := by
  obtain ⟨R, hR0, hR⟩ := exists_forall_abs_log_apply_sub_le Sfin
  refine ⟨R * (Fintype.card (InfinitePlace K) + Sfin.card), by positivity, ?_⟩
  intro ι _ x hx hprim
  have _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have hpos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ i, v (x i) := fun v ↦
    lt_of_lt_of_le (v.pos hi₀) (le_ciSup_of_le (Finite.bddAbove_range _) i₀ le_rfl)
  set h : ℝ := logHeight x with hh
  have hh0 : 0 ≤ h := logHeight_nonneg x
  have hH : h = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ i, w (x i)) +
      ∑ v ∈ Sfin, Real.log (⨆ i, v (x i)) := by
    rw [hh, logHeight_eq_log_mulHeight, mulHeight_eq_prod_of_forall_iSup_eq_one hx hprim,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (hpos w.1).ne')
        (Finset.prod_ne_zero_iff.2 fun v _ ↦ (hpos v.1).ne'),
      Real.log_prod (fun w _ ↦ pow_ne_zero _ (hpos w.1).ne'),
      Real.log_prod (fun v _ ↦ (hpos v.1).ne')]
    simp only [Real.log_pow]
  set D : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) + Sfin.card with hD
  have hD0 : 0 < D := by
    have : (0 : ℝ) < ∑ w : InfinitePlace K, (w.mult : ℝ) :=
      Finset.sum_pos (fun w _ ↦ by exact_mod_cast w.mult_pos) Finset.univ_nonempty
    positivity
  set a : InfinitePlace K → ℝ := fun w ↦ w.mult / D * h - w.mult * Real.log (⨆ i, w (x i))
  set b : FinitePlace K → ℝ := fun v ↦ h / D - Real.log (⨆ i, v (x i))
  have hab : ∑ w, a w + ∑ v ∈ Sfin, b v = 0 := by
    simp only [a, b, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have : (∑ w : InfinitePlace K, (w.mult : ℝ)) / D * h + Sfin.card * (h / D) = h := by
      field_simp
      ring
    linarith
  obtain ⟨u, hu0, huS, hinf, hfin⟩ := hR a b hab
  refine ⟨u, hu0, huS, ?_, ?_⟩
  · rw [hh, ← logHeight_smul_eq_logHeight x hu0]
    exact logHeight_le_logHeightAff _
  have hsup : ∀ v : AbsoluteValue K ℝ, (⨆ i, v ((u • x) i)) = v u * ⨆ i, v (x i) := by
    intro v
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact (Real.mul_iSup_of_nonneg (v.nonneg u) _).symm
  have hsupI : ∀ w : InfinitePlace K, (⨆ i, w ((u • x) i)) = w u * ⨆ i, w (x i) :=
    fun w ↦ hsup w.1
  have hsupF : ∀ v : FinitePlace K, (⨆ i, v ((u • x) i)) = v u * ⨆ i, v (x i) :=
    fun v ↦ hsup v.1
  have hposI : ∀ w : InfinitePlace K, 0 < ⨆ i, w (x i) := fun w ↦ hpos w.1
  have hposF : ∀ v : FinitePlace K, 0 < ⨆ i, v (x i) := fun v ↦ hpos v.1
  have hint : ∀ v : FinitePlace K, v ∉ Sfin → ∀ i, v ((u • x) i) ≤ 1 := by
    intro v hv i
    rw [Pi.smul_apply, smul_eq_mul, map_mul, huS v hv, one_mul, ← hprim v hv]
    exact le_ciSup_of_le (Finite.bddAbove_range _) i le_rfl
  refine (logHeightAff_le_sum_posLog hint).trans ?_
  have hI : ∀ w : InfinitePlace K, (w.mult : ℝ) * log⁺ (⨆ i, w ((u • x) i)) ≤
      w.mult / D * h + R := by
    intro w
    refine mul_posLog_le (by positivity) ?_
    rw [hsupI w]
    have hw := hinf w
    rw [abs_le] at hw
    have : Real.log (w u * ⨆ i, w (x i)) = Real.log (w u) + Real.log (⨆ i, w (x i)) :=
      Real.log_mul (w.pos_iff.2 hu0).ne' (hposI w).ne'
    rw [this]
    simp only [a] at hw
    linarith
  have hF : ∀ v ∈ Sfin, log⁺ (⨆ i, v ((u • x) i)) ≤ h / D + R := by
    intro v hv
    have := mul_posLog_le (m := 1) (by positivity) (t := ⨆ i, v ((u • x) i))
      (B := h / D + R) ?_
    · simpa using this
    rw [hsupF v, one_mul]
    have hw := hfin v hv
    rw [abs_le] at hw
    have : Real.log (v u * ⨆ i, v (x i)) = Real.log (v u) + Real.log (⨆ i, v (x i)) :=
      Real.log_mul (FinitePlace.pos_iff.2 hu0).ne' (hposF v).ne'
    rw [this]
    simp only [b] at hw
    linarith
  calc ∑ w : InfinitePlace K, (w.mult : ℝ) * log⁺ (⨆ i, w ((u • x) i)) +
        ∑ v ∈ Sfin, log⁺ (⨆ i, v ((u • x) i))
      ≤ ∑ w : InfinitePlace K, ((w.mult : ℝ) / D * h + R) + ∑ v ∈ Sfin, (h / D + R) :=
        add_le_add (Finset.sum_le_sum fun w _ ↦ hI w) (Finset.sum_le_sum hF)
    _ = h + R * (Fintype.card (InfinitePlace K) + Sfin.card) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        rw [← Finset.sum_mul, ← Finset.sum_div]
        have : (∑ w : InfinitePlace K, (w.mult : ℝ)) / D * h + Sfin.card * (h / D) = h := by
          field_simp
          ring
        linarith
theorem InfinitePlace.abs_mult_mul_log_le_logHeight₁ (w : InfinitePlace K) {α : K} (hα : α ≠ 0) :
    |(w.mult : ℝ) * Real.log (w α)| ≤ logHeight₁ α := by
  have key : ∀ β : K, β ≠ 0 → (w.mult : ℝ) * Real.log (w β) ≤ logHeight₁ β := by
    intro β hβ
    have h := prod_apply_le_mulHeight₁ {w} ∅ hβ
    simp only [Finset.prod_singleton, Finset.prod_empty, mul_one] at h
    rw [logHeight₁_eq_log_mulHeight₁, ← Real.log_pow]
    exact Real.log_le_log (pow_pos (w.pos_iff.2 hβ) _) h
  rw [abs_le]
  refine ⟨?_, key α hα⟩
  have h := key α⁻¹ (inv_ne_zero hα)
  rw [map_inv₀, Real.log_inv, logHeight₁_inv] at h
  linarith
theorem FinitePlace.abs_log_le_logHeight₁ (v : FinitePlace K) {α : K} (hα : α ≠ 0) :
    |Real.log (v α)| ≤ logHeight₁ α := by
  have key : ∀ β : K, β ≠ 0 → Real.log (v β) ≤ logHeight₁ β := by
    intro β hβ
    have h := prod_apply_le_mulHeight₁ ∅ {v} hβ
    simp only [Finset.prod_singleton, Finset.prod_empty, one_mul] at h
    rw [logHeight₁_eq_log_mulHeight₁]
    exact Real.log_le_log (FinitePlace.pos_iff.2 hβ) h
  rw [abs_le]
  refine ⟨?_, key α hα⟩
  have h := key α⁻¹ (inv_ne_zero hα)
  rw [map_inv₀, Real.log_inv, logHeight₁_inv] at h
  linarith
omit [NumberField K] in
theorem _root_.LinearMap.apply_eq_sum_mul_basisFun [Fintype ι] (l : (ι → K) →ₗ[K] K)
    (y : ι → K) : l y = ∑ j, l (Pi.basisFun K ι j) * y j := by
  conv_lhs => rw [← (Pi.basisFun K ι).sum_repr y]
  simp [map_sum, mul_comm]
theorem exists_forall_logHeight₁_apply_smul_le [Finite ι] (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Module.Dual K (ι → K)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ι → K, x ≠ 0 →
      (∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v (x i) = 1) →
      ∃ u : K, u ≠ 0 ∧ (∀ v : FinitePlace K, v ∉ Sfin → v u = 1) ∧
        (∀ (w : InfinitePlace K) (i : ι), logHeight₁ (L w.1 i (u • x)) ≤ logHeight x + C) ∧
        ∀ v ∈ Sfin, ∀ i : ι, logHeight₁ (L v.1 i (u • x)) ≤ logHeight x + C := by
  let _i : Fintype ι := Fintype.ofFinite ι
  obtain ⟨C₀, hC₀, h₀⟩ := exists_forall_logHeightAff_smul_le Sfin
  set A : ℝ := ∑ w : InfinitePlace K, ∑ i, logHeightAff (fun j ↦ L w.1 i (Pi.basisFun K ι j)) +
    ∑ v ∈ Sfin, ∑ i, logHeightAff (fun j ↦ L v.1 i (Pi.basisFun K ι j)) with hA
  have hA0 : ∀ l : Module.Dual K (ι → K), 0 ≤ logHeightAff (fun j ↦ l (Pi.basisFun K ι j)) :=
    fun l ↦ logHeightAff_nonneg _
  have hAI : ∀ (w : InfinitePlace K) i, logHeightAff (fun j ↦ L w.1 i (Pi.basisFun K ι j)) ≤ A := by
    intro w i
    refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun v _ ↦
      Finset.sum_nonneg fun i _ ↦ hA0 _))
    refine le_trans ?_ (Finset.single_le_sum (fun w _ ↦ Finset.sum_nonneg fun i _ ↦ hA0 _)
      (Finset.mem_univ w))
    exact Finset.single_le_sum (fun i _ ↦ hA0 _) (Finset.mem_univ i)
  have hAF : ∀ v ∈ Sfin, ∀ i, logHeightAff (fun j ↦ L v.1 i (Pi.basisFun K ι j)) ≤ A := by
    intro v hv i
    refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun w _ ↦
      Finset.sum_nonneg fun i _ ↦ hA0 _))
    refine le_trans ?_ (Finset.single_le_sum (fun v _ ↦ Finset.sum_nonneg fun i _ ↦ hA0 _) hv)
    exact Finset.single_le_sum (fun i _ ↦ hA0 _) (Finset.mem_univ i)
  have hA00 : 0 ≤ A := add_nonneg (Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun i _ ↦ hA0 _)
    (Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun i _ ↦ hA0 _)
  set B : ℝ := totalWeight K * Real.log (Fintype.card ι) with hB
  have hB0 : 0 ≤ B := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [hB]
    · exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))
  refine ⟨B + A + C₀, by positivity, fun x hx hprim ↦ ?_⟩
  have hι : Nonempty ι := by
    obtain ⟨i, -⟩ := Function.ne_iff.mp hx
    exact ⟨i⟩
  obtain ⟨u, hu0, huS, -, hle⟩ := h₀ x hx hprim
  have key : ∀ l : Module.Dual K (ι → K), logHeightAff (fun j ↦ l (Pi.basisFun K ι j)) ≤ A →
      logHeight₁ (l (u • x)) ≤ logHeight x + (B + A + C₀) := by
    intro l hl
    rw [LinearMap.apply_eq_sum_mul_basisFun]
    have h := logHeight₁_sum_mul_le (fun j ↦ l (Pi.basisFun K ι j)) (u • x)
    rw [Nat.card_eq_fintype_card] at h
    linarith
  exact ⟨u, hu0, huS, fun w i ↦ key _ (hAI w i), fun v hv i ↦ key _ (hAF v hv i)⟩
end NumberField
section Tests
open NumberField
end Tests
end

-- DiophantineApproximation.SubspaceReduction
section
open Height Module
namespace AbsoluteValue
variable {K : Type*} [Field K]
theorem liesOver_self (v : AbsoluteValue K ℝ) : v.LiesOver v :=
  ⟨AbsoluteValue.ext fun _ ↦ rfl⟩
end AbsoluteValue
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
private theorem InfinitePlace.coe_ne_coe (w : InfinitePlace K) (v : FinitePlace K) :
    w.1 ≠ v.1 := by
  intro h
  have h2 := FinitePlace.add_le v 1 1
  change v.1 (1 + 1) ≤ max (v.1 1) (v.1 1) at h2
  have h3 : w.1 (1 + 1) = 2 := by
    have := w.map_natCast 2
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at this
    rw [one_add_one_eq_two]
    exact this
  rw [← h, h3, map_one, max_self] at h2
  norm_num at h2
omit [NumberField K] in
theorem linearIndependent_proj [Finite ι] :
    LinearIndependent K fun i : ι ↦ (LinearMap.proj i : Dual K (ι → K)) := by
  let _i : Fintype ι := Fintype.ofFinite ι
  classical
  refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
  have := congrArg (fun f : Dual K (ι → K) ↦ f (Pi.single i 1)) hg
  simpa [Finset.sum_apply, Pi.single_apply, hi] using this
variable {F : Type*} [Field F] [Algebra K F]
omit [NumberField K] in
theorem prod_proj_div_iSup_le_one [Fintype ι] (W : AbsoluteValue F ℝ)
    (v : AbsoluteValue K ℝ) [W.LiesOver v] (x : ι → K) :
    ∏ i, W ((LinearMap.proj i : Dual F (ι → F)) fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j) ≤ 1 := by
  refine Finset.prod_le_one (fun i _ ↦ div_nonneg (W.nonneg _)
    (Real.iSup_nonneg fun j ↦ v.nonneg _)) fun i _ ↦ ?_
  rw [LinearMap.proj_apply, AbsoluteValue.apply_algebraMap_of_liesOver (v := v) W]
  exact div_le_one_of_le₀ (le_ciSup_of_le (Finite.bddAbove_range _) i le_rfl)
    (Real.iSup_nonneg fun j ↦ v.nonneg _)
theorem approxProd_le_approxProd_of_subset [Fintype ι] {Sinf Sinf' : Finset (InfinitePlace K)}
    {Sfin Sfin' : Finset (FinitePlace K)} (hinf : Sinf ⊆ Sinf') (hfin : Sfin ⊆ Sfin')
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) {L L' : AbsoluteValue K ℝ → ι → Dual F (ι → F)}
    (hLinf : ∀ v ∈ Sinf, L' v.1 = L v.1) (hLfin : ∀ v ∈ Sfin, L' v.1 = L v.1) (x : ι → K)
    (hnewInf : ∀ v ∈ Sinf', v ∉ Sinf →
      ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) ≤ 1)
    (hnewFin : ∀ v ∈ Sfin', v ∉ Sfin →
      ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) ≤ 1) :
    approxProd Sinf' Sfin' w L' x ≤ approxProd Sinf Sfin w L x := by
  classical
  have hfac : ∀ (v : AbsoluteValue K ℝ) (M : ι → Dual F (ι → F)),
      (0 : ℝ) ≤ ∏ i, w v (M i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) := fun v M ↦
    Finset.prod_nonneg fun i _ ↦ div_nonneg (AbsoluteValue.nonneg _ _)
      (Real.iSup_nonneg fun j ↦ v.nonneg _)
  have e1 : ∏ v ∈ Sinf, (∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j)) ^ v.mult = ∏ v ∈ Sinf, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j)) ^ v.mult := Finset.prod_congr rfl fun v hv ↦ by rw [hLinf v hv]
  have e2 : ∏ v ∈ Sfin, ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) =
      ∏ v ∈ Sfin, ∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) :=
    Finset.prod_congr rfl fun v hv ↦ by rw [hLfin v hv]
  unfold approxProd
  rw [← Finset.prod_sdiff hinf, ← Finset.prod_sdiff hfin, e1, e2]
  have h1 : ∏ v ∈ Sinf' \ Sinf,
      (∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) ^ v.mult ≤ 1 :=
    Finset.prod_le_one (fun v _ ↦ pow_nonneg (hfac _ _) _) fun v hv ↦
      pow_le_one₀ (hfac _ _) (hnewInf v (Finset.mem_sdiff.1 hv).1 (Finset.mem_sdiff.1 hv).2)
  have h2 : ∏ v ∈ Sfin' \ Sfin,
      ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) ≤ 1 :=
    Finset.prod_le_one (fun v _ ↦ hfac _ _) fun v hv ↦
      hnewFin v (Finset.mem_sdiff.1 hv).1 (Finset.mem_sdiff.1 hv).2
  have h3 : 0 ≤ ∏ v ∈ Sinf, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j)) ^ v.mult := Finset.prod_nonneg fun v _ ↦ pow_nonneg (hfac _ _) _
  have h4 : 0 ≤ ∏ v ∈ Sfin, ∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
      ⨆ j, v (x j) := Finset.prod_nonneg fun v _ ↦ hfac _ _
  calc _ ≤ (1 * ∏ v ∈ Sinf, (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
        ⨆ j, v (x j)) ^ v.mult) * (1 * ∏ v ∈ Sfin, ∏ i, w v.1 (L v.1 i fun j ↦
          algebraMap K F (x j)) / ⨆ j, v (x j)) := by
        gcongr
        · exact mul_nonneg (Finset.prod_nonneg fun v _ ↦ hfac _ _) h4
    _ = _ := by rw [one_mul, one_mul]
theorem exists_finset_superset_forall_approxProd_le [Fintype ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) :
    ∃ Sfin' : Finset (FinitePlace K), Sfin ⊆ Sfin' ∧
      (∀ x : ι → K, x ≠ 0 → ∃ t : K, t ≠ 0 ∧
        ∀ v : FinitePlace K, v ∉ Sfin' → ⨆ i, v ((t • x) i) = 1) ∧
      ∃ L' : AbsoluteValue K ℝ → ι → Dual K (ι → K),
        (∀ v ∈ Sinf, L' v.1 = L v.1) ∧ (∀ v ∈ Sfin, L' v.1 = L v.1) ∧
        (∀ w : InfinitePlace K, LinearIndependent K (L' w.1)) ∧
        (∀ v ∈ Sfin', LinearIndependent K (L' v.1)) ∧
        ∀ x : ι → K,
          approxProd Finset.univ Sfin' (fun v ↦ v) L' x ≤ approxProd Sinf Sfin (fun v ↦ v) L x := by
  classical
  obtain ⟨Sfin', hsub, hprim⟩ := exists_finset_superset_forall_exists_iSup_eq_one Sfin
  set P : Set (AbsoluteValue K ℝ) := (fun w : InfinitePlace K ↦ w.1) '' (Sinf : Set _) ∪
    (fun v : FinitePlace K ↦ v.1) '' (Sfin : Set _) with hP
  set L' : AbsoluteValue K ℝ → ι → Dual K (ι → K) := fun v ↦
    if v ∈ P then L v else fun i ↦ LinearMap.proj i with hL'
  have hPI : ∀ w : InfinitePlace K, w.1 ∈ P ↔ w ∈ Sinf := by
    intro w
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨w, h, rfl⟩⟩
    rcases h with ⟨w', hw', h⟩ | ⟨v, -, h⟩
    · rwa [← Subtype.ext h]
    · exact absurd h.symm (InfinitePlace.coe_ne_coe w v)
  have hPF : ∀ v : FinitePlace K, v.1 ∈ P ↔ v ∈ Sfin := by
    intro v
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨v, h, rfl⟩⟩
    rcases h with ⟨w, -, h⟩ | ⟨v', hv', h⟩
    · exact absurd h (InfinitePlace.coe_ne_coe w v)
    · rwa [← Subtype.ext h]
  have hL'I : ∀ w : InfinitePlace K, L' w.1 = if w ∈ Sinf then L w.1 else
      fun i ↦ LinearMap.proj i := fun w ↦ by simp only [hL', hPI]
  have hL'F : ∀ v : FinitePlace K, L' v.1 = if v ∈ Sfin then L v.1 else
      fun i ↦ LinearMap.proj i := fun v ↦ by simp only [hL', hPF]
  refine ⟨Sfin', hsub, fun x hx ↦ hprim x hx, L', fun v hv ↦ by simp [hL'I, hv],
    fun v hv ↦ by simp [hL'F, hv], fun w ↦ ?_, fun v _ ↦ ?_, fun x ↦ ?_⟩
  · rw [hL'I]
    split_ifs with hw
    · exact hLInf w hw
    · exact linearIndependent_proj
  · rw [hL'F]
    split_ifs with hv
    · exact hLFin v hv
    · exact linearIndependent_proj
  · refine approxProd_le_approxProd_of_subset (Finset.subset_univ _) hsub _
      (fun v hv ↦ by simp [hL'I, hv]) (fun v hv ↦ by simp [hL'F, hv]) x
      (fun v _ hv ↦ ?_) (fun v _ hv ↦ ?_)
    · have := AbsoluteValue.liesOver_self v.1
      simp only [hL'I, hv, ↓reduceIte]
      exact prod_proj_div_iSup_le_one (F := K) _ v.1 x
    · have := AbsoluteValue.liesOver_self v.1
      simp only [hL'F, hv, ↓reduceIte]
      exact prod_proj_div_iSup_le_one (F := K) _ v.1 x
omit [NumberField K] in
private theorem log_prod_div_eq {W V κ : Type*} [Fintype W] [Fintype κ] (S : Finset V)
    (m : W → ℕ) (a : W → κ → ℝ) (s : W → ℝ) (b : V → κ → ℝ) (t : V → ℝ)
    (ha : ∀ w i, 0 < a w i) (hs : ∀ w, 0 < s w) (hb : ∀ v ∈ S, ∀ i, 0 < b v i)
    (ht : ∀ v ∈ S, 0 < t v) :
    Real.log ((∏ w, (∏ i, a w i / s w) ^ m w) * ∏ v ∈ S, ∏ i, b v i / t v) =
      (∑ w, (m w : ℝ) * ∑ i, Real.log (a w i) + ∑ v ∈ S, ∑ i, Real.log (b v i)) -
        Fintype.card κ * (∑ w, (m w : ℝ) * Real.log (s w) + ∑ v ∈ S, Real.log (t v)) := by
  have hfa : ∀ w, 0 < ∏ i, a w i / s w := fun w ↦
    Finset.prod_pos fun i _ ↦ div_pos (ha w i) (hs w)
  have hfb : ∀ v ∈ S, 0 < ∏ i, b v i / t v := fun v hv ↦
    Finset.prod_pos fun i _ ↦ div_pos (hb v hv i) (ht v hv)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (hfa w).ne')
      (Finset.prod_ne_zero_iff.2 fun v hv ↦ (hfb v hv).ne'),
    Real.log_prod (fun w _ ↦ pow_ne_zero _ (hfa w).ne'),
    Real.log_prod (fun v hv ↦ (hfb v hv).ne')]
  have e1 : ∀ w, Real.log ((∏ i, a w i / s w) ^ m w) =
      m w * ∑ i, Real.log (a w i) - Fintype.card κ * (m w * Real.log (s w)) := by
    intro w
    rw [Real.log_pow, Real.log_prod fun i _ ↦ (div_pos (ha w i) (hs w)).ne']
    simp only [Real.log_div (ha w _).ne' (hs w).ne', Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have e2 : ∀ v ∈ S, Real.log (∏ i, b v i / t v) =
      ∑ i, Real.log (b v i) - Fintype.card κ * Real.log (t v) := by
    intro v hv
    rw [Real.log_prod fun i _ ↦ (div_pos (hb v hv i) (ht v hv)).ne']
    simp only [Real.log_div (hb v hv _).ne' (ht v hv).ne', Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun w _ ↦ e1 w, Finset.sum_congr rfl e2, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring
theorem approxProd_univ_self_eq [Fintype ι] (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (y : ι → K) :
    approxProd Finset.univ Sfin (fun v ↦ v) L y =
      (∏ w : InfinitePlace K, (∏ i, w (L w.1 i y) / ⨆ j, w (y j)) ^ w.mult) *
        ∏ v ∈ Sfin, ∏ i, v (L v.1 i y) / ⨆ j, v (y j) := by
  simp only [approxProd, Algebra.algebraMap_self, RingHom.id_apply]
  rfl
theorem approxProd_univ_self_pos [Fintype ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {y : ι → K} (hy : y ≠ 0)
    (hLI : ∀ (w : InfinitePlace K) i, L w.1 i y ≠ 0) (hLF : ∀ v ∈ Sfin, ∀ i, L v.1 i y ≠ 0) :
    0 < approxProd Finset.univ Sfin (fun v ↦ v) L y := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy
  have hpos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ i, v (y i) := fun v ↦
    lt_of_lt_of_le (v.pos hi₀) (le_ciSup_of_le (Finite.bddAbove_range _) i₀ le_rfl)
  rw [approxProd_univ_self_eq]
  refine mul_pos (Finset.prod_pos fun w _ ↦ pow_pos (Finset.prod_pos fun i _ ↦
    div_pos (w.pos_iff.2 (hLI w i)) (hpos w.1)) _) (Finset.prod_pos fun v hv ↦
    Finset.prod_pos fun i _ ↦ div_pos (FinitePlace.pos_iff.2 (hLF v hv i)) (hpos v.1))
theorem log_approxProd_eq [Fintype ι] {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {y : ι → K} (hy : y ≠ 0)
    (hprim : ∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v (y i) = 1)
    (hLI : ∀ (w : InfinitePlace K) i, L w.1 i y ≠ 0) (hLF : ∀ v ∈ Sfin, ∀ i, L v.1 i y ≠ 0) :
    Real.log (approxProd Finset.univ Sfin (fun v ↦ v) L y) =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L w.1 i y)) +
        ∑ v ∈ Sfin, ∑ i, Real.log (v (L v.1 i y))) - Fintype.card ι * logHeight y := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy
  have hpos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ i, v (y i) := fun v ↦
    lt_of_lt_of_le (v.pos hi₀) (le_ciSup_of_le (Finite.bddAbove_range _) i₀ le_rfl)
  have hposI : ∀ w : InfinitePlace K, 0 < ⨆ i, w (y i) := fun w ↦ hpos w.1
  have hposF : ∀ v : FinitePlace K, 0 < ⨆ i, v (y i) := fun v ↦ hpos v.1
  have hH : logHeight y = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ i, w (y i)) +
      ∑ v ∈ Sfin, Real.log (⨆ i, v (y i)) := by
    rw [logHeight_eq_log_mulHeight, mulHeight_eq_prod_of_forall_iSup_eq_one hy hprim,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ (hposI w).ne')
        (Finset.prod_ne_zero_iff.2 fun v _ ↦ (hposF v).ne'),
      Real.log_prod (fun w _ ↦ pow_ne_zero _ (hposI w).ne'),
      Real.log_prod (fun v _ ↦ (hposF v).ne')]
    simp only [Real.log_pow]
  rw [approxProd_univ_self_eq, hH]
  exact log_prod_div_eq (W := InfinitePlace K) (V := FinitePlace K) (κ := ι) Sfin
    (fun w : InfinitePlace K ↦ w.mult) (fun (w : InfinitePlace K) (i : ι) ↦ w (L w.1 i y))
    (fun w : InfinitePlace K ↦ ⨆ j, w (y j)) (fun (v : FinitePlace K) (i : ι) ↦ v (L v.1 i y))
    (fun v : FinitePlace K ↦ ⨆ j, v (y j)) (fun w i ↦ w.pos_iff.2 (hLI w i)) hposI
    (fun v hv i ↦ FinitePlace.pos_iff.2 (hLF v hv i)) (fun v _ ↦ hposF v)
omit [NumberField K] in
private theorem finite_setOf_forall_notMem_eq_zero {α κ : Type*} [Finite κ] {P : Set α}
    (hP : P.Finite) (G : Finset ℝ) :
    {c : α → κ → ℝ | (∀ v ∉ P, ∀ i, c v i = 0) ∧ ∀ v ∈ P, ∀ i, c v i ∈ G}.Finite := by
  have : Finite P := hP.to_subtype
  refine Set.Finite.of_finite_image (f := fun c (v : P) (i : κ) ↦ c v i) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ : P ↦ Set.univ.pi fun _ : κ ↦ (G : Set ℝ))
      fun v ↦ Set.Finite.pi fun i ↦ G.finite_toSet).subset ?_
    rintro _ ⟨c, ⟨-, hc⟩, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe]
    exact fun v i ↦ hc v v.2 i
  · intro c hc c' hc' h
    funext v i
    by_cases hv : v ∈ P
    · exact congrFun (congrFun h ⟨v, hv⟩) i
    · rw [hc.1 v hv i, hc'.1 v hv i]
omit [NumberField K] in
private theorem rpow_div_log_eq {Q a : ℝ} (hQ : 1 < Q) (ha : 0 < a) :
    Q ^ (Real.log a / Real.log Q) = a := by
  rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ (Real.log_pos hQ).ne',
    Real.exp_log ha]
theorem exists_finset_forall_exists_smul_mem_approxDomain [Fintype ι]
    (Sfin : Finset (FinitePlace K))
    (hS : ∀ x : ι → K, x ≠ 0 → ∃ t : K, t ≠ 0 ∧
      ∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v ((t • x) i) = 1)
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒞 : Finset (AbsoluteValue K ℝ → ι → ℝ), (∀ c ∈ 𝒞, approxWeight Sfin c ≤ -ε / 2) ∧
      ∃ Q₀ : ℝ, ∀ x : ι → K, x ≠ 0 →
        (∀ (w : InfinitePlace K) (i : ι), L w.1 i x ≠ 0) → (∀ v ∈ Sfin, ∀ i, L v.1 i x ≠ 0) →
        approxProd Finset.univ Sfin (fun v ↦ v) L x ≤
          mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        Q₀ ≤ mulHeight x →
        ∃ c ∈ 𝒞, ∃ t : K, t ≠ 0 ∧ t • x ∈ approxDomain Sfin L c (mulHeight x) := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_forall_logHeight₁_apply_smul_le Sfin L
  set n : ℕ := Fintype.card ι with hn
  set D : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) + Sfin.card with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * n * D / ε < N := exists_nat_gt _
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hnD : n * D / N ≤ ε / 2 := by
    rw [div_le_iff₀ hN0]
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  set G : Finset ℝ := (Finset.Icc (-(2 * N : ℤ)) (2 * N)).image fun k : ℤ ↦ (k : ℝ) / N with hG
  set P : Set (AbsoluteValue K ℝ) := Set.range (fun w : InfinitePlace K ↦ w.1) ∪
    (fun v : FinitePlace K ↦ v.1) '' (Sfin : Set (FinitePlace K)) with hP
  have hPfin : P.Finite := (Set.finite_range _).union (Sfin.finite_toSet.image _)
  set 𝒞' : Set (AbsoluteValue K ℝ → ι → ℝ) := {c | ((∀ v ∉ P, ∀ i, c v i = 0) ∧
    ∀ v ∈ P, ∀ i, c v i ∈ G) ∧ approxWeight Sfin c ≤ -ε / 2} with h𝒞'
  have h𝒞 : 𝒞'.Finite := (finite_setOf_forall_notMem_eq_zero hPfin G).subset fun c hc ↦ hc.1
  refine ⟨h𝒞.toFinset, fun c hc ↦ (h𝒞.mem_toFinset.1 hc).2, max 2 (Real.exp C), ?_⟩
  intro x hx hLI hLF happ hQ
  set Q : ℝ := mulHeight x with hQdef
  have hQ1 : 1 < Q := by linarith [le_trans (le_max_left _ _) hQ]
  have hlogQ : C ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_trans (le_max_right _ _) hQ
  have hlogQpos : 0 < Real.log Q := Real.log_pos hQ1
  obtain ⟨t₁, ht₁, hprim₁⟩ := hS x hx
  have hx' : t₁ • x ≠ 0 := smul_ne_zero ht₁ hx
  obtain ⟨u, hu0, huS, hHI, hHF⟩ := hC (t₁ • x) hx' hprim₁
  set s : K := u * t₁ with hsdef
  have hs : s ≠ 0 := mul_ne_zero hu0 ht₁
  have hyx : u • t₁ • x = s • x := smul_smul u t₁ x
  rw [hyx] at hHI hHF
  have hlogx' : logHeight (t₁ • x) = Real.log Q := by
    rw [logHeight_smul_eq_logHeight x ht₁, logHeight_eq_log_mulHeight]
  rw [hlogx'] at hHI hHF
  have hprim : ∀ v : FinitePlace K, v ∉ Sfin → ⨆ i, v ((s • x) i) = 1 := by
    intro v hv
    have : ∀ i, v ((s • x) i) = v ((t₁ • x) i) := fun i ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, hsdef, mul_assoc, map_mul, huS v hv, one_mul]
    simp only [this]
    exact hprim₁ v hv
  have hsx : s • x ≠ 0 := smul_ne_zero hs hx
  have hLIy : ∀ (w : InfinitePlace K) i, L w.1 i (s • x) ≠ 0 := fun w i ↦ by
    rw [map_smul, smul_eq_mul]; exact mul_ne_zero hs (hLI w i)
  have hLFy : ∀ v ∈ Sfin, ∀ i, L v.1 i (s • x) ≠ 0 := fun v hv i ↦ by
    rw [map_smul, smul_eq_mul]; exact mul_ne_zero hs (hLF v hv i)
  have hbI : ∀ (w : InfinitePlace K) i, |Real.log (w (L w.1 i (s • x)))| ≤ Real.log Q + C := by
    intro w i
    refine le_trans ?_ ((w.abs_mult_mul_log_le_logHeight₁ (hLIy w i)).trans (hHI w i))
    rw [abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast w.mult_pos)
  have hbF : ∀ v ∈ Sfin, ∀ i, |Real.log (v (L v.1 i (s • x)))| ≤ Real.log Q + C := fun v hv i ↦
    (v.abs_log_le_logHeight₁ (hLFy v hv i)).trans (hHF v hv i)
  have hratio : ∀ a : ℝ, |Real.log a| ≤ Real.log Q + C → |Real.log a / Real.log Q| ≤ 2 := by
    intro a ha
    rw [abs_div, abs_of_pos hlogQpos, div_le_iff₀ hlogQpos]
    linarith
  have hround : ∀ r : ℝ, r ≤ (⌈N * r⌉ : ℝ) / N ∧ (⌈N * r⌉ : ℝ) / N ≤ r + 1 / N := by
    intro r
    constructor
    · rw [le_div_iff₀ hN0, mul_comm]; exact Int.le_ceil _
    · rw [div_le_iff₀ hN0, add_mul, one_div, inv_mul_cancel₀ hN0.ne', mul_comm]
      exact (Int.ceil_lt_add_one _).le
  have hgrid : ∀ r : ℝ, |r| ≤ 2 → (⌈N * r⌉ : ℝ) / N ∈ G := by
    intro r hr
    rw [abs_le] at hr
    refine Finset.mem_image.2 ⟨⌈N * r⌉, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
    · rw [Int.le_ceil_iff]
      push_cast; nlinarith
    · refine Int.ceil_le.2 ?_
      push_cast; nlinarith
  set g : AbsoluteValue K ℝ → ι → ℝ := fun v i ↦
    (⌈N * (Real.log (v (L v i (s • x))) / Real.log Q)⌉ : ℝ) / N with hg
  set c : AbsoluteValue K ℝ → ι → ℝ := fun v i ↦ if v ∈ P then g v i else 0 with hc
  have hcI : ∀ (w : InfinitePlace K) i, c w.1 i = g w.1 i := fun w i ↦
    ite_eq_left_iff.2 fun h ↦ absurd (Or.inl ⟨w, rfl⟩) h
  have hcF : ∀ v ∈ Sfin, ∀ i, c v.1 i = g v.1 i := fun v hv i ↦
    ite_eq_left_iff.2 fun h ↦ absurd (Or.inr ⟨v, hv, rfl⟩) h
  have hsum : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L w.1 i (s • x))) +
      ∑ v ∈ Sfin, ∑ i, Real.log (v (L v.1 i (s • x))) ≤ -ε * Real.log Q := by
    have h1 := log_approxProd_eq hsx hprim hLIy hLFy
    have h2 : approxProd Finset.univ Sfin (fun v ↦ v) L (s • x) =
        approxProd Finset.univ Sfin (fun v ↦ v) L x :=
      approxProd_smul Finset.univ Sfin (fun v ↦ v) (fun v _ ↦ AbsoluteValue.liesOver_self v.1)
        (fun v _ ↦ AbsoluteValue.liesOver_self v.1) L x hs
    have h3 : Real.log (approxProd Finset.univ Sfin (fun v ↦ v) L (s • x)) ≤
        (-(n : ℝ) - ε) * Real.log Q := by
      rw [← Real.log_rpow (by linarith)]
      exact Real.log_le_log (approxProd_univ_self_pos hsx hLIy hLFy) (h2 ▸ happ)
    rw [h1, logHeight_smul_eq_logHeight x hs, logHeight_eq_log_mulHeight] at h3
    linarith
  have hwt : approxWeight Sfin c ≤ -ε / 2 := by
    have hle : approxWeight Sfin c ≤
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ i, (Real.log (w (L w.1 i (s • x))) / Real.log Q + 1 / N) +
        ∑ v ∈ Sfin, ∑ i, (Real.log (v (L v.1 i (s • x))) / Real.log Q + 1 / N) := by
      unfold approxWeight
      simp only [hcI]
      rw [Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun i _ ↦ hcF v hv i]
      gcongr with w _ i _ v _ i _
      · exact (hround _).2
      · exact (hround _).2
    have heq : ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ i, (Real.log (w (L w.1 i (s • x))) / Real.log Q + 1 / N) +
        ∑ v ∈ Sfin, ∑ i, (Real.log (v (L v.1 i (s • x))) / Real.log Q + 1 / N) =
        (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L w.1 i (s • x))) +
          ∑ v ∈ Sfin, ∑ i, Real.log (v (L v.1 i (s • x)))) / Real.log Q + n * D / N := by
      have e1 : ∀ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ i, (Real.log (w (L w.1 i (s • x))) / Real.log Q + 1 / N) =
          (w.mult * ∑ i, Real.log (w (L w.1 i (s • x)))) / Real.log Q + n / N * w.mult := by
        intro w
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← hn]
        ring
      have e2 : ∀ v : FinitePlace K,
          ∑ i, (Real.log (v (L v.1 i (s • x))) / Real.log Q + 1 / N) =
          (∑ i, Real.log (v (L v.1 i (s • x)))) / Real.log Q + n / N := by
        intro v
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← hn]
        ring
      rw [Finset.sum_congr rfl fun w _ ↦ e1 w, Finset.sum_congr rfl fun v _ ↦ e2 v,
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hD]
      ring
    have hdiv : (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L w.1 i (s • x))) +
          ∑ v ∈ Sfin, ∑ i, Real.log (v (L v.1 i (s • x)))) / Real.log Q ≤ -ε := by
      rw [div_le_iff₀ hlogQpos]; linarith
    linarith
  refine ⟨c, h𝒞.mem_toFinset.2 ⟨⟨fun v hv i ↦ ite_eq_right_iff.2 fun h ↦ absurd h hv,
    fun v hv i ↦ ?_⟩, hwt⟩, s, hs,
    fun w i ↦ ?_, fun v hv i ↦ ?_, fun v hv j ↦ ?_⟩
  · simp only [hc, hv, ↓reduceIte]
    rcases hv with ⟨w, rfl⟩ | ⟨v, hv, rfl⟩
    · exact hgrid _ (hratio _ (hbI w i))
    · exact hgrid _ (hratio _ (hbF v hv i))
  · rw [hcI]
    calc w (L w.1 i (s • x)) = Q ^ (Real.log (w (L w.1 i (s • x))) / Real.log Q) :=
          (rpow_div_log_eq hQ1 (w.pos_iff.2 (hLIy w i))).symm
      _ ≤ Q ^ g w.1 i := Real.rpow_le_rpow_of_exponent_le hQ1.le (hround _).1
  · rw [hcF v hv]
    calc v (L v.1 i (s • x)) = Q ^ (Real.log (v (L v.1 i (s • x))) / Real.log Q) :=
          (rpow_div_log_eq hQ1 (FinitePlace.pos_iff.2 (hLFy v hv i))).symm
      _ ≤ Q ^ g v.1 i := Real.rpow_le_rpow_of_exponent_le hQ1.le (hround _).1
  · rw [← hprim v hv]
    exact le_ciSup_of_le (Finite.bddAbove_range _) j le_rfl
theorem exists_forall_approxProd_le_imp [Fintype ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Sfin' : Finset (FinitePlace K), Sfin ⊆ Sfin' ∧
      ∃ L' : AbsoluteValue K ℝ → ι → Dual K (ι → K),
        (∀ v ∈ Sinf, L' v.1 = L v.1) ∧ (∀ v ∈ Sfin, L' v.1 = L v.1) ∧
        (∀ w : InfinitePlace K, LinearIndependent K (L' w.1)) ∧
        (∀ v ∈ Sfin', LinearIndependent K (L' v.1)) ∧
        ∃ 𝒞 : Finset (AbsoluteValue K ℝ → ι → ℝ), (∀ c ∈ 𝒞, approxWeight Sfin' c ≤ -ε / 2) ∧
          ∃ Q₀ : ℝ, ∀ x : ι → K, x ≠ 0 →
            approxProd Sinf Sfin (fun v ↦ v) L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
            Q₀ ≤ mulHeight x →
            (∃ (w : InfinitePlace K) (i : ι), L' w.1 i x = 0) ∨
              (∃ v ∈ Sfin', ∃ i, L' v.1 i x = 0) ∨
              ∃ c ∈ 𝒞, ∃ t : K, t ≠ 0 ∧ t • x ∈ approxDomain Sfin' L' c (mulHeight x) := by
  obtain ⟨Sfin', hsub, hprim, L', hLI, hLF, hIndI, hIndF, hle⟩ :=
    exists_finset_superset_forall_approxProd_le Sinf Sfin L hLInf hLFin
  obtain ⟨𝒞, h𝒞, Q₀, hQ₀⟩ := exists_finset_forall_exists_smul_mem_approxDomain Sfin' hprim L' hε
  refine ⟨Sfin', hsub, L', hLI, hLF, hIndI, hIndF, 𝒞, h𝒞, Q₀, fun x hx happ hQ ↦ ?_⟩
  by_cases hI : ∃ (w : InfinitePlace K) (i : ι), L' w.1 i x = 0
  · exact Or.inl hI
  by_cases hF : ∃ v ∈ Sfin', ∃ i, L' v.1 i x = 0
  · exact Or.inr (Or.inl hF)
  push Not at hI hF
  exact Or.inr (Or.inr (hQ₀ x hx hI hF ((hle x).trans happ) hQ))
end NumberField
end

-- ArithmeticHeights.Northcott
section
namespace Height
private lemma pair_eq_comp {α ι : Type*} (x : ι → α) (i j : ι) : ![x i, x j] = x ∘ ![i, j] := by
  funext k
  fin_cases k <;> rfl
variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
lemma mulHeight₁_div_le_mulHeight (x : ι → K) (i j : ι) :
    mulHeight₁ (x i / x j) ≤ mulHeight x := by
  rw [mulHeight₁_div_eq_mulHeight, pair_eq_comp]
  exact mulHeight_comp_le _ x
end Height
namespace Projectivization
open Height
section Rep
variable {K : Type*} [Field K] {ι : Type*}
lemma exists_rep_apply_eq_one_of_ne_zero (x : Projectivization K (ι → K)) {i : ι}
    (hi : x.rep i ≠ 0) :
    ∃ (v : ι → K) (hv : v ≠ 0), v i = 1 ∧ (∀ j, v j = x.rep j / x.rep i) ∧ mk K v hv = x := by
  refine ⟨(x.rep i)⁻¹ • x.rep, smul_ne_zero (inv_ne_zero hi) x.rep_nonzero,
    inv_mul_cancel₀ hi, fun j ↦ (div_eq_inv_mul _ _).symm, ?_⟩
  conv_rhs => rw [← x.mk_rep]
  exact (mk_eq_mk_iff' K _ _ _ x.rep_nonzero).mpr ⟨_, rfl⟩
lemma exists_rep_apply_eq_one (x : Projectivization K (ι → K)) :
    ∃ (v : ι → K) (hv : v ≠ 0) (i : ι), v i = 1 ∧ (∀ j, v j = x.rep j / x.rep i) ∧
      mk K v hv = x :=
  let ⟨i, hi⟩ := Function.ne_iff.mp x.rep_nonzero
  let ⟨v, hv, h1, hratio, hmk⟩ := exists_rep_apply_eq_one_of_ne_zero x hi
  ⟨v, hv, i, h1, hratio, hmk⟩
end Rep
variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
variable [Northcott (mulHeight₁ (K := K))]
theorem finite_setOfPred_mulHeight_le (B : ℝ) :
    {x : Projectivization K (ι → K) | mulHeight x ≤ B}.Finite := by
  have hpi : {v : ι → K | ∀ i, mulHeight₁ (v i) ≤ B}.Finite :=
    (Set.Finite.pi fun _ : ι ↦ Northcott.finite_le (h := mulHeight₁ (K := K)) B).subset
      fun v hv i _ ↦ hv i
  have hsub : (Subtype.val ⁻¹' {v : ι → K | ∀ i, mulHeight₁ (v i) ≤ B} :
      Set {w : ι → K // w ≠ 0}).Finite :=
    hpi.preimage Subtype.val_injective.injOn
  refine (hsub.image (mk' K)).subset ?_
  rintro x hx
  obtain ⟨v, hv, i₀, hi₀, -, rfl⟩ := exists_rep_apply_eq_one x
  refine ⟨⟨v, hv⟩, fun i ↦ ?_, rfl⟩
  have h := mulHeight₁_div_le_mulHeight v i i₀
  rw [hi₀, div_one] at h
  exact h.trans (by rwa [← mulHeight_mk hv])
instance instNorthcottMulHeight : Northcott (mulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOfPred_mulHeight_le
instance instNorthcottLogHeight : Northcott (logHeight (K := K) (ι := ι)) := by
  rw [show logHeight (K := K) (ι := ι) = Real.log ∘ mulHeight from
    funext logHeight_eq_log_mulHeight]
  exact Northcott.comp_of_bddAbove _ _ fun B ↦
    bddAbove_def.mpr ⟨Real.exp B, fun _ ↦ Real.le_exp_of_log_le⟩
section Examples
end Examples
end Projectivization
end

-- DiophantineApproximation.SubspaceTheorem
section
open Finset Height Module
namespace NumberField
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
variable [hpr : Fact (∀ (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nontrivial I]
    (S : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → I → Dual K (I → K))
    (c : AbsoluteValue K ℝ → I → ℝ),
    (∀ v : InfinitePlace K, LinearIndependent K (L v.1)) →
    (∀ v ∈ S, LinearIndependent K (L v.1)) →
    (∑ v : InfinitePlace K, v.mult * ∑ i, c v.1 i) + ∑ v ∈ S, ∑ i, c v.1 i < 0 →
    let D := fun Q : ℝ ↦ {x : I → K | (∀ (v : InfinitePlace K) i, v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
      (∀ v ∈ S, ∀ i, v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
      ∀ v : FinitePlace K, v ∉ S → ∀ i, v (x i) ≤ 1}
    ∃ T : Finset (Submodule K (I → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∃ Q₀ : ℝ, ∀ Q ≥ Q₀, ∃ W ∈ T, D Q ⊆ W)]
include hpr
open scoped Classical in
theorem exists_finset_submodule_of_approxProd_le [Nontrivial ι]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent K (L v.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin (fun v ↦ v) L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  obtain ⟨Sfin', hsub, L', hLI, hLF, hIndI, hIndF, 𝒞, h𝒞, Qstart, hQstart⟩ :=
    exists_forall_approxProd_le_imp Sinf Sfin L hLInf hLFin hε
  have hfam : ∀ c : AbsoluteValue K ℝ → ι → ℝ, ∃ (T : Finset (Submodule K (ι → K))) (Q : ℝ),
      c ∈ 𝒞 → ((∀ W ∈ T, W ≠ ⊤) ∧ ∀ Q' ≥ Q, ∃ W ∈ T, approxDomain Sfin' L' c Q' ⊆ W) := by
    intro c
    by_cases hc : c ∈ 𝒞
    · obtain ⟨T, hT, Q, hQ⟩ := hpr.out K ι Sfin' L' c hIndI hIndF
        (lt_of_le_of_lt (h𝒞 c hc) (by linarith))
      exact ⟨T, Q, fun _ ↦ ⟨hT, hQ⟩⟩
    · exact ⟨∅, 0, fun h ↦ absurd h hc⟩
  choose Tc Qc hTc using hfam
  obtain ⟨Qmax, hQmax⟩ := (𝒞.image Qc).exists_le
  set Q₀ : ℝ := max Qstart Qmax with hQ₀
  set Kinf : Finset (Submodule K (ι → K)) :=
    (Finset.univ : Finset (InfinitePlace K × ι)).image
      fun p ↦ LinearMap.ker (L' p.1.1 p.2) with hKinf
  set Kfin : Finset (Submodule K (ι → K)) :=
    (Sfin' ×ˢ (Finset.univ : Finset ι)).image fun p ↦ LinearMap.ker (L' p.1.1 p.2) with hKfin
  have hNor : {P : Projectivization K (ι → K) | Projectivization.mulHeight P ≤ Q₀}.Finite :=
    Projectivization.finite_setOfPred_mulHeight_le Q₀
  set Tsmall : Finset (Submodule K (ι → K)) :=
    (hNor.image Projectivization.submodule).toFinset with hTsmall
  refine ⟨Kinf ∪ Kfin ∪ Tsmall ∪ 𝒞.biUnion Tc, ?_, ?_⟩
  · intro W hW
    simp only [Finset.mem_union, Finset.mem_biUnion] at hW
    rcases hW with ((hW | hW) | hW) | ⟨c, hc, hW⟩
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hW
      exact fun h ↦ (hIndI p.1).ne_zero p.2 (LinearMap.ker_eq_top.1 h)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hW
      exact fun h ↦ (hIndF p.1 (Finset.mem_product.1 hp).1).ne_zero p.2 (LinearMap.ker_eq_top.1 h)
    · rw [hTsmall, Set.Finite.mem_toFinset] at hW
      obtain ⟨P, -, rfl⟩ := hW
      intro h
      have h1 : finrank K (P.submodule) = 1 := by
        rw [Projectivization.submodule_eq]
        exact finrank_span_singleton P.rep_nonzero
      rw [h] at h1
      have htop : finrank K (⊤ : Submodule K (ι → K)) = Fintype.card ι := by
        simp [finrank_top]
      have h2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card
      omega
    · exact (hTc c hc).1 W hW
  · intro x hx happ
    rcases le_or_gt (mulHeight x) Q₀ with hsmall | hlarge
    · refine ⟨(Projectivization.mk K x hx).submodule, ?_, ?_⟩
      · simp only [Finset.mem_union]
        refine Or.inl (Or.inr ?_)
        rw [hTsmall, Set.Finite.mem_toFinset]
        exact ⟨Projectivization.mk K x hx, by
          simpa [Projectivization.mulHeight_mk] using hsmall, rfl⟩
      · rw [Projectivization.submodule_mk]
        exact Submodule.mem_span_singleton_self x
    · have hQs : Qstart ≤ mulHeight x := le_trans (le_max_left _ _) hlarge.le
      rcases hQstart x hx happ hQs with ⟨w, i, h⟩ | ⟨v, hv, i, h⟩ | ⟨c, hc, t, ht, hmem⟩
      · exact ⟨LinearMap.ker (L' w.1 i), by
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(w, i), Finset.mem_univ _, rfl⟩))), h⟩
      · exact ⟨LinearMap.ker (L' v.1 i), by
          simp only [Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2
            ⟨(v, i), Finset.mem_product.2 ⟨hv, Finset.mem_univ _⟩, rfl⟩))), h⟩
      · have hQc : Qc c ≤ mulHeight x :=
          le_trans (le_trans (hQmax _ (Finset.mem_image.2 ⟨c, hc, rfl⟩)) (le_max_right _ _))
            hlarge.le
        obtain ⟨W, hWT, hWsub⟩ := (hTc c hc).2 (mulHeight x) hQc
        refine ⟨W, by
          simp only [Finset.mem_union, Finset.mem_biUnion]
          exact Or.inr ⟨c, hc, hWT⟩, ?_⟩
        have hxt : t • x ∈ W := hWsub hmem
        have := W.smul_mem t⁻¹ hxt
        rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this
end NumberField
end

open NumberField Module
open scoped Classical


theorem OMA.solution : OMA.R_mo_11212_R2.H3 := by
  intro h K _ _ I _ _ U S L hi hf ε he
  letI : Fact (∀ (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nontrivial I]
    (S : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → I → Dual K (I → K))
    (c : AbsoluteValue K ℝ → I → ℝ),
    (∀ v : InfinitePlace K, LinearIndependent K (L v.1)) →
    (∀ v ∈ S, LinearIndependent K (L v.1)) →
    (∑ v : InfinitePlace K, v.mult * ∑ i, c v.1 i) + ∑ v ∈ S, ∑ i, c v.1 i < 0 →
    let D := fun Q : ℝ ↦ {x : I → K | (∀ (v : InfinitePlace K) i, v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
      (∀ v ∈ S, ∀ i, v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
      ∀ v : FinitePlace K, v ∉ S → ∀ i, v (x i) ≤ 1}
    ∃ T : Finset (Submodule K (I → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∃ Q₀ : ℝ, ∀ Q ≥ Q₀, ∃ W ∈ T, D Q ⊆ W) := ⟨h⟩
  exact NumberField.exists_finset_submodule_of_approxProd_le U S L hi hf he
