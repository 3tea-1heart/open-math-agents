import FormalConjectures.Wikipedia.Transcendental
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/proofs/Transcendental.transcendental_gamma_one_div_two.lean
-- Original proof: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/933
-- This revision uses integral normalization and coefficientwise polynomial lifting.

/-
# Transcendence of `Γ(1/2) = √π`

We prove that `Real.Gamma (1 / 2)` is transcendental over `ℚ` by reducing to the transcendence of
`π * i` (Lindemann's theorem) using Mathlib's analytical part of Lindemann–Weierstrass together
with the fundamental theorem of symmetric polynomials and Vieta's formulas.
-/

open Polynomial Complex Finset

namespace OMAGammaHalf

private lemma complex_splits (p : ℂ[X]) : p.Splits := IsAlgClosed.splits p

private lemma card_aroots_int (q : ℤ[X]) : (q.aroots ℂ).card = q.natDegree := by
  have h1 : (q.map (algebraMap ℤ ℂ)).Splits := complex_splits _
  have h2 := h1.natDegree_eq_card_roots
  have hinj : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  rw [natDegree_map_eq_of_injective hinj] at h2
  exact h2.symm

private lemma symmetric_eval_monic_roots_mem_int
    {Q : ℤ[X]} (hQ : Q.Monic)
    {n : ℕ} (r : Fin n → ℂ)
    (hr : (univ.val.map r) = Q.aroots ℂ)
    (φ : MvPolynomial (Fin n) ℤ) (hφ : φ.IsSymmetric) :
    ∃ z : ℤ, MvPolynomial.aeval r φ = (z : ℂ) := by
  have hn : Q.natDegree = n := by
    have hcard : (Q.aroots ℂ).card = Q.natDegree := card_aroots_int Q
    rw [← hr, Multiset.card_map, card_val, card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  obtain ⟨P, hP⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) ℤ (n := n) (by simp)
    ⟨φ, (MvPolynomial.mem_symmetricSubalgebra φ).mpr hφ⟩
  have hPval : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i + 1)) P = φ := by
    have h := congr_arg Subtype.val hP
    rw [MvPolynomial.esymmAlgHom_apply] at h
    exact h
  let c : Fin n → ℤ := fun i => (-1 : ℤ) ^ ((i : ℕ) + 1) * Q.coeff (n - ((i : ℕ) + 1))
  have hesymm : ∀ i : Fin n,
      MvPolynomial.aeval r (MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1)) = (c i : ℂ) := by
    intro i
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hr]
    set Qc : ℂ[X] := Q.map (algebraMap ℤ ℂ)
    have hQc_monic : Qc.Monic := hQ.map (algebraMap ℤ ℂ)
    have hQc_deg : Qc.natDegree = n := by
      rw [natDegree_map_eq_of_injective Int.cast_injective, hn]
    have hQc_roots : Qc.roots.card = Qc.natDegree := (complex_splits Qc).natDegree_eq_card_roots.symm
    have hle : n - ((i : ℕ) + 1) ≤ Qc.natDegree := by omega
    have hvieta := coeff_eq_esymm_roots_of_card hQc_roots hle
    rw [hQc_monic.leadingCoeff, one_mul, hQc_deg] at hvieta
    have hsub : n - (n - ((i : ℕ) + 1)) = (i : ℕ) + 1 := by omega
    rw [hsub] at hvieta
    have hcoeff : Qc.coeff (n - ((i : ℕ) + 1)) = ((Q.coeff (n - ((i : ℕ) + 1)) : ℤ) : ℂ) := by
      simp [Qc]
    rw [hcoeff] at hvieta
    simp only [c, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    change Qc.roots.esymm ((i : ℕ) + 1) = _
    rw [hvieta, ← mul_assoc, ← mul_pow]
    simp
  refine ⟨MvPolynomial.eval c P, ?_⟩
  rw [← hPval]
  have hcomp : (MvPolynomial.aeval r).comp
      (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))) =
      MvPolynomial.aeval (fun i : Fin n => (c i : ℂ)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [hesymm i]
  have h1 := AlgHom.congr_fun hcomp P
  simp only [AlgHom.comp_apply] at h1
  rw [h1]
  have h2 : ∀ R : MvPolynomial (Fin n) ℤ,
      MvPolynomial.aeval (fun i : Fin n => (c i : ℂ)) R =
      ((MvPolynomial.eval c R : ℤ) : ℂ) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  exact h2 P

-- Normalization differs from root scaling by a nonzero constant factor.
-- Taking roots as a multiset keeps multiplicities, including for repeated roots.
private lemma normalized_aroots {f : ℤ[X]} (hf : f ≠ 0) :
    f.integralNormalization.aroots ℂ =
      (f.aroots ℂ).map (fun r => (f.leadingCoeff : ℂ) * r) := by
  have hL : algebraMap ℤ ℂ f.leadingCoeff ≠ 0 :=
    Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)
  unfold aroots
  rw [← roots_C_mul _ hL, mul_comm, ← Polynomial.map_C, ← Polynomial.map_mul,
      integralNormalization_mul_C_leadingCoeff, map_scaleRoots _ _ _ hL]
  exact roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hL)

private lemma exists_fin_indexing (s : Multiset ℂ) :
    ∃ r : Fin s.card → ℂ, univ.val.map r = s := by
  let l := s.toList
  have hl : l.length = s.card := Multiset.length_toList s
  refine ⟨fun i => l.get (i.cast hl.symm), ?_⟩
  have huniv : (univ : Finset (Fin s.card)).val = (List.finRange s.card : Multiset (Fin s.card)) := by
    rfl
  rw [huniv, Multiset.map_coe]
  have hlist : (List.finRange s.card).map (fun i : Fin s.card => l.get (i.cast hl.symm)) = l := by
    apply List.ext_get (by simp [hl])
    intro i hi1 hi2
    simp
  rw [hlist, Multiset.coe_toList]

private lemma sum_aeval_roots_mul_leadingCoeff_pow_mem_int
    {f : ℤ[X]} (hf : f ≠ 0) (g : ℤ[X]) {K : ℕ} (hK : g.natDegree ≤ K) :
    ∃ z : ℤ, ((f.leadingCoeff : ℂ) ^ K) * ((f.aroots ℂ).map (fun r => aeval r g)).sum =
      (z : ℂ) := by
  set L := f.leadingCoeff
  set n := (f.aroots ℂ).card
  obtain ⟨r, hr⟩ := exists_fin_indexing (f.aroots ℂ)
  have hQ_monic : f.integralNormalization.Monic := monic_integralNormalization hf
  have hQ_roots : univ.val.map (fun i : Fin n => (L : ℂ) * r i) = f.integralNormalization.aroots ℂ := by
    rw [normalized_aroots hf, ← hr, Multiset.map_map]
    rfl
  have hpow_int : ∀ k : ℕ, ∃ z : ℤ, (∑ i : Fin n, ((L : ℂ) * r i) ^ k) = (z : ℂ) := by
    intro k
    obtain ⟨z, hz⟩ := symmetric_eval_monic_roots_mem_int hQ_monic
      (fun i : Fin n => (L : ℂ) * r i) hQ_roots (MvPolynomial.psum (Fin n) ℤ k)
      (MvPolynomial.psum_isSymmetric (Fin n) ℤ k)
    refine ⟨z, ?_⟩
    rw [← hz]
    simp [MvPolynomial.psum, map_sum, map_pow]
  choose z_pow hz_pow using hpow_int
  refine ⟨∑ k ∈ range (K + 1), g.coeff k * L ^ (K - k) * z_pow k, ?_⟩
  have hsum_r : ((f.aroots ℂ).map (fun r => aeval r g)).sum =
      ∑ i : Fin n, aeval (r i) g := by
    rw [← hr, Multiset.map_map]
    rfl
  rw [hsum_r]
  have haeval_sum : ∀ x : ℂ, aeval x g =
      ∑ k ∈ range (K + 1), (g.coeff k : ℂ) * x ^ k := by
    intro x
    rw [aeval_eq_sum_range' (by omega : g.natDegree < K + 1)]
    refine sum_congr rfl fun k _ => ?_
    simp
  simp_rw [haeval_sum]
  rw [sum_comm, mul_sum]
  push_cast
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [← hz_pow k, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow]
  have hexp : K - k + k = K := Nat.sub_add_cancel (by omega)
  calc (L : ℂ) ^ K * ((g.coeff k : ℂ) * r i ^ k)
      = (g.coeff k : ℂ) * ((L : ℂ) ^ (K - k + k) * r i ^ k) := by rw [hexp]; ring
    _ = (g.coeff k : ℂ) * (L : ℂ) ^ (K - k) * ((L : ℂ) ^ k * r i ^ k) := by rw [pow_add]; ring

private lemma exists_subset_sum_poly {q : ℤ[X]} (hq : q ≠ 0)
    (hroot : aeval (Real.pi * Complex.I) q = 0) :
    ∃ (f : ℤ[X]) (M : ℕ), 0 < M ∧ f.eval 0 ≠ 0 ∧ f ≠ 0 ∧
      (M : ℂ) + ((f.aroots ℂ).map exp).sum = 0 := by
  set a := q.leadingCoeff
  have ha_ne : a ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have ha_ne_c : (a : ℂ) ≠ 0 := mod_cast ha_ne
  set n := (q.aroots ℂ).card
  obtain ⟨α, hα⟩ := exists_fin_indexing (q.aroots ℂ)
  have hQ_monic : q.integralNormalization.Monic := monic_integralNormalization hq
  let γ : Fin n → ℂ := fun j => (a : ℂ) * α j
  have hQ_roots : univ.val.map γ = q.integralNormalization.aroots ℂ := by
    rw [normalized_aroots hq, ← hα, Multiset.map_map]
    rfl
  -- Define Phi(T) = ∏_{S : Finset (Fin n)} (T - C (∑ j ∈ S, X j)) over MvPolynomial (Fin n) ℤ
  let Φ : (MvPolynomial (Fin n) ℤ)[X] :=
    ∏ S : Finset (Fin n), (X - C (∑ j ∈ S, MvPolynomial.X j))
  have hΦ_symm : ∀ k : ℕ, (Φ.coeff k).IsSymmetric := by
    intro k σ
    have hmap : Φ.map (MvPolynomial.rename σ).toRingHom = Φ := by
      unfold Φ
      rw [Polynomial.map_prod]
      refine prod_equiv (Equiv.finsetCongr σ) (by simp) ?_
      intro S _
      rw [Polynomial.map_sub, map_X, map_C]
      congr 2
      simp [Equiv.finsetCongr_apply, sum_map]
    have hcoeff := congr_arg (fun p => p.coeff k) hmap
    rw [coeff_map] at hcoeff
    exact hcoeff
  -- Every coefficient of the product is a symmetric polynomial in the
  -- normalized roots. Descend to ℤ coefficientwise, without a degree bound.
  have hlift : Φ.map (MvPolynomial.aeval γ).toRingHom ∈ lifts (algebraMap ℤ ℂ) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rw [coeff_map]
    obtain ⟨z, hz⟩ := symmetric_eval_monic_roots_mem_int hQ_monic γ hQ_roots
      (Φ.coeff k) (hΦ_symm k)
    exact ⟨z, hz.symm⟩
  obtain ⟨F₀, hF₀⟩ := (mem_lifts _).mp hlift
  let N := Fintype.card (Finset (Fin n))
  have hF₀_map : F₀.map (algebraMap ℤ ℂ) = ∏ S : Finset (Fin n), (X - C (∑ j ∈ S, γ j)) := by
    rw [hF₀]
    unfold Φ
    rw [Polynomial.map_prod]
    refine prod_congr rfl fun S _ => ?_
    rw [Polynomial.map_sub, map_X, map_C]
    simp [map_sum]
  let F : ℤ[X] := F₀.comp (C a * X)
  have hF_map : F.map (algebraMap ℤ ℂ) =
      C ((a : ℂ) ^ N) * ∏ S : Finset (Fin n), (X - C (∑ j ∈ S, α j)) := by
    have hcomp : F.map (algebraMap ℤ ℂ) = (F₀.map (algebraMap ℤ ℂ)).comp (C (a : ℂ) * X) := by
      simp [F, map_comp]
    rw [hcomp, hF₀_map, Polynomial.prod_comp]
    have hterm : ∀ S : Finset (Fin n),
        (X - C (∑ j ∈ S, γ j)).comp (C (a : ℂ) * X) = C (a : ℂ) * (X - C (∑ j ∈ S, α j)) := by
      intro S
      rw [sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      simp only [γ, ← mul_sum, map_mul, mul_sub]
    simp_rw [hterm, prod_mul_distrib, prod_const, card_univ, C_pow]
    rfl
  -- Split the product over S into S with sum = 0 and S with sum ≠ 0
  let S0 : Finset (Finset (Fin n)) := univ.filter (fun S => ∑ j ∈ S, α j = 0)
  let S1 : Finset (Finset (Fin n)) := univ.filter (fun S => ∑ j ∈ S, α j ≠ 0)
  let M : ℕ := S0.card
  have hM_pos : 0 < M := card_pos.mpr ⟨∅, by simp [S0]⟩
  have hsplit : (∏ S : Finset (Fin n), (X - C (∑ j ∈ S, α j))) =
      X ^ M * ∏ S ∈ S1, (X - C (∑ j ∈ S, α j)) := by
    have hpart := (prod_filter_mul_prod_filter_not (s := univ)
      (p := fun S : Finset (Fin n) => ∑ j ∈ S, α j = 0)
      (f := fun S => (X - C (∑ j ∈ S, α j)))).symm
    rw [hpart]
    congr 1
    calc (∏ S ∈ S0, (X - C (∑ j ∈ S, α j)))
        = ∏ _S ∈ S0, (X : ℂ[X]) := by
            refine prod_congr rfl fun S hS => ?_
            simp only [S0, mem_filter, mem_univ, true_and] at hS
            simp [hS]
      _ = X ^ M := by rw [prod_const]
  have hF_map2 : F.map (algebraMap ℤ ℂ) =
      X ^ M * (C ((a : ℂ) ^ N) * ∏ S ∈ S1, (X - C (∑ j ∈ S, α j))) := by
    rw [hF_map, hsplit]; ring
  -- Since X ^ M divides F.map _, all coefficients of F below M are 0, so X ^ M ∣ F in ℤ[X]
  have hXM_dvd : X ^ M ∣ F := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have h0 : (F.map (algebraMap ℤ ℂ)).coeff d = 0 := by
      rw [hF_map2, coeff_X_pow_mul']
      simp [hd]
    rw [coeff_map] at h0
    exact Int.cast_eq_zero.mp h0
  obtain ⟨f, hf_eq⟩ := hXM_dvd
  have hf_map : f.map (algebraMap ℤ ℂ) =
      C ((a : ℂ) ^ N) * ∏ S ∈ S1, (X - C (∑ j ∈ S, α j)) := by
    have h1 : (X : ℂ[X]) ^ M * f.map (algebraMap ℤ ℂ) =
        (X : ℂ[X]) ^ M * (C ((a : ℂ) ^ N) * ∏ S ∈ S1, (X - C (∑ j ∈ S, α j))) := by
      rw [← hF_map2, hf_eq, Polynomial.map_mul, Polynomial.map_pow, map_X]
    exact mul_left_cancel₀ (pow_ne_zero M Polynomial.X_ne_zero) h1
  have hf_eval0 : f.eval 0 ≠ 0 := by
    intro h0
    have hc0 : (f.map (algebraMap ℤ ℂ)).eval 0 = 0 := by
      rw [eval_map, eval₂_at_zero]
      have : f.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero, h0]
      simp [this]
    rw [hf_map, eval_mul, eval_C, eval_prod] at hc0
    rcases mul_eq_zero.mp hc0 with ha0 | hprod0
    · exact pow_ne_zero N ha_ne_c ha0
    · rw [prod_eq_zero_iff] at hprod0
      obtain ⟨S, hS, hS0⟩ := hprod0
      simp only [S1, mem_filter, mem_univ, true_and] at hS
      simp only [eval_sub, eval_X, eval_C, zero_sub,
        neg_eq_zero] at hS0
      exact hS hS0
  have hf_ne : f ≠ 0 := by
    intro h0; subst h0; simp at hf_eval0
  have hf_aroots : f.aroots ℂ = S1.val.map (fun S => ∑ j ∈ S, α j) := by
    change (f.map (algebraMap ℤ ℂ)).roots = _
    rw [hf_map, roots_C_mul _ (pow_ne_zero N ha_ne_c)]
    have hprod : (∏ S ∈ S1, (X - C (∑ j ∈ S, α j))) =
        ((S1.val.map (fun S => ∑ j ∈ S, α j)).map (fun z => X - C z)).prod := by
      rw [Multiset.map_map]; rfl
    rw [hprod, roots_multiset_prod_X_sub_C]
  -- Now prove (M : ℂ) + ∑_{r ∈ f.aroots ℂ} exp r = 0
  have hpi_root : Real.pi * Complex.I ∈ q.aroots ℂ := by
    rw [mem_roots ((Polynomial.map_ne_zero_iff
      (show Function.Injective (algebraMap ℤ ℂ) from Int.cast_injective)).mpr hq)]
    simpa [Polynomial.IsRoot, aeval_def, eval_map] using hroot
  rw [← hα, Multiset.mem_map] at hpi_root
  obtain ⟨i0, _, hi0⟩ := hpi_root
  have hprod_zero : (∏ j : Fin n, (exp (α j) + 1)) = 0 := by
    refine prod_eq_zero (mem_univ i0) ?_
    rw [hi0, exp_pi_mul_I]
    ring
  have hexpand : (∏ j : Fin n, (exp (α j) + 1)) =
      ∑ S : Finset (Fin n), exp (∑ j ∈ S, α j) := by
    rw [prod_add]
    have hpow : (univ : Finset (Fin n)).powerset = univ := by
      ext S; simp
    rw [hpow]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_const_one, mul_one, exp_sum]
  have hsum_zero : (∑ S : Finset (Fin n), exp (∑ j ∈ S, α j)) = 0 :=
    hexpand.symm.trans hprod_zero
  have hsum_split : (∑ S : Finset (Fin n), exp (∑ j ∈ S, α j)) =
      (M : ℂ) + ((f.aroots ℂ).map exp).sum := by
    have hpart := (sum_filter_add_sum_filter_not (s := univ)
      (p := fun S : Finset (Fin n) => ∑ j ∈ S, α j = 0)
      (f := fun S => exp (∑ j ∈ S, α j))).symm
    rw [hpart]
    congr 1
    · calc (∑ S ∈ S0, exp (∑ j ∈ S, α j))
          = ∑ _S ∈ S0, (1 : ℂ) := by
              refine sum_congr rfl fun S hS => ?_
              simp only [S0, mem_filter, mem_univ, true_and] at hS
              rw [hS, exp_zero]
        _ = (M : ℂ) := by simp [M]
    · rw [hf_aroots, Multiset.map_map]
      rfl
  exact ⟨f, M, hM_pos, hf_eval0, hf_ne, hsum_split.symm.trans hsum_zero⟩

private lemma not_isAlgebraic_int_pi_mul_I : ¬ ∃ q : ℤ[X], q ≠ 0 ∧
    aeval (Real.pi * Complex.I) q = 0 := by
  rintro ⟨q, hq, hroot⟩
  obtain ⟨f, M, hM_pos, hf0, hf_ne, hsum_exp⟩ := exists_subset_sum_poly hq hroot
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  set L : ℤ := f.leadingCoeff
  have hL_ne : L ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
  set D : ℕ := f.natDegree
  set m : ℕ := (f.aroots ℂ).card
  set B : ℝ := max |c| 1
  have hB_ge1 : 1 ≤ B := le_max_right _ _
  have hB_nonneg : 0 ≤ B := by positivity
  set C0 : ℝ := ((L.natAbs : ℝ) ^ D) * B
  have hC0_nonneg : 0 ≤ C0 := by positivity
  -- Choose a sufficiently large prime p
  have htend : Filter.Tendsto (fun k : ℕ => ((m : ℝ) * C0) * (C0 ^ k / (k.factorial : ℝ)))
      Filter.atTop (nhds (((m : ℝ) * C0) * 0)) :=
    (Real.summable_pow_div_factorial C0).tendsto_atTop_zero.const_mul _
  rw [mul_zero] at htend
  have hev : ∀ᶠ k : ℕ in Filter.atTop, ((m : ℝ) * C0) * (C0 ^ k / (k.factorial : ℝ)) < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K0, hK0⟩ := hev
  let bound : ℕ := max (K0 + 1) (max (f.eval 0).natAbs (max M L.natAbs) + 1)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes bound
  have hp_gt_f0 : p > (f.eval 0).natAbs := by omega
  have hp_gt_M : p > M := by omega
  have hp_gt_L : p > L.natAbs := by omega
  have hp_ge_K0 : K0 ≤ p - 1 := by omega
  have hsmall : (m : ℝ) * C0 ^ p / ((p - 1).factorial : ℝ) < 1 := by
    have h := hK0 (p - 1) hp_ge_K0
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_prime.pos
    calc (m : ℝ) * C0 ^ p / ((p - 1).factorial : ℝ)
        = (m : ℝ) * C0 ^ (p - 1 + 1) / ((p - 1).factorial : ℝ) := by rw [hp1]
      _ = ((m : ℝ) * C0) * (C0 ^ (p - 1) / ((p - 1).factorial : ℝ)) := by rw [pow_succ]; ring
      _ < 1 := h
  obtain ⟨np, hnp_ndvd, gp, hgp_deg, happrox⟩ := hc p hp_gt_f0 hp_prime
  have hgp_le : gp.natDegree ≤ p * D := hgp_deg.trans (Nat.sub_le _ _)
  obtain ⟨Z, hZ⟩ := sum_aeval_roots_mul_leadingCoeff_pow_mem_int hf_ne gp hgp_le
  -- Define integer N = - L^(p*D) * np * M - p * Z
  let N : ℤ := -(L ^ (p * D) * np * (M : ℤ)) - (p : ℤ) * Z
  -- 1. Show p does not divide N, hence N ≠ 0
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hp_dvd_prod : (p : ℤ) ∣ L ^ (p * D) * np * (M : ℤ) := ⟨-Z, by linarith⟩
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    rcases hp_int.dvd_or_dvd hp_dvd_prod with h1 | hpM
    · rcases hp_int.dvd_or_dvd h1 with hpLpow | hpnp
      · have hpL : (p : ℤ) ∣ L := hp_int.dvd_of_dvd_pow hpLpow
        have hnat : p ∣ L.natAbs := Int.natCast_dvd.mp hpL
        have hpos : 0 < L.natAbs := Int.natAbs_pos.mpr hL_ne
        have hle := Nat.le_of_dvd hpos hnat
        omega
      · exact hnp_ndvd hpnp
    · have hnat : p ∣ M := Int.ofNat_dvd.mp hpM
      have hle := Nat.le_of_dvd hM_pos hnat
      omega
  obtain ⟨r_fin, hr_fin⟩ := exists_fin_indexing (f.aroots ℂ)
  -- 2. Show (N : ℂ) = L^(p*D) * ∑_{i : Fin m} (np * exp (r_fin i) - p * aeval (r_fin i) gp)
  have hN_eq : (N : ℂ) = ((L : ℂ) ^ (p * D)) *
      ∑ i : Fin m, ((np : ℂ) * exp (r_fin i) - (p : ℂ) * aeval (r_fin i) gp) := by
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, mul_sub]
    have hexp_sum : (∑ i : Fin m, exp (r_fin i)) = ((f.aroots ℂ).map exp).sum := by
      rw [← hr_fin, Multiset.map_map]; rfl
    have hgp_sum : (∑ i : Fin m, aeval (r_fin i) gp) =
        ((f.aroots ℂ).map (fun r => aeval r gp)).sum := by
      rw [← hr_fin, Multiset.map_map]; rfl
    rw [hexp_sum, hgp_sum]
    have hexp_eq : ((f.aroots ℂ).map exp).sum = -(M : ℂ) := by
      linear_combination hsum_exp
    rw [hexp_eq]
    have hZterm : (L : ℂ) ^ (p * D) * ((p : ℂ) * ((f.aroots ℂ).map (fun r => aeval r gp)).sum) =
        (p : ℂ) * (Z : ℂ) := by
      rw [← hZ]; ring
    rw [hZterm]
    simp only [N, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    ring
  -- 3. Bound ‖(N : ℂ)‖ < 1
  have hN_lt : ‖(N : ℂ)‖ < 1 := by
    rw [hN_eq, norm_mul, Complex.norm_pow]
    have hLnorm : ‖(L : ℂ)‖ = (L.natAbs : ℝ) := by
      rw [norm_intCast]
      have h1 : |(L : ℝ)| = ((|L| : ℤ) : ℝ) := mod_cast rfl
      rw [h1, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hLnorm]
    have hterm_bound : ∀ i : Fin m,
        ‖(np : ℂ) * exp (r_fin i) - (p : ℂ) * aeval (r_fin i) gp‖ ≤
          B ^ p / ((p - 1).factorial : ℝ) := by
      intro i
      have hi_mem : r_fin i ∈ f.aroots ℂ := by
        rw [← hr_fin]
        exact Multiset.mem_map_of_mem _ (mem_univ i)
      have h := happrox hi_mem
      simp only [zsmul_eq_mul, nsmul_eq_mul] at h
      refine h.trans ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc c ^ p ≤ |c ^ p| := le_abs_self _
        _ = |c| ^ p := abs_pow c p
        _ ≤ B ^ p := pow_le_pow_left₀ (abs_nonneg c) (le_max_left _ _) p
    have hsum_norm : ‖∑ i : Fin m, ((np : ℂ) * exp (r_fin i) -
          (p : ℂ) * aeval (r_fin i) gp)‖ ≤
        (m : ℝ) * (B ^ p / ((p - 1).factorial : ℝ)) := by
      calc ‖∑ i : Fin m, ((np : ℂ) * exp (r_fin i) -
              (p : ℂ) * aeval (r_fin i) gp)‖
          ≤ ∑ i : Fin m, ‖(np : ℂ) * exp (r_fin i) -
              (p : ℂ) * aeval (r_fin i) gp‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin m, (B ^ p / ((p - 1).factorial : ℝ)) :=
            sum_le_sum fun i _ => hterm_bound i
        _ = (m : ℝ) * (B ^ p / ((p - 1).factorial : ℝ)) := by
            simp [sum_const, nsmul_eq_mul]
    calc (L.natAbs : ℝ) ^ (p * D) * ‖∑ i : Fin m, ((np : ℂ) * exp (r_fin i) -
            (p : ℂ) * aeval (r_fin i) gp)‖
        ≤ (L.natAbs : ℝ) ^ (p * D) * ((m : ℝ) * (B ^ p / ((p - 1).factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_norm (by positivity)
      _ = (m : ℝ) * C0 ^ p / ((p - 1).factorial : ℝ) := by
          simp only [C0, mul_pow, ← pow_mul, mul_comm D p]
          ring
      _ < 1 := hsmall
  have hN_ge1 : (1 : ℝ) ≤ ‖(N : ℂ)‖ := by
    rw [norm_intCast]
    have h1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
    exact_mod_cast h1
  linarith

end OMAGammaHalf

theorem OMA.solution : type_of% @Transcendental.transcendental_gamma_one_div_two := by
  rw [Real.Gamma_one_half_eq]
  intro halg
  have hpi_alg : IsAlgebraic ℚ Real.pi := by
    have hsq := halg.pow 2
    rwa [Real.sq_sqrt Real.pi_nonneg] at hsq
  have hpi_c : IsAlgebraic ℚ (Real.pi : ℂ) := hpi_alg.algebraMap
  have hI_alg : IsAlgebraic ℚ Complex.I := by
    refine ⟨X ^ 2 + 1, ?_, ?_⟩
    · intro h0
      have h2 := congr_arg (fun p => p.coeff 2) h0
      simp [Polynomial.coeff_one] at h2
    · simp
  have hpiI : IsAlgebraic ℚ ((Real.pi : ℂ) * Complex.I) := hpi_c.mul hI_alg
  exact OMAGammaHalf.not_isAlgebraic_int_pi_mul_I ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr hpiI)
