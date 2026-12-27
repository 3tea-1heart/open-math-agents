import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R2_H3_R1_H2_R1
import Mathlib
/-!
部分引理移植自 Google DeepMind Formal Papers 的 PaperLib 和 Tau Ceti，已按当前 Mathlib 版本改写。
Copyright (c) 2026 The PaperLib contributors and the Tau Ceti contributors.
Apache License 2.0. Sources
https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94/PaperLib
https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti
-/
namespace OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R2_H3_R1_H2_R1_H2_R1
open Ideal MvPolynomial
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S₀ : Type) [CommRing S₀] [CharP S₀ p]
    (ξ : WittVector p S₀), IsUnit (ξ.coeff 1) → IsSMulRegular S₀ (ξ.coeff 0) →
    Nontrivial (S₀ ⧸ Ideal.span {ξ.coeff 0}) →
    ∀ F : Polynomial (WittVector p S₀), F.Monic → 1 ≤ F.natDegree →
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : CharP B p) (_ : Algebra S₀ B),
    IsSMulRegular B (algebraMap S₀ B (ξ.coeff 0)) ∧
    Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ.coeff 0})
      (B ⧸ (Ideal.span {ξ.coeff 0}).map (algebraMap S₀ B)) ∧
    ∀ (S : Type) [CommRing S] [CharP S p] [PerfectRing S p] (f : B →+* S),
    let ι := f.comp (algebraMap S₀ B)
    ∃ x : S, Polynomial.eval₂ (WittVector.map ι) (WittVector.teichmuller p x) F ∈
      Ideal.span {WittVector.map ι ξ}

def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {S₀ B : Type} [CommRing S₀] [CharP S₀ p]
    [PerfectRing S₀ p] [CommRing B] [CharP B p] [Algebra S₀ B] {ξ₀ : S₀}
    (hR₀_nt : Nontrivial (S₀ ⧸ Ideal.span {ξ₀}))
    (hξ₀_reg : IsSMulRegular S₀ ξ₀)
    (hB_reg : IsSMulRegular B (algebraMap S₀ B ξ₀))
    (hB_ff1 : Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀})
      (B ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ B))),
    ∃ (S : Type) (_ : CommRing S) (_ : Nontrivial S) (_ : CharP S p) (_ : PerfectRing S p)
      (toS : B →+* S),
      let ι_S : S₀ →+* S := toS.comp (algebraMap S₀ B)
      let _ : Algebra S₀ S := ι_S.toAlgebra
      IsSMulRegular S (ι_S ξ₀) ∧
      IsAdicComplete (Ideal.span {ι_S ξ₀}) S ∧
      Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀})
        (S ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ S))

def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Nontrivial A] [Fact ¬ IsUnit (p : A)]
    [IsAdicComplete (Ideal.span {(p : A)}) A],
    IsSMulRegular A (p : A) → ((∃ t : A, t^p ∣ (p : A) ∧ IsAdicComplete (Ideal.span {t}) A) ∧
    (Function.Surjective fun x : ModP A p ↦ x ^ p) ∧
    (RingHom.ker (WittVector.fontaineTheta A p)).IsPrincipal) →
    let T := PreTilt A p
    let h := WittVector.fontaineTheta A p
    ∃ ξ : WittVector p T, IsUnit (ξ.coeff 1) ∧ IsSMulRegular T (ξ.coeff 0) ∧
    Nontrivial (T ⧸ Ideal.span {ξ.coeff 0}) ∧ Function.Surjective h ∧
    ∀ (S : Type) [CommRing S] [Nontrivial S] [CharP S p] [PerfectRing S p] [Algebra T S],
    let ι := algebraMap T S
    IsSMulRegular S (ι (ξ.coeff 0)) →
    IsAdicComplete (Ideal.span {ι (ξ.coeff 0)}) S →
    Module.FaithfullyFlat (T ⧸ Ideal.span {ξ.coeff 0})
      (S ⧸ (Ideal.span {ξ.coeff 0}).map ι) →
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra A B)
      (_ : Fact ¬ IsUnit (p : B)) (_ : IsAdicComplete (Ideal.span {(p : B)}) B)
      (mk : WittVector p S →+* B) (τ : S ≃+* PreTilt B p),
    IsSMulRegular B (p : B) ∧ ((∃ t : B, t^p ∣ (p : B) ∧ IsAdicComplete (Ideal.span {t}) B) ∧
    (Function.Surjective fun x : ModP B p ↦ x ^ p) ∧
    (RingHom.ker (WittVector.fontaineTheta B p)).IsPrincipal) ∧
    mk (WittVector.map ι ξ) = 0 ∧
    (∀ w, mk (WittVector.map ι w) = algebraMap A B (h w)) ∧
    (∀ s, (τ s).untilt = mk (WittVector.teichmuller p s)) ∧
    ∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
      (B ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A B))


set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R2_H3_R1_H2_R1.H2 := by
  intro base complete lift p _ A _ _ _ _ hp hperf F hF hd
  let S₀ := PreTilt A p
  obtain ⟨ξ,hξ_dist,hξ₀_reg,hR₀_nt,hsur,hrel⟩ := lift p A hp hperf
  have hW_nt : Nontrivial (WittVector p S₀) := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne A
    obtain ⟨x, rfl⟩ := hsur a
    obtain ⟨y, rfl⟩ := hsur b
    exact ⟨⟨x, y, fun hxy ↦ hab (by rw [hxy])⟩⟩
  -- Step 1: Lift `F` to a monic polynomial `Ftilde ∈ W(S₀)[T]` of the exact same degree `d`.
  let d : ℕ := F.natDegree
  have hliftCoeff : ∀ i : ℕ, ∃ w : WittVector p S₀,
      WittVector.fontaineTheta A p w = F.coeff i :=
    fun i ↦ hsur _
  choose cW hcW using hliftCoeff
  let Ftilde : Polynomial (WittVector p S₀) :=
    (∑ i ∈ Finset.range d, Polynomial.monomial i (cW i)) + Polynomial.monomial d 1
  have hFtilde_coeff_lt : ∀ i < d, Ftilde.coeff i = cW i := fun i hi ↦ by
    have hsum : (∑ j ∈ Finset.range d, Polynomial.monomial j (cW j)).coeff i =
        ∑ j ∈ Finset.range d, (Polynomial.monomial j (cW j)).coeff i :=
      Polynomial.finsetSum_coeff _ _ _
    rw [Polynomial.coeff_add, hsum]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, (ne_of_lt hi).symm, ↓reduceIte,
      add_zero]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
    · intro j _ hji
      simp only [hji, ↓reduceIte]
    · intro hi'; exact (hi' (Finset.mem_range.mpr hi)).elim
  have hFtilde_coeff_eq : Ftilde.coeff d = 1 := by
    have hsum : (∑ j ∈ Finset.range d, Polynomial.monomial j (cW j)).coeff d =
        ∑ j ∈ Finset.range d, (Polynomial.monomial j (cW j)).coeff d :=
      Polynomial.finsetSum_coeff _ _ _
    rw [Polynomial.coeff_add, hsum]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, ↓reduceIte]
    rw [Finset.sum_eq_zero, zero_add]
    intro j hj
    have hne : j ≠ d := ne_of_lt (Finset.mem_range.mp hj)
    simp only [hne, ↓reduceIte]
  have hFtilde_coeff_gt : ∀ i, d < i → Ftilde.coeff i = 0 := fun i hi ↦ by
    have hsum : (∑ j ∈ Finset.range d, Polynomial.monomial j (cW j)).coeff i =
        ∑ j ∈ Finset.range d, (Polynomial.monomial j (cW j)).coeff i :=
      Polynomial.finsetSum_coeff _ _ _
    rw [Polynomial.coeff_add, hsum]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, ne_of_lt hi, ↓reduceIte, add_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : j ≠ i := ne_of_lt ((Finset.mem_range.mp hj).trans hi)
    simp only [hne, ↓reduceIte]
  have hFtilde_deg : Ftilde.natDegree = d := by
    refine le_antisymm ?_ ?_
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ hFtilde_coeff_gt i hi
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hFtilde_coeff_eq]; exact one_ne_zero)
  have hFtilde_monic : Ftilde.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hFtilde_deg, hFtilde_coeff_eq]
  have hFtilde_map : Ftilde.map (WittVector.fontaineTheta A p) = F := by
    ext i
    rw [Polynomial.coeff_map]
    rcases lt_trichotomy i d with hi | rfl | hi
    · rw [hFtilde_coeff_lt i hi, hcW i]
    · rw [hFtilde_coeff_eq, map_one]
      exact hF.leadingCoeff.symm
    · rw [hFtilde_coeff_gt i hi, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hi]

  obtain ⟨B,_,_,_,_,hB_reg,hB_ff1,hroot⟩ :=
    base p S₀ ξ hξ_dist hξ₀_reg hR₀_nt Ftilde hFtilde_monic (by rw [hFtilde_deg]; exact hd)
  obtain ⟨S,_,_,_,_,toS,hreg,hcomp,hff⟩ := complete p hR₀_nt hξ₀_reg hB_reg hB_ff1
  let ι_S : S₀ →+* S := toS.comp (algebraMap S₀ B)
  let _ : Algebra S₀ S := ι_S.toAlgebra
  obtain ⟨A',_,_,_,_,_,mkS,τ,hA'_reg,hA'_perf,hmkS_ξ',hmkS_theta,hτ_untilt,hff_all⟩ :=
    hrel S hreg hcomp hff
  let f_tilt : PreTilt A p →+* PreTilt A' p := τ.toRingHom.comp ι_S
  have hf_tilt : ∀ x : PreTilt A p, (f_tilt x).untilt = algebraMap A A' x.untilt := by
    intro x
    change (τ (ι_S x)).untilt = algebraMap A A' x.untilt
    erw [hτ_untilt (ι_S x), ← WittVector.map_teichmuller,
      hmkS_theta (WittVector.teichmuller p x), WittVector.fontaineTheta_teichmuller]

  obtain ⟨x,hx⟩ := hroot S toS
  refine ⟨A',inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,hA'_reg,
    hA'_perf.1,hA'_perf.2.1,hA'_perf.2.2,⟨f_tilt,hf_tilt⟩,⟨τ x,?_⟩,hff_all⟩
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hx
  have hzero := congrArg mkS hw
  erw [map_mul,hmkS_ξ',zero_mul,Polynomial.hom_eval₂] at hzero
  have hC : mkS.comp (WittVector.map ι_S) =
      (algebraMap A A').comp (WittVector.fontaineTheta A p) := RingHom.ext hmkS_theta
  rw [hC,← Polynomial.eval₂_map,hFtilde_map] at hzero
  rw [hτ_untilt]
  exact hzero
end OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R2_H3_R1_H2_R1_H2_R1
