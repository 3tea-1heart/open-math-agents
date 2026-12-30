import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H3_R1_H2_R1
import Mathlib

-- 改编自 lefttosolve2/open-math-agents (Apache-2.0)
-- proofs/SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.lean (c30c2fdc006e)
-- 本步骤合并上游 R2.H3.R1.H2.R1.H2.R1 及其三个引理，保留各部分的来源说明。

/- ### Adapted from reductions/SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R2.H3.R1.H2.R1.H2.R1.lean (import lines dropped; byte-identical duplicates of earlier declarations removed). -/
/-!
部分引理移植自 Google DeepMind Formal Papers 的 PaperLib 和 Tau Ceti，已按当前 Mathlib 版本改写。
Copyright (c) 2026 The PaperLib contributors and the Tau Ceti contributors.
Apache License 2.0. Sources
https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94/PaperLib
https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti
-/
namespace MonomialPerfectoid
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
theorem main : H1 → H2 → H3 → OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H3_R1_H2_R1.H2 := by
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
end MonomialPerfectoid


/- ### Adapted from proofs/SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R2.H3.R1.H2.R1.H2.R1.H1.lean (import lines dropped; byte-identical duplicates of earlier declarations removed). -/
/-!
部分引理移植自 Google DeepMind Formal Papers 的 PaperLib 和 Tau Ceti，已按当前 Mathlib 版本改写。
Copyright (c) 2026 The PaperLib contributors and the Tau Ceti contributors.
Apache License 2.0. Sources
https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94/PaperLib
https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti
-/

section
-- WittVector.Units
namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]


theorem sub_coeff_zero (x y : WittVector p R) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
  map_sub (constantCoeff (p := p) (R := R)) x y

@[simp]
theorem teichmuller_add_verschiebung_coeff_zero (a : R) (x : WittVector p R) :
    (teichmuller p a + verschiebung x).coeff 0 = a := by
  rw [add_coeff_zero, teichmuller_coeff_zero, verschiebung_coeff_zero, add_zero]

@[simp]
theorem teichmuller_add_verschiebung_coeff_succ (a : R) (x : WittVector p R) (n : ℕ) :
    (teichmuller p a + verschiebung x).coeff (n + 1) = x.coeff n := by
  rw [coeff_add_of_disjoint, teichmuller_coeff_pos p a _ n.succ_pos, verschiebung_coeff_succ,
    zero_add]
  rintro (_ | k)
  · exact .inr (verschiebung_coeff_zero x)
  · exact .inl (teichmuller_coeff_pos p a _ k.succ_pos)

theorem exists_eq_teichmuller_add_verschiebung (x : WittVector p R) :
    ∃ u : WittVector p R, x = teichmuller p (x.coeff 0) + verschiebung u := by
  refine ⟨(x - teichmuller p (x.coeff 0)).shift 1, ?_⟩
  rw [← Function.iterate_one verschiebung, ← eq_iterate_verschiebung, add_sub_cancel]
  intro i hi
  rw [Nat.lt_one_iff.mp hi, sub_coeff_zero, teichmuller_coeff_zero, sub_self]

theorem coeff_frobenius_zero (x : WittVector p R) :
    (frobenius x).coeff 0 = x.coeff 0 ^ p + p * x.coeff 1 := by
  have h := ghostComponent_frobenius 0 x
  rw [ghostComponent_apply, ghostComponent_apply, wittPolynomial_zero, wittPolynomial_one] at h
  simp only [MvPolynomial.aeval_X, map_add, map_mul, map_pow, map_natCast] at h
  rw [h, add_comm]

theorem mul_coeff_one (x y : WittVector p R) :
    (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * x.coeff 1 * y.coeff 1 := by
  obtain ⟨a, ha⟩ := exists_eq_teichmuller_add_verschiebung x
  obtain ⟨b, hb⟩ := exists_eq_teichmuller_add_verschiebung y
  have h : x * y = teichmuller p (x.coeff 0 * y.coeff 0) +
      verschiebung (b * frobenius (teichmuller p (x.coeff 0)) +
        a * frobenius (teichmuller p (y.coeff 0)) + a * (b * (p : WittVector p R))) := by
    rw [map_add, map_add, verschiebung_mul_frobenius, verschiebung_mul_frobenius,
      ← frobenius_verschiebung, verschiebung_mul_frobenius, map_mul]
    linear_combination y * ha + (teichmuller p (x.coeff 0) + verschiebung a) * hb
  have hx : x.coeff 1 = a.coeff 0 := by rw [ha, teichmuller_add_verschiebung_coeff_succ]
  have hy : y.coeff 1 = b.coeff 0 := by rw [hb, teichmuller_add_verschiebung_coeff_succ]
  rw [h, teichmuller_add_verschiebung_coeff_succ, hx, hy, ← constantCoeff_apply]
  simp only [map_add, map_mul, map_natCast, constantCoeff_apply, coeff_frobenius_zero,
    teichmuller_coeff_zero, teichmuller_coeff_pos p _ 1 one_pos, mul_zero, add_zero]
  ring

section CharP

variable [CharP R p]

@[simp]
theorem teichmuller_add_p_mul_coeff_zero (a : R) (u : WittVector p R) :
    (teichmuller p a + p * u).coeff 0 = a := by
  rw [mul_comm, ← verschiebung_frobenius, teichmuller_add_verschiebung_coeff_zero]

@[simp]
theorem teichmuller_add_p_mul_coeff_succ (a : R) (u : WittVector p R) (n : ℕ) :
    (teichmuller p a + p * u).coeff (n + 1) = u.coeff n ^ p := by
  rw [mul_comm, ← verschiebung_frobenius, teichmuller_add_verschiebung_coeff_succ,
    coeff_frobenius_charP]

theorem mul_coeff_one_charP (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  simp [mul_coeff_one]

theorem isUnit_iff_isUnit_coeff_zero {x : WittVector p R} : IsUnit x ↔ IsUnit (x.coeff 0) :=
  ⟨fun h ↦ by simpa using h.map (constantCoeff (p := p) (R := R)),
    fun ⟨_, ha⟩ ↦ (mkUnit ha.symm).isUnit⟩

end CharP

end WittVector
end

section
-- distinguished
namespace WittVector
variable {p : ℕ} {S : Type*} [CommRing S]
def IsDistinguished (ξ : WittVector p S) : Prop := IsUnit (ξ.coeff 1)

theorem isDistinguished_iff {ξ : WittVector p S} : ξ.IsDistinguished ↔ IsUnit (ξ.coeff 1) := .rfl
variable [Fact p.Prime]
theorem IsDistinguished.map {S' : Type*} [CommRing S'] {ξ : WittVector p S} (h : ξ.IsDistinguished)
    (f : S →+* S') : (WittVector.map f ξ).IsDistinguished := by
  rw [isDistinguished_iff, map_coeff]
  exact (isDistinguished_iff.mp h).map f
end WittVector
end

section
-- DeltaRing
namespace DeltaRing

 def carry (p : ℕ) {A : Type*} [CommSemiring A] (x y : A) : A :=
  ∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : A) * x ^ i * y ^ (p - i)

theorem carry_def (p : ℕ) {A : Type*} [CommSemiring A] (x y : A) :
    carry p x y = ∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : A) * x ^ i * y ^ (p - i) := rfl

@[simp] theorem carry_zero_left (p : ℕ) {A : Type*} [CommSemiring A] (y : A) :
    carry p 0 y = 0 :=
  Finset.sum_eq_zero fun _ hi ↦ by rw [zero_pow (Finset.mem_Ioo.mp hi).1.ne', mul_zero, zero_mul]

@[simp] theorem carry_zero_right (p : ℕ) {A : Type*} [CommSemiring A] (x : A) :
    carry p x 0 = 0 := Finset.sum_eq_zero fun _ hi ↦ by
  rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_Ioo.mp hi).2), mul_zero]

theorem carry_comm (p : ℕ) {A : Type*} [CommSemiring A] (x y : A) : carry p x y = carry p y x := by
  refine Finset.sum_nbij (p - ·)
    (fun i hi ↦ by
      rcases Finset.mem_Ioo.mp hi with ⟨hi0, hip⟩
      exact Finset.mem_Ioo.mpr ⟨Nat.sub_pos_of_lt hip, Nat.sub_lt (hi0.trans hip) hi0⟩)
    (fun i hi j hj hij ↦ by
      dsimp only at hij; have := (Finset.mem_Ioo.mp hi).2.le
      have := (Finset.mem_Ioo.mp hj).2.le; omega)
    (fun j hj ↦ by
      rcases Finset.mem_Ioo.mp hj with ⟨hj0, hjp⟩
      exact ⟨p - j, Finset.mem_Ioo.mpr ⟨Nat.sub_pos_of_lt hjp, Nat.sub_lt (hj0.trans hjp) hj0⟩,
        Nat.sub_sub_self hjp.le⟩)
    fun i hi ↦ by
      have hip := (Finset.mem_Ioo.mp hi).2.le; rw [Nat.choose_symm hip, Nat.sub_sub_self hip]; ring

theorem map_carry (p : ℕ) {A B : Type*} [CommSemiring A] [CommSemiring B]
    {F : Type*} [FunLike F A B] [RingHomClass F A B] (f : F) (x y : A) :
    f (carry p x y) = carry p (f x) (f y) := by simp [carry_def]

theorem carry_mul_distrib (p : ℕ) {A : Type*} [CommSemiring A] (z x y : A) :
    carry p (z * x) (z * y) = z ^ p * carry p x y := by
  rw [carry_def, carry_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mul_pow, mul_pow, show ((p.choose i / p : ℕ) : A) * (z ^ i * x ^ i) *
      (z ^ (p - i) * y ^ (p - i)) = (z ^ i * z ^ (p - i)) *
      (((p.choose i / p : ℕ) : A) * x ^ i * y ^ (p - i)) by ring, ← pow_add,
    Nat.add_sub_of_le (Finset.mem_Ioo.mp hi).2.le]

theorem add_pow_eq_add_pow_add_p_mul_carry {p : ℕ} [Fact p.Prime] {A : Type*} [CommSemiring A]
    (x y : A) : (x + y) ^ p = x ^ p + y ^ p + (p : A) * carry p x y := by
  have hp : p.Prime := Fact.out
  rw [add_pow, Finset.sum_range_succ, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos),
    show (Finset.range p).erase 0 = Finset.Ioo 0 p by ext; simp [Nat.pos_iff_ne_zero, and_comm],
    show ∑ i ∈ Finset.Ioo 0 p, x ^ i * y ^ (p - i) * (p.choose i : A) = (p : A) * carry p x y by
      rw [carry_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases Finset.mem_Ioo.mp hi with ⟨hi0, hip⟩
      rw [show (p.choose i : A) = (p : A) * ((p.choose i / p : ℕ) : A) by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.Prime.dvd_choose_self hp hi0.ne' hip)]]; ring]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
    Nat.sub_self, Nat.choose_self]; ring
end DeltaRing

class DeltaRing (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] where

  delta' : A → A

  delta_zero' : delta' 0 = 0

  delta_one' : delta' 1 = 0

  delta_add' (x y : A) : delta' (x + y) = delta' x + delta' y - DeltaRing.carry p x y

  delta_mul' (x y : A) :
    delta' (x * y) = x ^ p * delta' y + y ^ p * delta' x + (p : A) * delta' x * delta' y

namespace DeltaRing

 def delta (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A] (x : A) : A :=
  DeltaRing.delta' (p := p) x

theorem ext {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] {inst₁ inst₂ : DeltaRing p A}
    (h : ∀ x : A, @delta p _ A _ inst₁ x = @delta p _ A _ inst₂ x) : inst₁ = inst₂ := by
  cases inst₁; cases inst₂; congr; exact funext h
section CoreLaws
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]

@[simp] theorem delta_zero : delta p (0 : A) = 0 := DeltaRing.delta_zero'

@[simp] theorem delta_one : delta p (1 : A) = 0 := DeltaRing.delta_one'

theorem delta_add (x y : A) : delta p (x + y) = delta p x + delta p y - carry p x y :=
  DeltaRing.delta_add' x y

theorem delta_mul (x y : A) :
    delta p (x * y) = x ^ p * delta p y + y ^ p * delta p x + (p : A) * delta p x * delta p y :=
  DeltaRing.delta_mul' x y
end CoreLaws

def frobeniusLift (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A] : A →+* A where
  toFun x := x ^ p + (p : A) * delta p x
  map_zero' := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
  map_one' := by simp
  map_add' x y := by rw [add_pow_eq_add_pow_add_p_mul_carry, delta_add]; ring
  map_mul' x y := by rw [mul_pow, delta_mul]; ring
section DerivedLaws
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]

@[simp]
theorem frobeniusLift_apply (x : A) : frobeniusLift p x = x ^ p + (p : A) * delta p x := rfl

theorem frobeniusLift_sub_pow (x : A) : frobeniusLift p x - x ^ p = (p : A) * delta p x :=
  add_sub_cancel_left _ _

theorem delta_neg (x : A) : delta p (-x) = carry p x (-x) - delta p x := by
  have h := delta_add (p := p) x (-x); rw [add_neg_cancel, delta_zero] at h; linear_combination -h

theorem delta_sub (x y : A) :
    delta p (x - y) = delta p x - delta p y + carry p y (-y) - carry p x (-y) := by
  rw [sub_eq_add_neg, delta_add, delta_neg]; ring
end DerivedLaws

 def compatSubring (p : ℕ) [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
    [DeltaRing p A] [DeltaRing p B] (f : A →+* B) : Subring A where
  carrier := {x : A | f (delta p x) = delta p (f x)}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    change f (delta p (x + y)) = delta p (f (x + y))
    rw [delta_add, map_sub, map_add, map_carry, hx, hy, map_add, delta_add]
  neg_mem' {x} hx := by
    change f (delta p (-x)) = delta p (f (-x))
    rw [delta_neg, map_sub, map_carry, map_neg, hx, delta_neg]
  mul_mem' {x y} hx hy := by
    change f (delta p x) = delta p (f x) at hx; change f (delta p y) = delta p (f y) at hy
    change f (delta p (x * y)) = delta p (f (x * y))
    simp only [delta_mul, map_add, map_mul, map_pow, map_natCast, hx, hy]

@[simp]
theorem mem_compatSubring_iff {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
    [DeltaRing p A] [DeltaRing p B] {f : A →+* B} {x : A} :
    x ∈ compatSubring p f ↔ f (delta p x) = delta p (f x) := Iff.rfl

private theorem eq_of_isSMulRegular_natCast_mul {p : ℕ} {A : Type*} [CommRing A]
    (hp : IsSMulRegular A (p : A)) {x y : A} (h : (p : A) * x = (p : A) * y) : x = y :=
  hp (by simpa only [smul_eq_mul] using h)

def ofFrobeniusLift (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    (hp : IsSMulRegular A (p : A)) (φ : A →+* A) (d : A → A)
    (hd : ∀ x : A, φ x = x ^ p + (p : A) * d x) : DeltaRing p A where
  delta' := d
  delta_zero' := by
    have h0 := hd 0; rw [map_zero, zero_pow (Fact.out : p.Prime).ne_zero, zero_add] at h0
    exact eq_of_isSMulRegular_natCast_mul hp (by rw [← h0, mul_zero])
  delta_one' := by
    have h1 := hd 1; rw [map_one, one_pow] at h1
    exact eq_of_isSMulRegular_natCast_mul hp (by linear_combination -h1)
  delta_add' x y := by
    have hxy := hd (x + y); rw [map_add, hd x, hd y, add_pow_eq_add_pow_add_p_mul_carry] at hxy
    exact eq_of_isSMulRegular_natCast_mul hp (by linear_combination -hxy)
  delta_mul' x y := by
    have hxy := hd (x * y); rw [map_mul, hd x, hd y, mul_pow] at hxy
    exact eq_of_isSMulRegular_natCast_mul hp (by linear_combination -hxy)

noncomputable abbrev ofFrobeniusLiftExists (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    (hp : IsSMulRegular A (p : A)) (φ : A →+* A)
    (hφ : ∀ x : A, ∃ y : A, φ x = x ^ p + (p : A) * y) : DeltaRing p A :=
  ofFrobeniusLift p hp φ (fun x ↦ (hφ x).choose) (fun x ↦ (hφ x).choose_spec)
section TorsionFree
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]

@[simp] theorem delta_ofFrobeniusLift (hp : IsSMulRegular A (p : A)) (φ : A →+* A) (d : A → A)
    (hd : ∀ x : A, φ x = x ^ p + (p : A) * d x) (x : A) :
    @delta p _ A _ (ofFrobeniusLift p hp φ d hd) x = d x := rfl

@[simp] theorem frobeniusLift_ofFrobeniusLift (hp : IsSMulRegular A (p : A)) (φ : A →+* A)
    (d : A → A) (hd : ∀ x : A, φ x = x ^ p + (p : A) * d x) :
    @frobeniusLift p _ A _ (ofFrobeniusLift p hp φ d hd) = φ := by ext x; exact (hd x).symm

theorem frobeniusLift_ofFrobeniusLiftExists (hp : IsSMulRegular A (p : A)) (φ : A →+* A)
    (hφ : ∀ x : A, ∃ y : A, φ x = x ^ p + (p : A) * y) :
    @frobeniusLift p _ A _ (ofFrobeniusLiftExists p hp φ hφ) = φ :=
  frobeniusLift_ofFrobeniusLift hp φ _ _

theorem ext_of_isSMulRegular (hp : IsSMulRegular A (p : A)) {inst₁ inst₂ : DeltaRing p A}
    (hφ : @frobeniusLift p _ A _ inst₁ = @frobeniusLift p _ A _ inst₂) : inst₁ = inst₂ := by
  apply DeltaRing.ext; intro x; have hx := RingHom.congr_fun hφ x; simp only [frobeniusLift_apply, add_right_inj] at hx
  exact eq_of_isSMulRegular_natCast_mul hp hx

private theorem frobeniusLift_delta_of_isSMulRegular [DeltaRing p A]
    (hp : IsSMulRegular A (p : A)) (x : A) :
    frobeniusLift p (delta p x) = delta p (frobeniusLift p x) := by
  have h₁ := congrArg (frobeniusLift p) (frobeniusLift_apply (p := p) x)
  rw [map_add, map_pow, map_mul, map_natCast] at h₁
  exact eq_of_isSMulRegular_natCast_mul hp
    (by linear_combination frobeniusLift_apply (p := p) (frobeniusLift p x) - h₁)
end TorsionFree

instance instInt (p : ℕ) [Fact p.Prime] : DeltaRing p ℤ :=
  ofFrobeniusLift p
    (fun _ _ h ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (by simpa only [smul_eq_mul] using h))
    (RingHom.id ℤ) (fun n ↦ (n - n ^ p) / (p : ℤ)) fun n ↦ by
      have hdvd : (p : ℤ) ∣ n - n ^ p := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.pow_card, sub_self]
      rw [RingHom.id_apply, Int.mul_ediv_cancel' hdvd]; ring
section IntAndCasts
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]

theorem delta_int_def (n : ℤ) : delta p n = (n - n ^ p) / (p : ℤ) := rfl

@[simp] theorem frobeniusLift_int : frobeniusLift p = RingHom.id ℤ :=
  frobeniusLift_ofFrobeniusLift _ _ _ _
variable [DeltaRing p A]

theorem delta_intCast (n : ℤ) : delta p (n : A) = (((n - n ^ p) / (p : ℤ) : ℤ) : A) := by
  simpa [mem_compatSubring_iff, delta_int_def] using
    (intCast_mem (compatSubring p (Int.castRingHom A)) n).symm

theorem delta_natCast (n : ℕ) :
    delta p (n : A) = ((((n : ℤ) - (n : ℤ) ^ p) / (p : ℤ) : ℤ) : A) := by
  simpa only [Int.cast_natCast] using delta_intCast (p := p) (A := A) (n : ℤ)

@[simp] theorem delta_natCast_p : delta p (p : A) = 1 - (p : A) ^ (p - 1) := by
  have hp : p.Prime := Fact.out
  have hpow : (p : ℤ) ^ p = (p : ℤ) * (p : ℤ) ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
  have hdiv : ((p : ℤ) - (p : ℤ) ^ p) / (p : ℤ) = 1 - (p : ℤ) ^ (p - 1) := by
    rw [show (p : ℤ) - (p : ℤ) ^ p = (p : ℤ) * (1 - (p : ℤ) ^ (p - 1)) by rw [hpow]; ring,
      Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  rw [delta_natCast, hdiv]; push_cast; rfl

theorem subsingleton_of_natCast_p_eq_zero (hp0 : (p : A) = 0) : Subsingleton A := by
  have h := delta_natCast_p (p := p) (A := A)
  rw [hp0, delta_zero, zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt), sub_zero] at h
  exact subsingleton_of_zero_eq_one h

theorem natCast_p_ne_zero [Nontrivial A] : (p : A) ≠ 0 := fun hp0 ↦ by
  have := subsingleton_of_natCast_p_eq_zero hp0; exact false_of_nontrivial_of_subsingleton A
end IntAndCasts
end DeltaRing

structure DeltaRingHom (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B]
    [DeltaRing p A] [DeltaRing p B] extends A →+* B where

  map_delta' : ∀ x : A, toFun (DeltaRing.delta p x) = DeltaRing.delta p (toFun x)


namespace DeltaRingHom

protected def id (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [DeltaRing p A] : DeltaRingHom p (A) (A) where
  toRingHom := RingHom.id A; map_delta' _ := rfl
section API
variable {p : ℕ} [Fact p.Prime] {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C]
  [CommRing D] [DeltaRing p A] [DeltaRing p B] [DeltaRing p C] [DeltaRing p D]

instance instFunLike : FunLike (DeltaRingHom p (A) (B)) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

instance instRingHomClass : RingHomClass (DeltaRingHom p (A) (B)) A B where
  map_mul f := f.map_mul'; map_one f := f.map_one'
  map_add f := f.map_add'; map_zero f := f.map_zero'

@[simp] theorem coe_toRingHom (f : DeltaRingHom p (A) (B)) : ⇑f.toRingHom = f := rfl

@[simp] theorem toRingHom_apply (f : DeltaRingHom p (A) (B)) (x : A) : f.toRingHom x = f x := rfl

theorem ext {f g : DeltaRingHom p (A) (B)} (h : ∀ x : A, f x = g x) : f = g := DFunLike.ext f g h

@[simp] theorem map_delta (f : DeltaRingHom p (A) (B)) (x : A) :
    f (DeltaRing.delta p x) = DeltaRing.delta p (f x) := f.map_delta' x

theorem map_frobeniusLift (f : DeltaRingHom p (A) (B)) (x : A) :
    f (DeltaRing.frobeniusLift p x) = DeltaRing.frobeniusLift p (f x) := by
  simp [DeltaRing.frobeniusLift_apply]

@[simp] theorem id_apply (x : A) : DeltaRingHom.id p A x = x := rfl

 def comp (g : DeltaRingHom p (B) (C)) (f : DeltaRingHom p (A) (B)) : DeltaRingHom p (A) (C) where
  toRingHom := g.toRingHom.comp f.toRingHom; map_delta' x := by simp

@[simp]
theorem comp_apply (g : DeltaRingHom p (B) (C)) (f : DeltaRingHom p (A) (B)) (x : A) : g.comp f x = g (f x) := rfl

theorem comp_assoc (h : DeltaRingHom p C D) (g : DeltaRingHom p (B) (C)) (f : DeltaRingHom p (A) (B)) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] theorem id_comp (f : DeltaRingHom p (A) (B)) : (DeltaRingHom.id p B).comp f = f := DeltaRingHom.ext fun _ ↦ rfl

@[simp] theorem comp_id (f : DeltaRingHom p (A) (B)) : f.comp (DeltaRingHom.id p A) = f := DeltaRingHom.ext fun _ ↦ rfl
end API
end DeltaRingHom

def FreeDeltaRing (_p : ℕ) (ι : Type*) : Type _ := MvPolynomial (ι × ℕ) ℤ
namespace FreeDeltaRing

noncomputable instance instCommRing (p : ℕ) (ι : Type*) : CommRing (FreeDeltaRing p ι) :=
  inferInstanceAs (CommRing (MvPolynomial (ι × ℕ) ℤ))

noncomputable instance instIsDomain (p : ℕ) (ι : Type*) : IsDomain (FreeDeltaRing p ι) :=
  inferInstanceAs (IsDomain (MvPolynomial (ι × ℕ) ℤ))

noncomputable instance instCharZero (p : ℕ) (ι : Type*) : CharZero (FreeDeltaRing p ι) :=
  inferInstanceAs (CharZero (MvPolynomial (ι × ℕ) ℤ))

 noncomputable def jet (p : ℕ) {ι : Type*} (i : ι) (k : ℕ) : FreeDeltaRing p ι :=
  MvPolynomial.X (i, k)

 noncomputable def of (p : ℕ) {ι : Type*} (i : ι) : FreeDeltaRing p ι := jet p i 0

theorem of_def (p : ℕ) {ι : Type*} (i : ι) : of p i = jet p i 0 := rfl

 noncomputable def jetFrobeniusHom (p : ℕ) (ι : Type*) :
    FreeDeltaRing p ι →+* FreeDeltaRing p ι :=
  MvPolynomial.eval₂Hom (Int.castRingHom (FreeDeltaRing p ι))
    fun ik ↦ jet p ik.1 ik.2 ^ p + (p : FreeDeltaRing p ι) * jet p ik.1 (ik.2 + 1)

private theorem jetLiftExists (p : ℕ) [Fact p.Prime] (ι : Type*) :
    ∀ f, ∃ g, jetFrobeniusHom p ι f = f ^ p + (p : FreeDeltaRing p ι) * g :=
  fun f ↦ by
      let S : Subring (FreeDeltaRing p ι) :=
        { carrier := {x | ∃ g, jetFrobeniusHom p ι x = x ^ p + (p : FreeDeltaRing p ι) * g}
          zero_mem' := ⟨0, by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩
          one_mem' := ⟨0, by simp⟩
          add_mem' := fun {x y} ⟨gx, hgx⟩ ⟨gy, hgy⟩ ↦ ⟨gx + gy - DeltaRing.carry p x y, by
            rw [map_add, hgx, hgy, DeltaRing.add_pow_eq_add_pow_add_p_mul_carry]; ring⟩
          neg_mem' := fun {x} ⟨gx, hgx⟩ ↦ ⟨DeltaRing.carry p x (-x) - gx, by
            have h0 := DeltaRing.add_pow_eq_add_pow_add_p_mul_carry (p := p) x (-x)
            rw [add_neg_cancel, zero_pow (Fact.out : p.Prime).ne_zero] at h0
            rw [map_neg, hgx]; linear_combination h0⟩
          mul_mem' := fun {x y} ⟨gx, hgx⟩ ⟨gy, hgy⟩ ↦
            ⟨x ^ p * gy + y ^ p * gx + (p : FreeDeltaRing p ι) * gx * gy, by
              rw [map_mul, hgx, hgy, mul_pow]; ring⟩ }
      refine MvPolynomial.induction_on (motive := fun q : FreeDeltaRing p ι ↦ q ∈ S) f
        (fun n ↦ by
          change (MvPolynomial.C n : FreeDeltaRing p ι) ∈ S
          rw [MvPolynomial.C_eq_smul_one, zsmul_one]; exact intCast_mem S n)
        (fun _ _ hP hQ ↦ S.add_mem hP hQ)
        fun _ ik hP ↦ S.mul_mem hP ⟨jet p ik.1 (ik.2 + 1), MvPolynomial.eval₂_X _ _ ik⟩
section DeltaAPI
noncomputable instance instDeltaRing (p : ℕ) [Fact p.Prime] {ι : Type*} :
    DeltaRing p (FreeDeltaRing p ι) :=
  DeltaRing.ofFrobeniusLiftExists p
    (fun _ _ h ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (by simpa only [smul_eq_mul] using h))
    (jetFrobeniusHom p ι) (jetLiftExists p ι)
variable {p : ℕ} [Fact p.Prime] {ι : Type*}

@[simp]
theorem delta_jet (i : ι) (k : ℕ) : DeltaRing.delta p (jet p i k) = jet p i (k + 1) := by
  have h1 := DeltaRing.frobeniusLift_apply (p := p) (jet p i k)
  have hφ : DeltaRing.frobeniusLift p = jetFrobeniusHom p ι :=
    DeltaRing.frobeniusLift_ofFrobeniusLiftExists
      (fun _ _ h ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
        (by simpa only [smul_eq_mul] using h)) (jetFrobeniusHom p ι) (jetLiftExists p ι)
  have h2 : jetFrobeniusHom p ι (jet p i k) =
      jet p i k ^ p + (p : FreeDeltaRing p ι) * jet p i (k + 1) := MvPolynomial.eval₂_X _ _ (i, k)
  rw [RingHom.congr_fun hφ (jet p i k), h2, add_right_inj] at h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h1.symm

theorem delta_iterate_of (i : ι) (k : ℕ) : (DeltaRing.delta p)^[k] (of p i) = jet p i k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, delta_jet]
variable {A : Type*} [CommRing A] [DeltaRing p A]

 noncomputable def lift (v : ι → A) : DeltaRingHom p (FreeDeltaRing p ι) A where
  toRingHom := MvPolynomial.eval₂Hom (Int.castRingHom A)
    fun ik : ι × ℕ ↦ (DeltaRing.delta p)^[ik.2] (v ik.1)
  map_delta' f := by
    let ev : FreeDeltaRing p ι →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A)
      fun ik : ι × ℕ ↦ (DeltaRing.delta p)^[ik.2] (v ik.1)
    let S : Subring (FreeDeltaRing p ι) := DeltaRing.compatSubring p ev
    refine MvPolynomial.induction_on (motive := fun q : FreeDeltaRing p ι ↦ q ∈ S) f
      (fun n ↦ by
        change (MvPolynomial.C n : FreeDeltaRing p ι) ∈ S
        rw [MvPolynomial.C_eq_smul_one, zsmul_one]; exact intCast_mem S n)
      (fun _ _ hP hQ ↦ S.add_mem hP hQ) fun _ ik hP ↦ S.mul_mem hP ?_
    change ev (DeltaRing.delta p (jet p ik.1 ik.2)) = DeltaRing.delta p (ev (jet p ik.1 ik.2))
    rw [delta_jet, show ev (jet p ik.1 (ik.2 + 1)) = _ from MvPolynomial.eval₂_X _ _ _,
      show ev (jet p ik.1 ik.2) = _ from MvPolynomial.eval₂_X _ _ _, Function.iterate_succ_apply']

 noncomputable def liftEquiv : (DeltaRingHom p (FreeDeltaRing p ι) A) ≃ (ι → A) where
  toFun f i := f (of p i)
  invFun v := lift v
  left_inv f := by
    apply DeltaRingHom.ext; intro P; change (lift (fun i ↦ f (of p i))).toRingHom P = f.toRingHom P
    refine RingHom.congr_fun ((MvPolynomial.homEquiv (σ := ι × ℕ) (S := A)).injective ?_) P
    funext ⟨i, k⟩
    refine (MvPolynomial.eval₂_X (Int.castRingHom A)
      (fun ik : ι × ℕ ↦ (DeltaRing.delta p)^[ik.2] (f (of p ik.1))) (i, k)).trans ?_
    change (DeltaRing.delta p)^[k] (f (of p i)) = f (jet p i k)
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, ← f.map_delta, delta_jet]
  right_inv v := funext fun i ↦ MvPolynomial.eval₂_X _ _ (i, 0)

@[simp]
theorem liftEquiv_apply (f : DeltaRingHom p (FreeDeltaRing p ι) A) (i : ι) : liftEquiv f i = f (of p i) := rfl

@[simp]
theorem liftEquiv_symm_apply_of (v : ι → A) (i : ι) : liftEquiv.symm v (of p i) = v i :=
  congrFun (liftEquiv.apply_symm_apply v) i

@[simp]
theorem liftEquiv_symm_apply_jet (v : ι → A) (i : ι) (k : ℕ) :
    liftEquiv.symm v (jet p i k) = (DeltaRing.delta p)^[k] (v i) := by
  rw [← delta_iterate_of]
  induction k with
  | zero => exact liftEquiv_symm_apply_of v i
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      (liftEquiv.symm v).map_delta, ih]
end DeltaAPI
end FreeDeltaRing

namespace DeltaRing

theorem frobeniusLift_delta {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    (x : A) : frobeniusLift p (delta p x) = delta p (frobeniusLift p x) := by
  let ev : DeltaRingHom p (FreeDeltaRing p Unit) (A) := FreeDeltaRing.liftEquiv.symm (fun _ ↦ x)
  have hp : IsSMulRegular (FreeDeltaRing p Unit) (p : FreeDeltaRing p Unit) :=
    fun _ _ h ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (by simpa only [smul_eq_mul] using h)
  have hev := congrArg ev (frobeniusLift_delta_of_isSMulRegular hp (FreeDeltaRing.of p ()))
  rwa [ev.map_frobeniusLift, ev.map_delta, ev.map_delta, ev.map_frobeniusLift,
    FreeDeltaRing.liftEquiv_symm_apply_of (fun _ ↦ x) ()] at hev
section WittTwoHelpers
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
private theorem witt_ghostComponent_one (z : WittVector p A) :
    WittVector.ghostComponent 1 z = z.coeff 0 ^ p + (p : A) * z.coeff 1 := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_one]; simp; ring

private theorem witt_add_coeff_one (x y : WittVector p A) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 - carry p (x.coeff 0) (y.coeff 0) := by
  let X₀ : WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ) := WittVector.mk p (MvPolynomial.X ⟨0, ·⟩)
  let Y₀ : WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ) := WittVector.mk p (MvPolynomial.X ⟨1, ·⟩)
  have hS : (X₀ + Y₀).coeff 1 = X₀.coeff 1 + Y₀.coeff 1 - carry p (X₀.coeff 0) (Y₀.coeff 0) := by
    have hg := map_add (WittVector.ghostComponent (p := p) 1) X₀ Y₀
    rw [witt_ghostComponent_one, witt_ghostComponent_one, witt_ghostComponent_one,
      WittVector.add_coeff_zero, add_pow_eq_add_pow_add_p_mul_carry] at hg
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (by linear_combination hg)
  let ev : MvPolynomial (Fin 2 × ℕ) ℤ →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A)
    fun ik : Fin 2 × ℕ ↦ if ik.1 = 0 then x.coeff ik.2 else y.coeff ik.2
  have hX : WittVector.map ev X₀ = x := by
    ext k; rw [WittVector.map_coeff]; exact MvPolynomial.eval₂_X _ _ (0, k)
  have hY : WittVector.map ev Y₀ = y := by
    ext k; rw [WittVector.map_coeff]; exact MvPolynomial.eval₂_X _ _ (1, k)
  have hev := congrArg ev hS
  rw [← WittVector.map_coeff, map_add (WittVector.map ev), hX, hY, map_sub, map_add,
    map_carry] at hev
  rwa [show ev (X₀.coeff 0) = x.coeff 0 from MvPolynomial.eval₂_X _ _ (0, 0),
    show ev (X₀.coeff 1) = x.coeff 1 from MvPolynomial.eval₂_X _ _ (0, 1),
    show ev (Y₀.coeff 0) = y.coeff 0 from MvPolynomial.eval₂_X _ _ (1, 0),
    show ev (Y₀.coeff 1) = y.coeff 1 from MvPolynomial.eval₂_X _ _ (1, 1)] at hev

private theorem truncatedWittTwo_add_coeff_one (x y : TruncatedWittVector p 2 A) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 - carry p (x.coeff 0) (y.coeff 0) := by
  change (WittVector.truncateFun 2 (x.out + y.out)).coeff 1 = _
  rw [WittVector.coeff_truncateFun, Fin.val_one, witt_add_coeff_one]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (TruncatedWittVector.coeff_out x 1) (TruncatedWittVector.coeff_out y 1))
    (congrArg₂ (carry p) (TruncatedWittVector.coeff_out x 0) (TruncatedWittVector.coeff_out y 0))

private theorem truncatedWittTwo_mul_coeff_one (x y : TruncatedWittVector p 2 A) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 +
      (p : A) * x.coeff 1 * y.coeff 1 := by
  change (WittVector.truncateFun 2 (x.out * y.out)).coeff 1 = _
  rw [WittVector.coeff_truncateFun, Fin.val_one, WittVector.mul_coeff_one,
    ← TruncatedWittVector.coeff_out x 0, ← TruncatedWittVector.coeff_out y 0,
    ← TruncatedWittVector.coeff_out x 1, ← TruncatedWittVector.coeff_out y 1]; rfl
end WittTwoHelpers

noncomputable def wittTwoSection (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [DeltaRing p A] :
    A →+* TruncatedWittVector p 2 A where
  toFun a := TruncatedWittVector.mk p fun i ↦ if i = 0 then a else delta p a
  map_zero' := TruncatedWittVector.ext <| Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
  map_one' := TruncatedWittVector.ext <| Fin.forall_fin_two.mpr
    ⟨by simp only [TruncatedWittVector.coeff_mk, ↓reduceIte]
        exact (WittVector.one_coeff_zero p A).symm,
     by simp only [TruncatedWittVector.coeff_mk, one_ne_zero, ↓reduceIte, delta_one]
        exact (WittVector.one_coeff_eq_of_pos p A 1 one_pos).symm⟩
  map_add' a b := TruncatedWittVector.ext <| Fin.forall_fin_two.mpr
    ⟨by change _ = (WittVector.truncateFun 2 (_ + _)).coeff 0
        rw [WittVector.coeff_truncateFun, Fin.val_zero, WittVector.add_coeff_zero,
          ← Fin.val_zero (n := 2), TruncatedWittVector.coeff_out, TruncatedWittVector.coeff_out]
        simp, by simp [truncatedWittTwo_add_coeff_one, delta_add]⟩
  map_mul' a b := TruncatedWittVector.ext <| Fin.forall_fin_two.mpr
    ⟨by change _ = (WittVector.truncateFun 2 (_ * _)).coeff 0
        rw [WittVector.coeff_truncateFun, Fin.val_zero, WittVector.mul_coeff_zero,
          ← Fin.val_zero (n := 2), TruncatedWittVector.coeff_out, TruncatedWittVector.coeff_out]
        simp, by simp [truncatedWittTwo_mul_coeff_one, delta_mul]⟩

noncomputable def ofWittTwoSection (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    (s : A →+* TruncatedWittVector p 2 A) (hs : ∀ a : A, (s a).coeff 0 = a) : DeltaRing p A where
  delta' a := (s a).coeff 1; delta_zero' := by simp
  delta_one' := by rw [map_one]; exact WittVector.one_coeff_eq_of_pos p A 1 one_pos
  delta_add' x y := by rw [map_add, truncatedWittTwo_add_coeff_one, hs x, hs y]
  delta_mul' x y := by rw [map_mul, truncatedWittTwo_mul_coeff_one, hs x, hs y]
section WittTwoAPI
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]

@[simp] theorem wittTwoSection_coeff_zero [DeltaRing p A] (a : A) :
    (wittTwoSection p A a).coeff 0 = a := rfl

@[simp] theorem wittTwoSection_coeff_one [DeltaRing p A] (a : A) :
    (wittTwoSection p A a).coeff 1 = delta p a := rfl

@[simp] theorem delta_ofWittTwoSection (s : A →+* TruncatedWittVector p 2 A)
    (hs : ∀ a : A, (s a).coeff 0 = a) (a : A) :
    @delta p _ A _ (ofWittTwoSection p s hs) a = (s a).coeff 1 := rfl

 noncomputable def equivWittTwoSection :
    DeltaRing p A ≃ { s : A →+* TruncatedWittVector p 2 A // ∀ a : A, (s a).coeff 0 = a } where
  toFun inst := ⟨@wittTwoSection p _ A _ inst, fun a ↦ @wittTwoSection_coeff_zero p _ A _ inst a⟩
  invFun s := ofWittTwoSection p s.1 s.2
  left_inv inst := DeltaRing.ext fun _ ↦ rfl
  right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext <| RingHom.ext fun a ↦
    TruncatedWittVector.ext (Fin.forall_fin_two.mpr ⟨(hs a).symm, rfl⟩)

@[simp] theorem equivWittTwoSection_apply_coe (inst : DeltaRing p A) :
    (equivWittTwoSection inst : A →+* TruncatedWittVector p 2 A) = @wittTwoSection p _ A _ inst :=
  rfl

@[simp] theorem equivWittTwoSection_symm_apply
    (s : { s : A →+* TruncatedWittVector p 2 A // ∀ a : A, (s a).coeff 0 = a }) :
    equivWittTwoSection.symm s = ofWittTwoSection p s.1 s.2 := rfl
end WittTwoAPI

def IsDistinguished (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A] (d : A) :
    Prop := IsUnit (delta p d)
section Distinguished
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]

@[simp]
theorem isDistinguished_iff {d : A} : IsDistinguished p d ↔ IsUnit (delta p d) := Iff.rfl


end Distinguished

end DeltaRing
end

section
-- CartierWittDivisor
namespace WittVector

section UniversalIdentities

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]


@[simp] theorem map_frobenius (f : R →+* S) (x : WittVector p R) :
    map f (frobenius x) = frobenius (map f x) := by
  ext n; simp only [map_coeff, coeff_frobenius, MvPolynomial.aeval_eq_eval₂Hom,
    MvPolynomial.map_eval₂Hom]
  exact MvPolynomial.eval₂Hom_congr (RingHom.ext_int _ _) (by ext k; simp) rfl

private theorem frobenius_teichmuller_punit_int (x : MvPolynomial PUnit.{1} ℤ) :
    frobenius (teichmuller p x) = teichmuller p x ^ p := by
  have hrat (y : MvPolynomial PUnit.{1} ℚ) : frobenius (teichmuller p y) = teichmuller p y ^ p :=
    (ghostMap.bijective_of_invertible p (MvPolynomial PUnit.{1} ℚ)).injective <|
      funext fun n ↦ by simp [ghostComponent_frobenius, pow_succ, pow_mul]
  refine map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  rw [map_frobenius, map_teichmuller, hrat, map_pow, map_teichmuller]

@[simp] theorem frobenius_teichmuller_eq_pow (r : R) :
    frobenius (teichmuller p r) = teichmuller p r ^ p := by
  let φ : MvPolynomial PUnit.{1} ℤ →+* R := (MvPolynomial.aeval (fun _ : PUnit.{1} ↦ r)).toRingHom
  have hr : φ (MvPolynomial.X PUnit.unit) = r := MvPolynomial.aeval_X _ PUnit.unit
  rw [← hr, ← map_teichmuller p φ, ← map_frobenius, frobenius_teichmuller_punit_int, map_pow]

theorem verschiebung_mul_verschiebung (x y : WittVector p R) :
    verschiebung x * verschiebung y = verschiebung (x * y * (p : WittVector p R)) := by
  have : IsPoly₂ p fun {R} [CommRing R] (x y : WittVector p R) ↦ verschiebung x * verschiebung y :=
    IsPoly₂.comp (hh := mulIsPoly₂) (hf := verschiebung_isPoly) (hg := verschiebung_isPoly)
  have hmulP : IsPoly p fun {R} [CommRing R] (z : WittVector p R) ↦ z * (p : WittVector p R) := mulN_isPoly p p
  have : IsPoly₂ p fun {R} [CommRing R] (x y : WittVector p R) ↦ verschiebung (x * y * (p : WittVector p R)) :=
    IsPoly.comp₂ (hg := verschiebung_isPoly) (hf := IsPoly.comp₂ (hg := hmulP) (hf := mulIsPoly₂))
  ghost_calc x y; rintro (_ | n)
  · simp [ghostComponent_zero_verschiebung]
  · simp only [map_mul, map_natCast, ghostComponent_verschiebung]; ring

private instance powIsPoly : ∀ m : ℕ, IsPoly p fun {R} [CommRing R] (x : WittVector p R) ↦ x ^ m
  | 0 => by simpa [pow_zero] using oneIsPoly (p := p)
  | m + 1 => by
    have ih := powIsPoly m
    simpa [pow_succ] using IsPoly₂.diag
      (hf := IsPoly₂.comp (hh := mulIsPoly₂) (hf := ih) (hg := idIsPolyI' p))

private theorem mulPowP_isPoly :
    ∀ m : ℕ, IsPoly p fun {R} [CommRing R] (x : WittVector p R) ↦ (p : WittVector p R) ^ m * x
  | 0 => by simpa using idIsPolyI' p
  | m + 1 => by
    have ih := mulPowP_isPoly m
    have hmulP : IsPoly p fun {R} [CommRing R] (z : WittVector p R) ↦ z * (p : WittVector p R) := mulN_isPoly p p
    have hfn : (fun {R} [CommRing R] (x : WittVector p R) ↦ (p : WittVector p R) ^ (m + 1) * x) =
        fun {R} [CommRing R] (x : WittVector p R) ↦ ((p : WittVector p R) ^ m * x) * (p : WittVector p R) := by
      funext R _ x; rw [pow_succ]; ring
    exact hfn ▸ IsPoly.comp (hg := hmulP) (hf := ih)

theorem verschiebung_pow_p (u : WittVector p R) :
    verschiebung u ^ p = (p : WittVector p R) ^ (p - 1) * verschiebung (u ^ p) := by
  have : IsPoly p fun {R} [CommRing R] (u : WittVector p R) ↦ verschiebung u ^ p :=
    IsPoly.comp (hg := powIsPoly p) (hf := verschiebung_isPoly)
  have hmul : IsPoly p fun {R} [CommRing R] (z : WittVector p R) ↦ (p : WittVector p R) ^ (p - 1) * z :=
    mulPowP_isPoly (p - 1)
  have : IsPoly p fun {R} [CommRing R] (u : WittVector p R) ↦ (p : WittVector p R) ^ (p - 1) * verschiebung (u ^ p) :=
    IsPoly.comp (hg := hmul) (hf := IsPoly.comp (hg := verschiebung_isPoly) (hf := powIsPoly p))
  ghost_calc u; rintro (_ | n)
  · simp [ghostComponent_zero_verschiebung, zero_pow hp.out.ne_zero]
  · simp only [map_pow, map_mul, map_natCast, ghostComponent_verschiebung, mul_pow]
    rw [← mul_assoc ((p : R) ^ (p - 1)), ← pow_succ, Nat.sub_add_cancel hp.out.pos]

end UniversalIdentities
end WittVector
end

section
-- WittCofree


namespace WittVector

section WittDelta

variable {p : ℕ} [hp : Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

private theorem eq_teichmuller_add_verschiebung_mk_succ (x : WittVector p R) :
    x = teichmuller p (x.coeff 0) + verschiebung (mk p fun n ↦ x.coeff (n + 1)) := by
  ext (_ | n) <;> simp

variable (p) in

 noncomputable def wittDelta (x : WittVector p R) : WittVector p R :=
  let u : WittVector p R := mk p fun n ↦ x.coeff (n + 1)
  u - (p : WittVector p R) ^ (p - 2) * verschiebung (u ^ p) -
    DeltaRing.carry p (teichmuller p (x.coeff 0)) (verschiebung u)

variable (p) in

theorem wittDelta_def (x : WittVector p R) :
    wittDelta p x = (let u : WittVector p R := mk p fun n ↦ x.coeff (n + 1)
      u - (p : WittVector p R) ^ (p - 2) * verschiebung (u ^ p) -
        DeltaRing.carry p (teichmuller p (x.coeff 0)) (verschiebung u)) := rfl

theorem frobenius_eq_pow_add_p_mul_wittDelta (x : WittVector p R) :
    frobenius x = x ^ p + (p : WittVector p R) * wittDelta p x := by
  set u : WittVector p R := mk p fun n ↦ x.coeff (n + 1)
  have hx : x = teichmuller p (x.coeff 0) + verschiebung u :=
    eq_teichmuller_add_verschiebung_mk_succ x
  have hp_pow : (p : WittVector p R) * (p : WittVector p R) ^ (p - 2) = (p : WittVector p R) ^ (p - 1) := by
    have hsub : p - 2 + 1 = p - 1 := by have := hp.out.two_le; omega
    rw [← pow_succ', hsub]
  have hfx : frobenius x = teichmuller p (x.coeff 0) ^ p + (p : WittVector p R) * u := by
    conv_lhs => rw [hx]
    rw [map_add, frobenius_teichmuller_eq_pow, frobenius_verschiebung, mul_comm u]
  have hxp : x ^ p = teichmuller p (x.coeff 0) ^ p + (p : WittVector p R) ^ (p - 1) * verschiebung (u ^ p) +
      (p : WittVector p R) * DeltaRing.carry p (teichmuller p (x.coeff 0)) (verschiebung u) := by
    conv_lhs => rw [hx]
    rw [DeltaRing.add_pow_eq_add_pow_add_p_mul_carry, verschiebung_pow_p]
  rw [hfx, hxp, wittDelta_def]
  change teichmuller p (x.coeff 0) ^ p + (p : WittVector p R) * u =
    teichmuller p (x.coeff 0) ^ p + (p : WittVector p R) ^ (p - 1) * verschiebung (u ^ p) +
      (p : WittVector p R) * DeltaRing.carry p (teichmuller p (x.coeff 0)) (verschiebung u) +
      (p : WittVector p R) * (u - (p : WittVector p R) ^ (p - 2) * verschiebung (u ^ p) -
        DeltaRing.carry p (teichmuller p (x.coeff 0)) (verschiebung u))
  linear_combination hp_pow * verschiebung (u ^ p)

@[simp] theorem map_wittDelta (g : R →+* S) (x : WittVector p R) :
    map g (wittDelta p x) = wittDelta p (map g x) := by
  have hu : map g (mk p fun n ↦ x.coeff (n + 1)) = mk p fun n ↦ (map g x).coeff (n + 1) := by
    ext n; simp [map_coeff]
  rw [wittDelta_def, wittDelta_def]
  simp only [map_sub, map_mul, map_pow, map_natCast, map_verschiebung, DeltaRing.map_carry,
    map_teichmuller, map_coeff, hu]

private theorem isSMulRegular_p_witt_mvPolynomial (σ : Type*) :
    IsSMulRegular (WittVector p (MvPolynomial σ ℤ)) (p : WittVector p (MvPolynomial σ ℤ)) := fun x y hxy ↦ by
  have hinj_map : Function.Injective
      (map (MvPolynomial.map (Int.castRingHom ℚ) : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ) :
        WittVector p (MvPolynomial σ ℤ) →+* WittVector p (MvPolynomial σ ℚ)) :=
    map_injective _ (MvPolynomial.map_injective _ Int.cast_injective)
  refine hinj_map ((ghostMap.bijective_of_invertible p (MvPolynomial σ ℚ)).injective
    (funext fun n ↦ ?_))
  have hxy' : (p : WittVector p (MvPolynomial σ ℤ)) * x = (p : WittVector p (MvPolynomial σ ℤ)) * y := by
    simpa only [smul_eq_mul] using hxy
  have hn := congrFun (congrArg ghostMap (congrArg
    (map (MvPolynomial.map (Int.castRingHom ℚ))) hxy')) n
  simp only [map_mul, map_natCast, ghostMap_apply] at hn
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) hn

private theorem wittDelta_laws :
    wittDelta p (0 : WittVector p R) = 0 ∧ wittDelta p (1 : WittVector p R) = 0 ∧
    (∀ x y : WittVector p R, wittDelta p (x + y) = wittDelta p x + wittDelta p y - DeltaRing.carry p x y) ∧
    (∀ x y : WittVector p R, wittDelta p (x * y) = x ^ p * wittDelta p y + y ^ p * wittDelta p x +
      (p : WittVector p R) * wittDelta p x * wittDelta p y) := by
  let P := MvPolynomial R ℤ
  let instP : DeltaRing p (WittVector p P) :=
    DeltaRing.ofFrobeniusLift p (isSMulRegular_p_witt_mvPolynomial R)
      (frobenius : WittVector p P →+* WittVector p P) (wittDelta p)
      frobenius_eq_pow_add_p_mul_wittDelta
  let q : P →+* R := (MvPolynomial.aeval (id : R → R)).toRingHom
  have hmap_surj : Function.Surjective (map q : WittVector p P →+* WittVector p R) :=
    map_surjective q fun r ↦ ⟨MvPolynomial.X r, MvPolynomial.aeval_X id r⟩
  refine ⟨?_, ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have hm := congrArg (map q) (@DeltaRing.delta_zero p _ (WittVector p P) _ instP)
    simpa only [DeltaRing.delta_ofFrobeniusLift, map_wittDelta, map_zero] using hm
  · have hm := congrArg (map q) (@DeltaRing.delta_one p _ (WittVector p P) _ instP)
    simpa only [DeltaRing.delta_ofFrobeniusLift, map_wittDelta, map_one, map_zero] using hm
  · obtain ⟨x₀, rfl⟩ := hmap_surj x; obtain ⟨y₀, rfl⟩ := hmap_surj y
    have hm := congrArg (map q) (@DeltaRing.delta_add p _ (WittVector p P) _ instP x₀ y₀)
    simpa only [DeltaRing.delta_ofFrobeniusLift, map_wittDelta, map_add, map_sub,
      DeltaRing.map_carry] using hm
  · obtain ⟨x₀, rfl⟩ := hmap_surj x; obtain ⟨y₀, rfl⟩ := hmap_surj y
    have hm := congrArg (map q) (@DeltaRing.delta_mul p _ (WittVector p P) _ instP x₀ y₀)
    simpa only [DeltaRing.delta_ofFrobeniusLift, map_wittDelta, map_mul, map_add, map_pow,
      map_natCast] using hm

@[simp] theorem wittDelta_zero : wittDelta p (0 : WittVector p R) = 0 := wittDelta_laws.1

@[simp] theorem wittDelta_one : wittDelta p (1 : WittVector p R) = 0 := wittDelta_laws.2.1

theorem wittDelta_add (x y : WittVector p R) :
    wittDelta p (x + y) = wittDelta p x + wittDelta p y - DeltaRing.carry p x y :=
  wittDelta_laws.2.2.1 x y

theorem wittDelta_mul (x y : WittVector p R) :
    wittDelta p (x * y) = x ^ p * wittDelta p y + y ^ p * wittDelta p x +
      (p : WittVector p R) * wittDelta p x * wittDelta p y := wittDelta_laws.2.2.2 x y

variable (p R) in

noncomputable instance instDeltaRing : DeltaRing p (WittVector p R) :=
  ⟨wittDelta p, wittDelta_zero, wittDelta_one, wittDelta_add, wittDelta_mul⟩

theorem delta_eq_wittDelta (x : WittVector p R) : DeltaRing.delta p x = wittDelta p x := rfl

@[simp] theorem frobeniusLift_eq_frobenius :
    DeltaRing.frobeniusLift p = (frobenius : WittVector p R →+* WittVector p R) := by
  ext x : 1
  rw [DeltaRing.frobeniusLift_apply, delta_eq_wittDelta, frobenius_eq_pow_add_p_mul_wittDelta]

@[simp] theorem delta_coeff_zero (x : WittVector p R) :
    (DeltaRing.delta p x).coeff 0 = x.coeff 1 := by
  change (constantCoeff (p := p) (R := R)) (wittDelta p x) = x.coeff 1; rw [wittDelta_def]
  simp only [map_sub, map_mul, DeltaRing.map_carry, constantCoeff_apply, verschiebung_coeff_zero,
    mul_zero, DeltaRing.carry_zero_right, sub_zero, coeff_mk]

theorem deltaRing_isDistinguished_iff [CharP S p] (ξ : WittVector p S) :
    DeltaRing.IsDistinguished p ξ ↔ ξ.IsDistinguished := by
  rw [DeltaRing.isDistinguished_iff, isUnit_iff_isUnit_coeff_zero, delta_coeff_zero,
    isDistinguished_iff]

variable (p) in

 noncomputable def mapDeltaRingHom (g : R →+* S) :
    DeltaRingHom p (WittVector p R) (WittVector p S) where
  toRingHom := map g
  map_delta' x := map_wittDelta g x

theorem mapDeltaRingHom_def (g : R →+* S) : (mapDeltaRingHom p g).toRingHom = map g := rfl

@[simp] theorem mapDeltaRingHom_apply (g : R →+* S) (x : WittVector p R) :
    mapDeltaRingHom p g x = map g x := rfl

@[simp] theorem mapDeltaRingHom_id :
    mapDeltaRingHom p (RingHom.id R) = DeltaRingHom.id p (WittVector p R) := by apply DeltaRingHom.ext; intro x; simp

@[simp] theorem mapDeltaRingHom_comp (h : S →+* T) (g : R →+* S) :
    mapDeltaRingHom p (h.comp g) = (mapDeltaRingHom p h).comp (mapDeltaRingHom p g) := by
  apply DeltaRingHom.ext; intro x; ext n; simp [map_coeff]

end WittDelta

section CofreeAdjunction

variable {p : ℕ} [hp : Fact p.Prime] {A B R S : Type*} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] [CommRing R] [CommRing S]

private theorem ghostComponent_eq_of_coeff_lt_zero {x : WittVector p R} {n : ℕ}
    (hx : ∀ i < n, x.coeff i = 0) :
    ghostComponent n x = (p : R) ^ n * x.coeff n := by
  rw [ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ, tsub_self, pow_zero,
    pow_one]
  have hsum : ∑ i ∈ Finset.range n, (p : R) ^ i * x.coeff i ^ p ^ (n - i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [hx i (Finset.mem_range.mp hi), zero_pow (pow_ne_zero _ hp.out.ne_zero), mul_zero]
  rw [hsum, zero_add]

private theorem sub_coeff_eq_of_lt_eq {x y : WittVector p R} {n : ℕ} (h : ∀ i < n, x.coeff i = y.coeff i) :
    (x - y).coeff n = x.coeff n - y.coeff n := by
  let P := MvPolynomial (Fin 2 × ℕ) ℤ
  let X₀ : WittVector p P := mk p fun i ↦ MvPolynomial.X (0, i)
  let Y₀ : WittVector p P := mk p fun i ↦ if i < n then MvPolynomial.X (0, i) else MvPolynomial.X (1, i)
  have hXY_lt : ∀ i < n, X₀.coeff i = Y₀.coeff i := fun i hi ↦ by simp only [X₀, Y₀, coeff_mk, hi, ↓reduceIte]
  have hghost_sub : ghostComponent n (X₀ - Y₀) = (p : P) ^ n * (X₀ - Y₀).coeff n :=
    ghostComponent_eq_of_coeff_lt_zero (le_coeff_eq_iff_le_sub_coeff_eq_zero.mp hXY_lt)
  have hghost_diff : ghostComponent n X₀ - ghostComponent n Y₀ =
      (p : P) ^ n * (X₀.coeff n - Y₀.coeff n) := by
    rw [ghostComponent_apply, ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial,
      Finset.sum_range_succ, Finset.sum_range_succ, tsub_self, pow_zero, pow_one]
    have hsum : (∑ i ∈ Finset.range n, (p : P) ^ i * X₀.coeff i ^ p ^ (n - i)) =
        ∑ i ∈ Finset.range n, (p : P) ^ i * Y₀.coeff i ^ p ^ (n - i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hXY_lt i (Finset.mem_range.mp hi)]
    rw [hsum]; ring
  have hP : (X₀ - Y₀).coeff n = X₀.coeff n - Y₀.coeff n := by
    rw [← map_sub] at hghost_diff
    exact mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero))
      (hghost_sub.symm.trans hghost_diff)
  let φ : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    fun ik ↦ if ik.1 = 0 then x.coeff ik.2 else y.coeff ik.2
  have hφX : map φ X₀ = x := by ext i; rw [map_coeff]; exact MvPolynomial.eval₂_X _ _ (0, i)
  have hφY : map φ Y₀ = y := by
    ext i; rw [map_coeff]; simp only [Y₀, coeff_mk]; split_ifs with hi
    · exact (MvPolynomial.eval₂_X _ _ (0, i)).trans (h i hi)
    · exact MvPolynomial.eval₂_X _ _ (1, i)
  have hev := congrArg φ hP
  rwa [← map_coeff, map_sub (map φ), hφX, hφY, map_sub, ← map_coeff, hφX, ← map_coeff, hφY] at hev

omit hp in
private theorem init_eq_iff_coeff_lt {x y : WittVector p R} {n : ℕ} :
    init n x = init n y ↔ ∀ i < n, x.coeff i = y.coeff i := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ext fun i ↦ ?_⟩
  · simpa only [init, select, coeff_mk, hi, ↓reduceIte] using congrArg (fun z : WittVector p R ↦ z.coeff i) h
  · simp only [init, select, coeff_mk]; split_ifs with hi
    · exact h i hi
    · rfl

private theorem coeff_lt_verschiebung {x y : WittVector p R} {n : ℕ} (h : ∀ i < n, x.coeff i = y.coeff i) :
    ∀ i < n + 1, (verschiebung x).coeff i = (verschiebung y).coeff i
  | 0, _ => by simp
  | i + 1, hi => by simpa using h i (Nat.lt_of_succ_lt_succ hi)

private theorem coeff_lt_add {x₁ x₂ y₁ y₂ : WittVector p R} {n : ℕ}
    (hx : ∀ i < n, x₁.coeff i = x₂.coeff i) (hy : ∀ i < n, y₁.coeff i = y₂.coeff i) :
    ∀ i < n, (x₁ + y₁).coeff i = (x₂ + y₂).coeff i := by
  rw [← init_eq_iff_coeff_lt] at hx hy ⊢; rw [init_add, init_add x₂, hx, hy]

private theorem coeff_lt_sub {x₁ x₂ y₁ y₂ : WittVector p R} {n : ℕ}
    (hx : ∀ i < n, x₁.coeff i = x₂.coeff i) (hy : ∀ i < n, y₁.coeff i = y₂.coeff i) :
    ∀ i < n, (x₁ - y₁).coeff i = (x₂ - y₂).coeff i := by
  rw [← init_eq_iff_coeff_lt] at hx hy ⊢; rw [init_sub, init_sub x₂, hx, hy]

private theorem coeff_lt_mul {x₁ x₂ y₁ y₂ : WittVector p R} {n : ℕ}
    (hx : ∀ i < n, x₁.coeff i = x₂.coeff i) (hy : ∀ i < n, y₁.coeff i = y₂.coeff i) :
    ∀ i < n, (x₁ * y₁).coeff i = (x₂ * y₂).coeff i := by
  rw [← init_eq_iff_coeff_lt] at hx hy ⊢; rw [init_mul, init_mul x₂, hx, hy]

private theorem coeff_lt_pow {x₁ x₂ : WittVector p R} (m : ℕ) {n : ℕ}
    (hx : ∀ i < n, x₁.coeff i = x₂.coeff i) :
    ∀ i < n, (x₁ ^ m).coeff i = (x₂ ^ m).coeff i := by
  rw [← init_eq_iff_coeff_lt] at hx ⊢; rw [init_pow, init_pow m x₂, hx]

private theorem coeff_lt_carry {x₁ x₂ y₁ y₂ : WittVector p R} {n : ℕ}
    (hx : ∀ i < n, x₁.coeff i = x₂.coeff i) (hy : ∀ i < n, y₁.coeff i = y₂.coeff i) :
    ∀ i < n, (DeltaRing.carry p x₁ y₁).coeff i = (DeltaRing.carry p x₂ y₂).coeff i := by
  rw [DeltaRing.carry_def, DeltaRing.carry_def]
  have hsum : ∀ s : Finset ℕ, ∀ i < n,
      (∑ j ∈ s, ((p.choose j / p : ℕ) : WittVector p R) * x₁ ^ j * y₁ ^ (p - j)).coeff i =
        (∑ j ∈ s, ((p.choose j / p : ℕ) : WittVector p R) * x₂ ^ j * y₂ ^ (p - j)).coeff i := fun s ↦
    Finset.induction_on s (fun _ _ ↦ rfl) fun j t hjt ih ↦ by
      let c : WittVector p R := ((p.choose j / p : ℕ) : WittVector p R)
      have hc : ∀ i < n, c.coeff i = c.coeff i := fun _ _ ↦ rfl
      have hterm := coeff_lt_mul (coeff_lt_mul hc (coeff_lt_pow j hx)) (coeff_lt_pow (p - j) hy)
      intro i hi
      rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
      exact coeff_lt_add hterm ih i hi
  exact hsum _

private theorem wittDelta_sub_coeff {z₁ z₂ : WittVector p R} {n : ℕ}
    (hz_lt : ∀ i < n + 1, z₁.coeff i = z₂.coeff i) :
    (DeltaRing.delta p z₁).coeff n - (DeltaRing.delta p z₂).coeff n =
      z₁.coeff (n + 1) - z₂.coeff (n + 1) ∧
      ∀ i < n, (DeltaRing.delta p z₁).coeff i = (DeltaRing.delta p z₂).coeff i := by
  let u₁ : WittVector p R := mk p fun i ↦ z₁.coeff (i + 1)
  let u₂ : WittVector p R := mk p fun i ↦ z₂.coeff (i + 1)
  have hu : ∀ i < n, u₁.coeff i = u₂.coeff i := fun i hi ↦ hz_lt (i + 1) (Nat.succ_lt_succ hi)
  let b₁ : WittVector p R := (p : WittVector p R) ^ (p - 2) * verschiebung (u₁ ^ p) +
    DeltaRing.carry p (teichmuller p (z₁.coeff 0)) (verschiebung u₁)
  let b₂ : WittVector p R := (p : WittVector p R) ^ (p - 2) * verschiebung (u₂ ^ p) +
    DeltaRing.carry p (teichmuller p (z₂.coeff 0)) (verschiebung u₂)
  have hb : ∀ i < n + 1, b₁.coeff i = b₂.coeff i := by
    have ht0 : z₁.coeff 0 = z₂.coeff 0 := hz_lt 0 (Nat.succ_pos n)
    have hp2 : ∀ i < n + 1, ((p : WittVector p R) ^ (p - 2)).coeff i = ((p : WittVector p R) ^ (p - 2)).coeff i :=
      fun _ _ ↦ rfl
    have ht : ∀ i < n + 1,
        (teichmuller p (z₁.coeff 0)).coeff i = (teichmuller p (z₂.coeff 0)).coeff i :=
      fun _ _ ↦ by rw [ht0]
    exact coeff_lt_add
      (coeff_lt_mul hp2 (coeff_lt_verschiebung (coeff_lt_pow p hu)))
      (coeff_lt_carry ht (coeff_lt_verschiebung hu))
  have hd₁ : DeltaRing.delta p z₁ = u₁ - b₁ := by
    rw [delta_eq_wittDelta, wittDelta_def]; dsimp only [u₁, b₁]; abel
  have hd₂ : DeltaRing.delta p z₂ = u₂ - b₂ := by
    rw [delta_eq_wittDelta, wittDelta_def]; dsimp only [u₂, b₂]; abel
  have hlt_d : ∀ i < n, (DeltaRing.delta p z₁).coeff i = (DeltaRing.delta p z₂).coeff i := by
    rw [hd₁, hd₂]; exact coeff_lt_sub hu fun i hi ↦ hb i (Nat.lt_succ_of_lt hi)
  refine ⟨?_, hlt_d⟩
  have hdiff_eq : DeltaRing.delta p z₁ - DeltaRing.delta p z₂ = (u₁ - u₂) - (b₁ - b₂) := by
    rw [hd₁, hd₂]; abel
  have hu_lt := le_coeff_eq_iff_le_sub_coeff_eq_zero.mp hu
  have hb_le := le_coeff_eq_iff_le_sub_coeff_eq_zero.mp hb
  have hub_lt : ∀ i < n, (u₁ - u₂).coeff i = (b₁ - b₂).coeff i := fun i hi ↦
    (hu_lt i hi).trans (hb_le i (Nat.lt_succ_of_lt hi)).symm
  rw [← sub_coeff_eq_of_lt_eq hlt_d, hdiff_eq, sub_coeff_eq_of_lt_eq hub_lt,
    sub_coeff_eq_of_lt_eq hu, hb_le n (Nat.lt_succ_self n), sub_zero]
  rfl

private theorem iterate_delta_sub_coeff :
    ∀ (k n : ℕ) {z₁ z₂ : WittVector p R}, (∀ i < n + k, z₁.coeff i = z₂.coeff i) →
      (∀ i < n, ((DeltaRing.delta p)^[k] z₁).coeff i = ((DeltaRing.delta p)^[k] z₂).coeff i) ∧
        ((DeltaRing.delta p)^[k] z₁).coeff n - ((DeltaRing.delta p)^[k] z₂).coeff n =
          z₁.coeff (n + k) - z₂.coeff (n + k)
  | 0, n, z₁, z₂, h => ⟨by simpa using h, by simp⟩
  | k + 1, n, z₁, z₂, h => by
    have h' : ∀ i < (n + 1) + k, z₁.coeff i = z₂.coeff i := fun i hi ↦ h i (by omega)
    obtain ⟨hlt_k, hcoeff_k⟩ := iterate_delta_sub_coeff k (n + 1) h'
    obtain ⟨hdiff_step, hlt_step⟩ := wittDelta_sub_coeff hlt_k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hidx : (n + 1) + k = n + (k + 1) := by omega
    exact ⟨hlt_step, by rw [hdiff_step, hcoeff_k, hidx]⟩

private theorem iterate_delta_coeff_zero_decomp (z : WittVector p R) (k : ℕ) :
    ((DeltaRing.delta p)^[k] z).coeff 0 =
      z.coeff k + ((DeltaRing.delta p)^[k] (init k z)).coeff 0 := by
  have hlt : ∀ i < 0 + k, z.coeff i = (init k z).coeff i := fun i hi ↦ by
    rw [zero_add] at hi; simp [init, select, hi]
  have h := (iterate_delta_sub_coeff k 0 hlt).2
  have hcoeff_init : (init k z).coeff (0 + k) = 0 := by simp [init, select]
  rw [zero_add] at h hcoeff_init
  rw [hcoeff_init, sub_zero] at h
  linear_combination h

variable (p) in
private noncomputable def deltaLiftApprox (f : A →+* R) (a : A) : ℕ → WittVector p R
  | 0 => 0
  | k + 1 =>
    let z := deltaLiftApprox f a k
    mk p fun i ↦
      if i < k then z.coeff i
      else if i = k then f ((DeltaRing.delta p)^[k] a) - ((DeltaRing.delta p)^[k] z).coeff 0
      else 0

private theorem deltaLiftApprox_coeff_lt (f : A →+* R) (a : A) {i m k : ℕ}
    (him : i < m) (hmk : m ≤ k) :
    (deltaLiftApprox p f a k).coeff i = (deltaLiftApprox p f a m).coeff i := by
  induction k, hmk using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have hin : i < n := lt_of_lt_of_le him hmn
    simpa only [deltaLiftApprox, coeff_mk, hin, ↓reduceIte] using ih

private theorem init_deltaLiftApprox_self (f : A →+* R) (a : A) (k : ℕ) :
    init k (deltaLiftApprox p f a k) = deltaLiftApprox p f a k := by
  induction k with
  | zero => ext i; simp [deltaLiftApprox, init, select]
  | succ k _ =>
    ext i; simp only [init, select, deltaLiftApprox, coeff_mk]
    by_cases hi : i < k + 1
    · rw [if_pos hi]
    · have hik : ¬ i < k := by omega
      have hne : i ≠ k := by omega
      rw [if_neg hi, if_neg hik, if_neg hne]

variable (p) in
private noncomputable def deltaLiftVec (f : A →+* R) (a : A) : WittVector p R :=
  mk p fun k ↦ (deltaLiftApprox p f a (k + 1)).coeff k

private theorem init_deltaLiftVec (f : A →+* R) (a : A) (k : ℕ) :
    init k (deltaLiftVec p f a) = deltaLiftApprox p f a k := by
  rw [← init_deltaLiftApprox_self f a k, init_eq_iff_coeff_lt]
  intro i hi
  exact (deltaLiftApprox_coeff_lt f a (Nat.lt_succ_self i) hi).symm

private theorem iterate_delta_deltaLiftVec_coeff_zero (f : A →+* R) (a : A) (k : ℕ) :
    ((DeltaRing.delta p)^[k] (deltaLiftVec p f a)).coeff 0 = f ((DeltaRing.delta p)^[k] a) := by
  rw [iterate_delta_coeff_zero_decomp, init_deltaLiftVec]
  have hmk : (deltaLiftVec p f a).coeff k =
      f ((DeltaRing.delta p)^[k] a) - ((DeltaRing.delta p)^[k] (deltaLiftApprox p f a k)).coeff 0 :=
    by simp [deltaLiftVec, deltaLiftApprox]
  rw [hmk]; abel

private theorem eq_of_iterate_delta_coeff_zero_eq {z₁ z₂ : WittVector p R}
    (h : ∀ k : ℕ, ((DeltaRing.delta p)^[k] z₁).coeff 0 = ((DeltaRing.delta p)^[k] z₂).coeff 0) :
    z₁ = z₂ := by
  suffices ∀ k : ℕ, ∀ i < k, z₁.coeff i = z₂.coeff i from
    ext fun i ↦ this (i + 1) i (Nat.lt_succ_self i)
  intro k; induction k with
  | zero => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | rfl
    · exact ih i him
    · have h1 := iterate_delta_coeff_zero_decomp z₁ i
      have h2 := iterate_delta_coeff_zero_decomp z₂ i
      have hinit : init i z₁ = init i z₂ := init_eq_iff_coeff_lt.mpr ih
      rw [h i, hinit] at h1; linear_combination -h1 + h2

private theorem deltaLiftVec_laws (f : A →+* R) :
    deltaLiftVec p f 0 = 0 ∧ deltaLiftVec p f 1 = 1 ∧
    (∀ a b : A, deltaLiftVec p f (a + b) = deltaLiftVec p f a + deltaLiftVec p f b) ∧
    (∀ a b : A, deltaLiftVec p f (a * b) = deltaLiftVec p f a * deltaLiftVec p f b) ∧
    (∀ a : A, deltaLiftVec p f (DeltaRing.delta p a) = DeltaRing.delta p (deltaLiftVec p f a)) := by
  let ε : DeltaRingHom p (FreeDeltaRing p A) (A) := FreeDeltaRing.liftEquiv.symm id
  let φhat : DeltaRingHom p (FreeDeltaRing p A) (WittVector p R) :=
    FreeDeltaRing.liftEquiv.symm (deltaLiftVec p f)
  have hcomp_eq : (constantCoeff (p := p) (R := R)).comp φhat.toRingHom = f.comp ε.toRingHom :=
    (MvPolynomial.homEquiv (σ := A × ℕ) (S := R)).injective (funext fun ⟨a, k⟩ ↦ by
      change (φhat (FreeDeltaRing.jet p a k)).coeff 0 = f (ε (FreeDeltaRing.jet p a k))
      rw [FreeDeltaRing.liftEquiv_symm_apply_jet, FreeDeltaRing.liftEquiv_symm_apply_jet]
      exact iterate_delta_deltaLiftVec_coeff_zero f a k)
  have hfactors : ∀ a : A, ∀ P : FreeDeltaRing p A, ε P = a → φhat P = deltaLiftVec p f a := by
    intro a P hPa; refine eq_of_iterate_delta_coeff_zero_eq fun m ↦ ?_
    have hm : (DeltaRing.delta p)^[m] (φhat P) = φhat ((DeltaRing.delta p)^[m] P) ∧
        ε ((DeltaRing.delta p)^[m] P) = (DeltaRing.delta p)^[m] (ε P) := by
      induction m with
      | zero => exact ⟨rfl, rfl⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih.1, φhat.map_delta, ε.map_delta, ih.2]
        exact ⟨rfl, rfl⟩
    rw [hm.1, iterate_delta_deltaLiftVec_coeff_zero, ← hPa, ← hm.2]
    exact RingHom.congr_fun hcomp_eq ((DeltaRing.delta p)^[m] P)
  have hε_of (a : A) : ε (FreeDeltaRing.of p a) = a := FreeDeltaRing.liftEquiv_symm_apply_of id a
  refine ⟨by rw [← hfactors 0 0 (map_zero ε), map_zero],
    by rw [← hfactors 1 1 (map_one ε), map_one], fun a b ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_⟩
  · rw [← hfactors (a + b) (FreeDeltaRing.of p a + FreeDeltaRing.of p b)
      (by rw [map_add, hε_of, hε_of]), map_add, hfactors a _ (hε_of a), hfactors b _ (hε_of b)]
  · rw [← hfactors (a * b) (FreeDeltaRing.of p a * FreeDeltaRing.of p b)
      (by rw [map_mul, hε_of, hε_of]), map_mul, hfactors a _ (hε_of a), hfactors b _ (hε_of b)]
  · rw [← hfactors (DeltaRing.delta p a) (DeltaRing.delta p (FreeDeltaRing.of p a))
      (by rw [ε.map_delta, hε_of]), φhat.map_delta, hfactors a _ (hε_of a)]

private noncomputable def deltaLiftRingHom (f : A →+* R) : A →+* WittVector p R :=
  RingHom.mk' ⟨⟨deltaLiftVec p f, (deltaLiftVec_laws f).2.1⟩, (deltaLiftVec_laws f).2.2.2.1⟩
    (deltaLiftVec_laws f).2.2.1

variable (p) in

noncomputable def deltaLift (f : A →+* R) : DeltaRingHom p (A) (WittVector p R) :=
  ⟨deltaLiftRingHom f, (deltaLiftVec_laws f).2.2.2.2⟩

@[simp] theorem coeff_zero_deltaLift (f : A →+* R) (a : A) :
    (deltaLift p f a).coeff 0 = f a :=
  iterate_delta_deltaLiftVec_coeff_zero (p := p) f a 0

@[simp] theorem constantCoeff_comp_deltaLift (f : A →+* R) :
    (constantCoeff (p := p) (R := R)).comp (deltaLift p f).toRingHom = f := by
  ext a; exact coeff_zero_deltaLift f a

theorem eq_deltaLift {g : DeltaRingHom p (A) (WittVector p R)} {f : A →+* R} (hg : ∀ a : A, (g a).coeff 0 = f a) :
    g = deltaLift p f := by
  apply DeltaRingHom.ext; intro a; refine eq_of_iterate_delta_coeff_zero_eq fun k ↦ ?_
  have hgk : (DeltaRing.delta p)^[k] (g a) = g ((DeltaRing.delta p)^[k] a) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, g.map_delta]
  rw [hgk, hg]; exact (iterate_delta_deltaLiftVec_coeff_zero f a k).symm
@[simp] theorem deltaLift_constantCoeff_comp (g : DeltaRingHom p (A) (WittVector p R)) :
    deltaLift p ((constantCoeff (p := p) (R := R)).comp g.toRingHom) = g :=
  (eq_deltaLift (p := p) (g := g) fun _ ↦ rfl).symm

end CofreeAdjunction
end WittVector
end

noncomputable section
namespace TruncatedWittVector

def constantCoeff (p n : ℕ) [Fact p.Prime] [NeZero n] (R : Type*) [CommRing R] :
    TruncatedWittVector p n R →+* R where
  toFun x := x.coeff 0
  map_zero' := coeff_zero p n R 0
  map_one' := by
    change (WittVector.truncateFun n (1 : WittVector p R)).coeff 0 = 1
    rw [WittVector.coeff_truncateFun, Fin.val_zero, WittVector.one_coeff_zero]
  map_add' x y := by
    change (WittVector.truncateFun n (x.out + y.out)).coeff 0 = x.coeff 0 + y.coeff 0
    rw [WittVector.coeff_truncateFun, Fin.val_zero, WittVector.add_coeff_zero,
      ← Fin.val_zero (n := n), coeff_out, coeff_out]
  map_mul' x y := by
    change (WittVector.truncateFun n (x.out * y.out)).coeff 0 = x.coeff 0 * y.coeff 0
    rw [WittVector.coeff_truncateFun, Fin.val_zero, WittVector.mul_coeff_zero,
      ← Fin.val_zero (n := n), coeff_out, coeff_out]

@[simp]
theorem constantCoeff_apply {p n : ℕ} [Fact p.Prime] [NeZero n] {R : Type*} [CommRing R]
    (x : TruncatedWittVector p n R) : constantCoeff p n R x = x.coeff 0 := rfl

private theorem mk_map_coeff_truncate {p n : ℕ} [Fact p.Prime] {A B : Type*}
    [CommRing A] [CommRing B] (f : A →+* B) (z : WittVector p A) :
    (mk p fun i : Fin n ↦ f ((WittVector.truncateFun n z).coeff i)) =
      WittVector.truncate n (WittVector.map f z) := by
  ext i
  rw [coeff_mk, WittVector.coeff_truncateFun, WittVector.coeff_truncate, WittVector.map_coeff]

def map {p n : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    TruncatedWittVector p n A →+* TruncatedWittVector p n B where
  toFun x := mk p fun i ↦ f (x.coeff i)
  map_zero' := by
    change (mk p fun i : Fin n ↦ f ((WittVector.truncateFun n 0).coeff i)) = 0
    rw [mk_map_coeff_truncate, map_zero, map_zero]
  map_one' := by
    change (mk p fun i : Fin n ↦ f ((WittVector.truncateFun n 1).coeff i)) = 1
    rw [mk_map_coeff_truncate, map_one, map_one]
  map_add' x y := by
    have hx : (mk p fun i : Fin n ↦ f (x.coeff i)) =
        WittVector.truncate n (WittVector.map f x.out) := by
      simpa only [truncateFun_out] using mk_map_coeff_truncate (n := n) f x.out
    have hy : (mk p fun i : Fin n ↦ f (y.coeff i)) =
        WittVector.truncate n (WittVector.map f y.out) := by
      simpa only [truncateFun_out] using mk_map_coeff_truncate (n := n) f y.out
    change (mk p fun i : Fin n ↦ f ((WittVector.truncateFun n (x.out + y.out)).coeff i)) = _
    rw [mk_map_coeff_truncate, map_add, map_add, hx, hy]
  map_mul' x y := by
    have hx : (mk p fun i : Fin n ↦ f (x.coeff i)) =
        WittVector.truncate n (WittVector.map f x.out) := by
      simpa only [truncateFun_out] using mk_map_coeff_truncate (n := n) f x.out
    have hy : (mk p fun i : Fin n ↦ f (y.coeff i)) =
        WittVector.truncate n (WittVector.map f y.out) := by
      simpa only [truncateFun_out] using mk_map_coeff_truncate (n := n) f y.out
    change (mk p fun i : Fin n ↦ f ((WittVector.truncateFun n (x.out * y.out)).coeff i)) = _
    rw [mk_map_coeff_truncate, map_mul, map_mul, hx, hy]

section MapAPI
variable {p n : ℕ} [Fact p.Prime] {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

@[simp]
theorem coeff_map (f : A →+* B) (x : TruncatedWittVector p n A) (i : Fin n) :
    (map f x).coeff i = f (x.coeff i) := rfl

end MapAPI
end TruncatedWittVector
end

section
-- DeltaPrism
open Ideal MvPolynomial

universe u


namespace DirectSummand

section DeltaMvPoly

variable {p : ℕ} [Fact p.Prime] {W : Type u} [CommRing W] [DeltaRing p W]

noncomputable def mvPolyDeltaSection :
    MvPolynomial ℕ W →+* TruncatedWittVector p 2 (MvPolynomial ℕ W) :=
  MvPolynomial.eval₂Hom
    ((TruncatedWittVector.map (p := p) (n := 2) (MvPolynomial.C : W →+* MvPolynomial ℕ W)).comp
      (DeltaRing.wittTwoSection p W))
    fun n ↦ TruncatedWittVector.mk p fun i ↦
      if i = 0 then MvPolynomial.X n else MvPolynomial.X (n + 1)

@[simp]
lemma mvPolyDeltaSection_coeff_zero (f : MvPolynomial ℕ W) :
    (mvPolyDeltaSection (p := p) f).coeff 0 = f := by
  let ψ : MvPolynomial ℕ W →+* MvPolynomial ℕ W :=
    (TruncatedWittVector.constantCoeff p 2 (MvPolynomial ℕ W)).comp (mvPolyDeltaSection (p := p))
  have hψ : ψ = RingHom.id (MvPolynomial ℕ W) := by
    apply MvPolynomial.ringHom_ext
    · intro w
      simp only [ψ, RingHom.comp_apply, RingHom.id_apply, TruncatedWittVector.constantCoeff_apply,
        mvPolyDeltaSection, MvPolynomial.eval₂Hom_C, TruncatedWittVector.coeff_map,
        DeltaRing.wittTwoSection_coeff_zero]
    · intro n
      simp only [ψ, RingHom.comp_apply, RingHom.id_apply, TruncatedWittVector.constantCoeff_apply,
        mvPolyDeltaSection, MvPolynomial.eval₂Hom_X', TruncatedWittVector.coeff_mk]
      simp
  simpa only [ψ, RingHom.comp_apply, RingHom.id_apply,
    TruncatedWittVector.constantCoeff_apply] using RingHom.congr_fun hψ f

noncomputable abbrev mvPolyDeltaRing : DeltaRing p (MvPolynomial ℕ W) :=
  DeltaRing.ofWittTwoSection p (mvPolyDeltaSection (p := p))
    (mvPolyDeltaSection_coeff_zero (p := p))

lemma mvPolyDelta_C (w : W) :
    let _ := mvPolyDeltaRing (p := p) (W := W)
    DeltaRing.delta p (MvPolynomial.C w : MvPolynomial ℕ W) =
      MvPolynomial.C (DeltaRing.delta p w) := by
  let _ := mvPolyDeltaRing (p := p) (W := W)
  change (mvPolyDeltaSection (p := p) (MvPolynomial.C w)).coeff 1 =
    MvPolynomial.C (DeltaRing.delta p w)
  simp only [mvPolyDeltaSection, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
    TruncatedWittVector.coeff_map, DeltaRing.wittTwoSection_coeff_one]

lemma mvPolyDelta_X (n : ℕ) :
    let _ := mvPolyDeltaRing (p := p) (W := W)
    DeltaRing.delta p (MvPolynomial.X n : MvPolynomial ℕ W) = MvPolynomial.X (n + 1) := by
  let _ := mvPolyDeltaRing (p := p) (W := W)
  change (mvPolyDeltaSection (p := p) (MvPolynomial.X n)).coeff 1 = MvPolynomial.X (n + 1)
  simp [mvPolyDeltaSection]

lemma mvPoly_frobeniusLift_C (w : W) :
    let _ := mvPolyDeltaRing (p := p) (W := W)
    DeltaRing.frobeniusLift p (MvPolynomial.C w : MvPolynomial ℕ W) =
      MvPolynomial.C (DeltaRing.frobeniusLift p w) := by
  dsimp only
  let _ := mvPolyDeltaRing (p := p) (W := W)
  rw [DeltaRing.frobeniusLift_apply, mvPolyDelta_C, DeltaRing.frobeniusLift_apply,
    map_add, map_pow, map_mul, map_natCast]

private lemma vars_natCast_subset {R : Type*} [CommRing R] (k : ℕ) (s : Finset ℕ) :
    ((k : MvPolynomial ℕ R)).vars ⊆ s := by
  rw [← map_natCast MvPolynomial.C, MvPolynomial.vars_C]
  exact Finset.empty_subset _

private lemma vars_sub_subset_finset {R : Type*} [CommRing R] {s : Finset ℕ}
    {a b : MvPolynomial ℕ R} (ha : a.vars ⊆ s) (hb : b.vars ⊆ s) : (a - b).vars ⊆ s := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.vars_add_subset a (-b)).trans
    (Finset.union_subset ha (by simpa only [MvPolynomial.vars_neg] using hb))

private lemma vars_X_subset_finset {R : Type*} [CommRing R] {i : ℕ} {s : Finset ℕ} (hi : i ∈ s) :
    (MvPolynomial.X i : MvPolynomial ℕ R).vars ⊆ s := by
  intro j hj
  obtain ⟨d, hd, hjd⟩ := (MvPolynomial.mem_vars_iff_mem_support j).mp hj
  rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hd
  split_ifs at hd with h
  · subst h
    rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hjd
    split_ifs at hjd with hji
    · exact hji ▸ hi
    · exact (hjd rfl).elim
  · exact (hd rfl).elim

omit [Fact p.Prime] in
lemma vars_carry_subset {R : Type*} [CommRing R] {s : Finset ℕ} {f g : MvPolynomial ℕ R}
    (hf : f.vars ⊆ s) (hg : g.vars ⊆ s) : (DeltaRing.carry p f g).vars ⊆ s := by
  rw [DeltaRing.carry_def]
  refine (MvPolynomial.vars_sum_subset _ _).trans ?_
  rw [Finset.biUnion_subset]
  intro i _
  refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
  · refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
    · exact vars_natCast_subset _ _
    · exact (MvPolynomial.vars_pow f i).trans hf
  · exact (MvPolynomial.vars_pow g (p - i)).trans hg

lemma vars_delta_subset :
    ∀ {n : ℕ} {f : MvPolynomial ℕ W}, f.vars ⊆ Finset.range n →
      let _ := mvPolyDeltaRing (p := p) (W := W)
      (DeltaRing.delta p f).vars ⊆ Finset.range (n + 1) := by
  dsimp only
  let _ := mvPolyDeltaRing (p := p) (W := W)
  intro n f hf
  classical
  let Rsub : Subring (MvPolynomial ℕ W) :=
    { carrier := {g | g.vars ⊆ Finset.range n ∧ (DeltaRing.delta p g).vars ⊆ Finset.range (n + 1)}
      zero_mem' := by
        refine ⟨by simp, ?_⟩
        rw [DeltaRing.delta_zero]
        simp
      one_mem' := by
        refine ⟨by simp, ?_⟩
        rw [DeltaRing.delta_one]
        simp
      add_mem' := fun {a b} ha hb ↦ by
        refine ⟨(MvPolynomial.vars_add_subset a b).trans (Finset.union_subset ha.1 hb.1), ?_⟩
        rw [DeltaRing.delta_add]
        have hsub1 : (DeltaRing.delta p a + DeltaRing.delta p b).vars ⊆ Finset.range (n + 1) :=
          (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ha.2 hb.2)
        have hcarry : (DeltaRing.carry p a b).vars ⊆ Finset.range (n + 1) :=
          (vars_carry_subset ha.1 hb.1).trans (Finset.range_mono (Nat.le_succ n))
        exact vars_sub_subset_finset hsub1 hcarry
      neg_mem' := fun {a} ha ↦ by
        refine ⟨by simpa only [MvPolynomial.vars_neg] using ha.1, ?_⟩
        rw [DeltaRing.delta_neg]
        have hneg : (-a).vars ⊆ Finset.range n := by simpa only [MvPolynomial.vars_neg] using ha.1
        have hcarry : (DeltaRing.carry p a (-a)).vars ⊆ Finset.range (n + 1) :=
          (vars_carry_subset ha.1 hneg).trans (Finset.range_mono (Nat.le_succ n))
        exact vars_sub_subset_finset hcarry ha.2
      mul_mem' := fun {a b} ha hb ↦ by
        refine ⟨(MvPolynomial.vars_mul a b).trans (Finset.union_subset ha.1 hb.1), ?_⟩
        rw [DeltaRing.delta_mul]
        have h1 : (a ^ p * DeltaRing.delta p b).vars ⊆ Finset.range (n + 1) :=
          (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
            ((MvPolynomial.vars_pow a p).trans (ha.1.trans (Finset.range_mono (Nat.le_succ n))))
            hb.2)
        have h2 : (b ^ p * DeltaRing.delta p a).vars ⊆ Finset.range (n + 1) :=
          (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
            ((MvPolynomial.vars_pow b p).trans (hb.1.trans (Finset.range_mono (Nat.le_succ n))))
            ha.2)
        have h3 : ((p : MvPolynomial ℕ W) * DeltaRing.delta p a *
            DeltaRing.delta p b).vars ⊆ Finset.range (n + 1) :=
          (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
            ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset
              (vars_natCast_subset _ _) ha.2))
            hb.2)
        exact (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset
          ((MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset h1 h2)) h3) }
  have hf_mem : f ∈ Rsub := by
    rw [f.as_sum]
    refine sum_mem fun m hm ↦ ?_
    rw [MvPolynomial.monomial_eq]
    refine Rsub.mul_mem ?_ ?_
    · refine ⟨by simp, ?_⟩
      rw [mvPolyDelta_C]
      simp
    · rw [Finsupp.prod]
      refine prod_mem fun i hi ↦ ?_
      refine Rsub.pow_mem ?_ (m i)
      have hin : i < n :=
        Finset.mem_range.mp (hf ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩))
      refine ⟨vars_X_subset_finset (Finset.mem_range.mpr hin), ?_⟩
      rw [mvPolyDelta_X]
      exact vars_X_subset_finset (Finset.mem_range.mpr (Nat.succ_lt_succ hin))
  exact hf_mem.2

lemma delta_pow_p_eq_p_mul {A : Type*} [CommRing A] [DeltaRing p A] (x : A) :
    DeltaRing.delta p (x ^ p) =
      (p : A) * ((∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : A) * (x ^ p) ^ i *
        (p : A) ^ (p - i - 1) * DeltaRing.delta p x ^ (p - i)) +
        (p : A) ^ (p - 2) * DeltaRing.delta p x ^ p) := by
  have hp : p.Prime := Fact.out
  let ev : DeltaRingHom p (FreeDeltaRing p Unit) (A) := FreeDeltaRing.liftEquiv.symm fun _ ↦ x
  let X0 : FreeDeltaRing p Unit := FreeDeltaRing.of p ()
  have hreg : IsSMulRegular (FreeDeltaRing p Unit) (p : FreeDeltaRing p Unit) := fun _ _ h ↦
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (by simpa only [smul_eq_mul] using h)
  have hfree : DeltaRing.delta p (X0 ^ p) =
      (p : FreeDeltaRing p Unit) *
        ((∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : FreeDeltaRing p Unit) * (X0 ^ p) ^ i *
          (p : FreeDeltaRing p Unit) ^ (p - i - 1) * DeltaRing.delta p X0 ^ (p - i)) +
          (p : FreeDeltaRing p Unit) ^ (p - 2) * DeltaRing.delta p X0 ^ p) := by
    refine hreg ?_
    simp only [smul_eq_mul]
    have h1 : DeltaRing.frobeniusLift p (X0 ^ p) = (X0 ^ p) ^ p +
        (p : FreeDeltaRing p Unit) * DeltaRing.delta p (X0 ^ p) :=
      DeltaRing.frobeniusLift_apply (p := p) (X0 ^ p)
    have h2 : DeltaRing.frobeniusLift p (X0 ^ p) =
        (X0 ^ p + (p : FreeDeltaRing p Unit) * DeltaRing.delta p X0) ^ p := by
      rw [map_pow, DeltaRing.frobeniusLift_apply]
    rw [DeltaRing.add_pow_eq_add_pow_add_p_mul_carry] at h2
    have hcarry : DeltaRing.carry p (X0 ^ p) ((p : FreeDeltaRing p Unit) * DeltaRing.delta p X0) =
        (p : FreeDeltaRing p Unit) * ∑ i ∈ Finset.Ioo 0 p,
          ((p.choose i / p : ℕ) : FreeDeltaRing p Unit) * (X0 ^ p) ^ i *
          (p : FreeDeltaRing p Unit) ^ (p - i - 1) * DeltaRing.delta p X0 ^ (p - i) := by
      rw [DeltaRing.carry_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hip : 1 ≤ p - i := Nat.sub_pos_of_lt (Finset.mem_Ioo.mp hi).2
      have hpow : (p : FreeDeltaRing p Unit) ^ (p - i) =
          (p : FreeDeltaRing p Unit) * (p : FreeDeltaRing p Unit) ^ (p - i - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hip]
      rw [mul_pow, hpow]
      ring
    have hpow2 : (p : FreeDeltaRing p Unit) ^ p =
        (p : FreeDeltaRing p Unit) * ((p : FreeDeltaRing p Unit) *
          (p : FreeDeltaRing p Unit) ^ (p - 2)) := by
      have h2le := hp.two_le
      calc (p : FreeDeltaRing p Unit) ^ p
          = (p : FreeDeltaRing p Unit) ^ ((p - 2) + 2) := by congr 1; omega
        _ = (p : FreeDeltaRing p Unit) ^ (p - 2) * (p : FreeDeltaRing p Unit) ^ 2 := pow_add _ _ _
        _ = _ := by ring
    have h3 : ((p : FreeDeltaRing p Unit) * DeltaRing.delta p X0) ^ p =
        (p : FreeDeltaRing p Unit) * ((p : FreeDeltaRing p Unit) *
          ((p : FreeDeltaRing p Unit) ^ (p - 2) * DeltaRing.delta p X0 ^ p)) := by
      rw [mul_pow, hpow2]; ring
    linear_combination h1.symm.trans h2 + h3 + (p : FreeDeltaRing p Unit) * hcarry
  have hev := congrArg ev hfree
  simpa only [ev, X0, ev.map_delta, map_pow, map_mul, map_natCast, map_add, map_sum,
    FreeDeltaRing.liftEquiv_symm_apply_of] using hev

lemma wittVector_eq_zero_of_iterate_delta_coeff_zero {S : Type*} [CommRing S]
    {y : WittVector p S} (hy : ∀ k : ℕ, ((DeltaRing.delta p)^[k] y).coeff 0 = 0) : y = 0 := by
  let f₁ : DeltaRingHom p (FreeDeltaRing p Unit) (WittVector p S) := FreeDeltaRing.liftEquiv.symm fun _ ↦ y
  let f₂ : DeltaRingHom p (FreeDeltaRing p Unit) (WittVector p S) := FreeDeltaRing.liftEquiv.symm fun _ ↦ 0
  have hzero : ∀ k : ℕ, (DeltaRing.delta p)^[k] (0 : WittVector p S) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, DeltaRing.delta_zero]
  have hcomp : (WittVector.constantCoeff (p := p) (R := S)).comp f₁.toRingHom =
      (WittVector.constantCoeff (p := p) (R := S)).comp f₂.toRingHom := by
    apply (MvPolynomial.homEquiv (σ := Unit × ℕ) (S := S)).injective
    funext ⟨u, k⟩
    change (f₁ (FreeDeltaRing.jet p u k)).coeff 0 = (f₂ (FreeDeltaRing.jet p u k)).coeff 0
    rw [FreeDeltaRing.liftEquiv_symm_apply_jet, FreeDeltaRing.liftEquiv_symm_apply_jet, hy k,
      hzero k]
    simp
  have heq : f₁ = f₂ := by
    rw [← WittVector.deltaLift_constantCoeff_comp f₁, hcomp,
      WittVector.deltaLift_constantCoeff_comp f₂]
  have h0 := congrArg (fun φ : DeltaRingHom p (FreeDeltaRing p Unit) (WittVector p S) ↦
    φ (FreeDeltaRing.of p ())) heq
  simpa only [f₁, f₂, FreeDeltaRing.liftEquiv_symm_apply_of] using h0

lemma wittDelta_teichmuller {S : Type*} [CommRing S] (s : S) :
    DeltaRing.delta p (WittVector.teichmuller p s) = 0 := by
  rw [WittVector.delta_eq_wittDelta, WittVector.wittDelta_def]
  have hu : (WittVector.mk p fun n ↦ (WittVector.teichmuller p s).coeff (n + 1)) = 0 := by
    ext n
    simp [WittVector.teichmuller_coeff_pos p s (n + 1) (Nat.succ_pos n)]
  dsimp only
  rw [hu, zero_pow (Fact.out : p.Prime).ne_zero, map_zero, mul_zero, sub_zero,
    DeltaRing.carry_zero_right, sub_zero]

theorem wittVector_eq_teichmuller_of_delta_eq_zero {S : Type*} [CommRing S]
    {y : WittVector p S} (hy : DeltaRing.delta p y = 0) :
    y = WittVector.teichmuller p (y.coeff 0) := by
  let f₁ : DeltaRingHom p (FreeDeltaRing p Unit) (WittVector p S) := FreeDeltaRing.liftEquiv.symm fun _ ↦ y
  let f₂ : DeltaRingHom p (FreeDeltaRing p Unit) (WittVector p S) :=
    FreeDeltaRing.liftEquiv.symm fun _ ↦ WittVector.teichmuller p (y.coeff 0)
  have hcomp : (WittVector.constantCoeff (p := p) (R := S)).comp f₁.toRingHom =
      (WittVector.constantCoeff (p := p) (R := S)).comp f₂.toRingHom := by
    apply (MvPolynomial.homEquiv (σ := Unit × ℕ) (S := S)).injective
    funext ⟨u, k⟩
    change (f₁ (FreeDeltaRing.jet p u k)).coeff 0 = (f₂ (FreeDeltaRing.jet p u k)).coeff 0
    rw [FreeDeltaRing.liftEquiv_symm_apply_jet, FreeDeltaRing.liftEquiv_symm_apply_jet]
    cases k with
    | zero => simp
    | succ k =>
      have hiter_zero : ∀ {z : WittVector p S}, DeltaRing.delta p z = 0 →
          (DeltaRing.delta p)^[k + 1] z = 0 := by
        intro z hz
        rw [Function.iterate_succ_apply, hz]
        clear hz z
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, DeltaRing.delta_zero]
      rw [hiter_zero hy, hiter_zero (wittDelta_teichmuller (p := p) (y.coeff 0))]
  have heq : f₁ = f₂ := by
    rw [← WittVector.deltaLift_constantCoeff_comp f₁, hcomp,
      WittVector.deltaLift_constantCoeff_comp f₂]
  have h0 := congrArg (fun φ : DeltaRingHom p (FreeDeltaRing p Unit) (WittVector p S) ↦
    φ (FreeDeltaRing.of p ())) heq
  simpa only [f₁, f₂, FreeDeltaRing.liftEquiv_symm_apply_of] using h0

end DeltaMvPoly

section PrismEquations

variable {p : ℕ} [Fact p.Prime] {W : Type u} [CommRing W] [DeltaRing p W]

noncomputable def prismEq (ξ gLift : W) : ℕ → MvPolynomial ℕ W
  | 0 => let _ := mvPolyDeltaRing (p := p) (W := W)
    DeltaRing.delta p (MvPolynomial.C gLift + MvPolynomial.C ξ * MvPolynomial.X 0)
  | n + 1 => let _ := mvPolyDeltaRing (p := p) (W := W)
    DeltaRing.delta p (prismEq ξ gLift n)

lemma prismEq_succ (ξ gLift : W) (n : ℕ) :
    let _ := mvPolyDeltaRing (p := p) (W := W)
    prismEq (p := p) ξ gLift (n + 1) = DeltaRing.delta p (prismEq (p := p) ξ gLift n) := rfl

lemma prismEq_eq_iterate_delta (ξ gLift : W) (n : ℕ) :
    let _ := mvPolyDeltaRing (p := p) (W := W)
    prismEq (p := p) ξ gLift n =
      (DeltaRing.delta p)^[n] (prismEq (p := p) ξ gLift 0) := by
  dsimp only
  let _ := mvPolyDeltaRing (p := p) (W := W)
  induction n with
  | zero => rfl
  | succ n ih => rw [prismEq_succ, ih, Function.iterate_succ_apply']

omit [Fact p.Prime] in
private lemma carry_mul_left_div {R : Type*} [CommRing R] (c a b : MvPolynomial ℕ R) :
    ∃ q : MvPolynomial ℕ R, DeltaRing.carry p (c * a) b = c * q ∧
      q.vars ⊆ c.vars ∪ a.vars ∪ b.vars := by
  classical
  refine ⟨∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : MvPolynomial ℕ R) *
      (c ^ (i - 1) * a ^ i) * b ^ (p - i), ?_, ?_⟩
  · rw [DeltaRing.carry_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ioo.mp hi).1
    have hpow : c ^ i = c * c ^ (i - 1) := by rw [← pow_succ', Nat.sub_add_cancel hi1]
    rw [mul_pow, hpow]
    ring
  · refine (MvPolynomial.vars_sum_subset _ _).trans ?_
    rw [Finset.biUnion_subset]
    intro i _
    refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
    · refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
      · exact vars_natCast_subset _ _
      · refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ ?_)
        · exact (MvPolynomial.vars_pow c _).trans (Finset.subset_union_left.trans
            Finset.subset_union_left)
        · exact (MvPolynomial.vars_pow a _).trans (Finset.subset_union_right.trans
            Finset.subset_union_left)
    · exact (MvPolynomial.vars_pow b _).trans Finset.subset_union_right

private lemma iterate_frobeniusLift_mem_span (ξ : W) :
    ∀ m : ℕ, ∃ a b : W, (DeltaRing.frobeniusLift p)^[m] ξ = ξ * a + (p : W) * b
  | 0 => ⟨1, 0, by simp⟩
  | m + 1 => by
    obtain ⟨a, b, hm⟩ := iterate_frobeniusLift_mem_span ξ m
    rw [Function.iterate_succ_apply', DeltaRing.frobeniusLift_apply]
    have hp := (Fact.out : p.Prime).pos
    have hpow : ((DeltaRing.frobeniusLift p)^[m] ξ) ^ p =
        ((DeltaRing.frobeniusLift p)^[m] ξ) * ((DeltaRing.frobeniusLift p)^[m] ξ) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp]
    refine ⟨a * ((DeltaRing.frobeniusLift p)^[m] ξ) ^ (p - 1),
      b * ((DeltaRing.frobeniusLift p)^[m] ξ) ^ (p - 1) +
        DeltaRing.delta p ((DeltaRing.frobeniusLift p)^[m] ξ), ?_⟩
    rw [hpow, hm]
    ring

private lemma iterate_frobeniusLift_delta (w : W) :
    ∀ n : ℕ, DeltaRing.delta p ((DeltaRing.frobeniusLift p)^[n] w) =
      (DeltaRing.frobeniusLift p)^[n] (DeltaRing.delta p w)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', ← DeltaRing.frobeniusLift_delta,
      iterate_frobeniusLift_delta w n, Function.iterate_succ_apply']

lemma prismEq_decomp (ξ gLift : W) :
    ∀ n : ℕ, ∃ C_n B_n A_n : MvPolynomial ℕ W,
      C_n.vars ⊆ Finset.range n ∧
      B_n.vars ⊆ Finset.range (n + 1) ∧
      A_n.vars ⊆ Finset.range (n + 1) ∧
      prismEq (p := p) ξ gLift n =
        MvPolynomial.C ((DeltaRing.frobeniusLift p)^[n + 1] ξ) * MvPolynomial.X (n + 1) +
        MvPolynomial.C ((DeltaRing.frobeniusLift p)^[n] (DeltaRing.delta p ξ)) *
          MvPolynomial.X n ^ p +
        C_n + MvPolynomial.C ξ * B_n + (p : MvPolynomial ℕ W) * A_n := by
  let _ := mvPolyDeltaRing (p := p) (W := W)
  have hp : p.Prime := Fact.out
  intro n
  induction n with
  | zero =>
    obtain ⟨q, hq_eq, hq_vars⟩ := carry_mul_left_div (p := p)
      (MvPolynomial.C ξ) (MvPolynomial.X 0) (MvPolynomial.C gLift)
    have hq_sub : q.vars ⊆ Finset.range 1 := by
      refine hq_vars.trans (Finset.union_subset (Finset.union_subset ?_ ?_) ?_)
      · simp
      · exact vars_X_subset_finset (by simp)
      · simp
    refine ⟨MvPolynomial.C (DeltaRing.delta p gLift), -q, 0, by simp, by simpa using hq_sub,
      by simp, ?_⟩
    change DeltaRing.delta p (MvPolynomial.C gLift + MvPolynomial.C ξ * MvPolynomial.X 0) = _
    rw [DeltaRing.delta_add, mvPolyDelta_C, DeltaRing.delta_mul, mvPolyDelta_C, mvPolyDelta_X,
      DeltaRing.carry_comm, hq_eq, Function.iterate_one, Function.iterate_zero_apply,
      DeltaRing.frobeniusLift_apply, map_add, map_pow, map_mul, map_natCast]
    ring
  | succ n ih =>
    obtain ⟨C_n, B_n, A_n, hC_vars, hB_vars, hA_vars, hEn⟩ := ih
    let φξ : W := (DeltaRing.frobeniusLift p)^[n + 1] ξ
    let v_n : W := (DeltaRing.frobeniusLift p)^[n] (DeltaRing.delta p ξ)
    let R_n : MvPolynomial ℕ W :=
      MvPolynomial.C v_n * MvPolynomial.X n ^ p + C_n + MvPolynomial.C ξ * B_n +
        (p : MvPolynomial ℕ W) * A_n
    have hXn_sub : (MvPolynomial.X n : MvPolynomial ℕ W).vars ⊆ Finset.range (n + 1) :=
      vars_X_subset_finset (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hR_vars : R_n.vars ⊆ Finset.range (n + 1) := by
      have h1 : (MvPolynomial.C v_n * MvPolynomial.X n ^ p).vars ⊆ Finset.range (n + 1) :=
        (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp)
          ((MvPolynomial.vars_pow _ _).trans hXn_sub))
      have h2 : C_n.vars ⊆ Finset.range (n + 1) :=
        hC_vars.trans (Finset.range_mono (Nat.le_succ n))
      have h3 : (MvPolynomial.C ξ * B_n).vars ⊆ Finset.range (n + 1) :=
        (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp) hB_vars)
      have h4 : ((p : MvPolynomial ℕ W) * A_n).vars ⊆ Finset.range (n + 1) :=
        (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          (vars_natCast_subset _ _) hA_vars)
      exact (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset
        ((MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset
          ((MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset h1 h2)) h3)) h4)

    obtain ⟨q₀, hq₀_eq, hq₀_vars⟩ := carry_mul_left_div (p := p)
      (MvPolynomial.C φξ) (MvPolynomial.X (n + 1)) R_n
    have hq₀_sub : q₀.vars ⊆ Finset.range (n + 2) := by
      refine hq₀_vars.trans (Finset.union_subset (Finset.union_subset (by simp) ?_) ?_)
      · exact vars_X_subset_finset (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1)))
      · exact hR_vars.trans (Finset.range_mono (Nat.le_succ (n + 1)))
    obtain ⟨a_ξ, b_ξ, hφξ_span⟩ := iterate_frobeniusLift_mem_span (p := p) ξ (n + 1)
    have hφξ_span' : φξ = ξ * a_ξ + (p : W) * b_ξ := hφξ_span

    let D_n : MvPolynomial ℕ W :=
      (∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : MvPolynomial ℕ W) *
        (MvPolynomial.X n ^ p) ^ i * (p : MvPolynomial ℕ W) ^ (p - i - 1) *
        (DeltaRing.delta p (MvPolynomial.X n)) ^ (p - i)) +
        (p : MvPolynomial ℕ W) ^ (p - 2) * (DeltaRing.delta p (MvPolynomial.X n)) ^ p
    have hD_eq : DeltaRing.delta p ((MvPolynomial.X n : MvPolynomial ℕ W) ^ p) =
        (p : MvPolynomial ℕ W) * D_n := delta_pow_p_eq_p_mul (p := p) (MvPolynomial.X n)
    have hD_vars : D_n.vars ⊆ Finset.range (n + 2) := by
      have hXn : (MvPolynomial.X n : MvPolynomial ℕ W).vars ⊆ Finset.range (n + 2) :=
        hXn_sub.trans (Finset.range_mono (Nat.le_succ (n + 1)))
      have hdXn : (DeltaRing.delta p (MvPolynomial.X n : MvPolynomial ℕ W)).vars ⊆
          Finset.range (n + 2) := by
        rw [mvPolyDelta_X]
        exact vars_X_subset_finset (Finset.mem_range.mpr (by omega))
      refine (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ?_ ?_)
      · refine (MvPolynomial.vars_sum_subset _ _).trans ?_
        rw [Finset.biUnion_subset]
        intro i _
        refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_
          ((MvPolynomial.vars_pow _ _).trans hdXn))
        refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_
          ((MvPolynomial.vars_pow _ _).trans (vars_natCast_subset _ _)))
        refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          (vars_natCast_subset _ _)
          ((MvPolynomial.vars_pow _ _).trans ((MvPolynomial.vars_pow _ _).trans hXn)))
      · refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          ((MvPolynomial.vars_pow _ _).trans (vars_natCast_subset _ _))
          ((MvPolynomial.vars_pow _ _).trans hdXn))

    let T₁ : MvPolynomial ℕ W := MvPolynomial.C v_n * MvPolynomial.X n ^ p
    let T₂ : MvPolynomial ℕ W := C_n
    let T₃ : MvPolynomial ℕ W := MvPolynomial.C ξ * B_n
    let T₄ : MvPolynomial ℕ W := (p : MvPolynomial ℕ W) * A_n
    have hT₁_v : T₁.vars ⊆ Finset.range (n + 1) :=
      (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp)
        ((MvPolynomial.vars_pow _ _).trans hXn_sub))
    have hT₂_v : T₂.vars ⊆ Finset.range (n + 1) :=
      hC_vars.trans (Finset.range_mono (Nat.le_succ n))
    have hT₃_v : T₃.vars ⊆ Finset.range (n + 1) :=
      (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp) hB_vars)
    have hT₄_v : T₄.vars ⊆ Finset.range (n + 1) :=
      (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
        (vars_natCast_subset _ _) hA_vars)
    let C_next : MvPolynomial ℕ W :=
      (MvPolynomial.X n ^ p) ^ p * MvPolynomial.C (DeltaRing.delta p v_n) +
      DeltaRing.delta p C_n +
      B_n ^ p * MvPolynomial.C (DeltaRing.delta p ξ) +
      A_n ^ p -
      DeltaRing.carry p T₁ T₂ -
      DeltaRing.carry p (T₁ + T₂) T₃ -
      DeltaRing.carry p (T₁ + T₂ + T₃) T₄
    let B_next : MvPolynomial ℕ W :=
      MvPolynomial.C ξ ^ (p - 1) * DeltaRing.delta p B_n - MvPolynomial.C a_ξ * q₀
    let A_next : MvPolynomial ℕ W :=
      (MvPolynomial.C v_n ^ p + (p : MvPolynomial ℕ W) * MvPolynomial.C (DeltaRing.delta p v_n)) *
        D_n +
      MvPolynomial.C (DeltaRing.delta p ξ) * DeltaRing.delta p B_n +
      ((p : MvPolynomial ℕ W) ^ (p - 1) + DeltaRing.delta p (p : MvPolynomial ℕ W)) *
        DeltaRing.delta p A_n -
      (p : MvPolynomial ℕ W) ^ (p - 2) * A_n ^ p -
      MvPolynomial.C b_ξ * q₀
    have hC_next_vars : C_next.vars ⊆ Finset.range (n + 1) := by
      have hsub1 : ((MvPolynomial.X n ^ p) ^ p *
          MvPolynomial.C (DeltaRing.delta p v_n)).vars ⊆ Finset.range (n + 1) :=
        (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          ((MvPolynomial.vars_pow _ _).trans ((MvPolynomial.vars_pow _ _).trans hXn_sub))
          (by simp))
      have hsub2 : (DeltaRing.delta p C_n).vars ⊆ Finset.range (n + 1) :=
        vars_delta_subset (p := p) hC_vars
      have hsub3 : (B_n ^ p * MvPolynomial.C (DeltaRing.delta p ξ)).vars ⊆ Finset.range (n + 1) :=
        (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          ((MvPolynomial.vars_pow _ _).trans hB_vars) (by simp))
      have hsub4 : (A_n ^ p).vars ⊆ Finset.range (n + 1) :=
        (MvPolynomial.vars_pow _ _).trans hA_vars
      have hc1 : (DeltaRing.carry p T₁ T₂).vars ⊆ Finset.range (n + 1) :=
        vars_carry_subset hT₁_v hT₂_v
      have hT12_v : (T₁ + T₂).vars ⊆ Finset.range (n + 1) :=
        (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset hT₁_v hT₂_v)
      have hc2 : (DeltaRing.carry p (T₁ + T₂) T₃).vars ⊆ Finset.range (n + 1) :=
        vars_carry_subset hT12_v hT₃_v
      have hT123_v : (T₁ + T₂ + T₃).vars ⊆ Finset.range (n + 1) :=
        (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset hT12_v hT₃_v)
      have hc3 : (DeltaRing.carry p (T₁ + T₂ + T₃) T₄).vars ⊆ Finset.range (n + 1) :=
        vars_carry_subset hT123_v hT₄_v
      refine vars_sub_subset_finset ?_ hc3
      refine vars_sub_subset_finset ?_ hc2
      refine vars_sub_subset_finset ?_ hc1
      refine (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ?_ hsub4)
      refine (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ?_ hsub3)
      exact (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset hsub1 hsub2)
    have hB_next_vars : B_next.vars ⊆ Finset.range (n + 2) := by
      have hdB : (DeltaRing.delta p B_n).vars ⊆ Finset.range (n + 2) :=
        vars_delta_subset (p := p) hB_vars
      refine vars_sub_subset_finset ?_ ?_
      · exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          ((MvPolynomial.vars_pow _ _).trans (by simp)) hdB)
      · exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp) hq₀_sub)
    have hA_next_vars : A_next.vars ⊆ Finset.range (n + 2) := by
      have hdB : (DeltaRing.delta p B_n).vars ⊆ Finset.range (n + 2) :=
        vars_delta_subset (p := p) hB_vars
      have hdA : (DeltaRing.delta p A_n).vars ⊆ Finset.range (n + 2) :=
        vars_delta_subset (p := p) hA_vars
      have hAp : (A_n ^ p).vars ⊆ Finset.range (n + 2) :=
        (MvPolynomial.vars_pow _ _).trans (hA_vars.trans (Finset.range_mono (Nat.le_succ (n + 1))))
      have hdp_v : (DeltaRing.delta p (p : MvPolynomial ℕ W)).vars ⊆ Finset.range (n + 2) := by
        rw [DeltaRing.delta_natCast_p]
        exact vars_sub_subset_finset (by simp)
          ((MvPolynomial.vars_pow _ _).trans (vars_natCast_subset _ _))
      have hp_v : ((p : MvPolynomial ℕ W) ^ (p - 1)).vars ⊆ Finset.range (n + 2) :=
        (MvPolynomial.vars_pow _ _).trans (vars_natCast_subset _ _)
      have hp2_v : ((p : MvPolynomial ℕ W) ^ (p - 2)).vars ⊆ Finset.range (n + 2) :=
        (MvPolynomial.vars_pow _ _).trans (vars_natCast_subset _ _)
      refine vars_sub_subset_finset ?_
        ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp) hq₀_sub))
      refine vars_sub_subset_finset ?_
        ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset hp2_v hAp))
      refine (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ?_
        ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          ((MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset hp_v hdp_v)) hdA)))
      refine (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset ?_
        ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp) hdB)))
      refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset ?_ hD_vars)
      exact (MvPolynomial.vars_add_subset _ _).trans (Finset.union_subset
        ((MvPolynomial.vars_pow _ _).trans (by simp))
        ((MvPolynomial.vars_mul _ _).trans (Finset.union_subset
          (vars_natCast_subset _ _) (by simp))))
    refine ⟨C_next, B_next, A_next, hC_next_vars, hB_next_vars, hA_next_vars, ?_⟩
    have hEn' : prismEq (p := p) ξ gLift n = MvPolynomial.C φξ * MvPolynomial.X (n + 1) + R_n := by
      dsimp only [φξ, v_n, R_n]; rw [hEn]; ring
    have hR_eq : R_n = T₁ + T₂ + T₃ + T₄ := rfl
    have hpow_ξ : (MvPolynomial.C ξ : MvPolynomial ℕ W) ^ p =
        MvPolynomial.C ξ * MvPolynomial.C ξ ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.pos]
    have hpow_p1 : (p : MvPolynomial ℕ W) ^ p =
        (p : MvPolynomial ℕ W) * (p : MvPolynomial ℕ W) ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.pos]
    have hpow_p2 : (p : MvPolynomial ℕ W) ^ (p - 1) =
        (p : MvPolynomial ℕ W) * (p : MvPolynomial ℕ W) ^ (p - 2) := by
      have h2 := hp.two_le
      rw [← pow_succ', show (p - 2) + 1 = p - 1 by omega]
    have hφξ_step : (DeltaRing.frobeniusLift p)^[n + 2] ξ =
        φξ ^ p + (p : W) * DeltaRing.delta p φξ := by
      rw [Function.iterate_succ_apply', DeltaRing.frobeniusLift_apply]
    have hδφξ : DeltaRing.delta p φξ =
        (DeltaRing.frobeniusLift p)^[n + 1] (DeltaRing.delta p ξ) :=
      iterate_frobeniusLift_delta (p := p) ξ (n + 1)
    rw [prismEq_succ, hEn', DeltaRing.delta_add, DeltaRing.delta_mul, mvPolyDelta_C, mvPolyDelta_X,
      hq₀_eq, hR_eq, DeltaRing.delta_add, DeltaRing.delta_add, DeltaRing.delta_add]
    dsimp only [T₁, T₂, T₃, T₄]
    rw [DeltaRing.delta_mul, mvPolyDelta_C, hD_eq,
      DeltaRing.delta_mul, mvPolyDelta_C,
      DeltaRing.delta_mul, DeltaRing.delta_natCast_p,
      hφξ_step, hδφξ]
    conv_lhs => arg 2; rw [hφξ_span']
    simp only [map_add, map_pow, map_mul, map_natCast]
    dsimp only [C_next, B_next, A_next, T₁, T₂, T₃, T₄]
    rw [DeltaRing.delta_natCast_p]
    linear_combination hpow_ξ * DeltaRing.delta p B_n + hpow_p1 * DeltaRing.delta p A_n -
      hpow_p2 * A_n ^ p

lemma coeff_zero_iterate_frobenius {S₀ : Type u} [CommRing S₀] [CharP S₀ p] (w : WittVector p S₀) :
    ∀ n : ℕ, ((DeltaRing.frobeniusLift p)^[n] w).coeff 0 = (w.coeff 0) ^ (p ^ n)
  | 0 => by simp
  | n + 1 => by
    have hstep : ((DeltaRing.frobeniusLift p)^[n + 1] w).coeff 0 =
        (((DeltaRing.frobeniusLift p)^[n] w).coeff 0) ^ p := by
      rw [Function.iterate_succ_apply']
      have hf : DeltaRing.frobeniusLift p ((DeltaRing.frobeniusLift p)^[n] w) =
          WittVector.frobenius ((DeltaRing.frobeniusLift p)^[n] w) :=
        RingHom.congr_fun (WittVector.frobeniusLift_eq_frobenius (p := p) (R := S₀)) _
      rw [hf, WittVector.coeff_frobenius_charP]
    rw [hstep, coeff_zero_iterate_frobenius w n, pow_succ, pow_mul]

noncomputable def prismEqModP {S₀ : Type u} [CommRing S₀] (ξ gLift : WittVector p S₀) (n : ℕ) :
    MvPolynomial ℕ S₀ :=
  MvPolynomial.map (WittVector.constantCoeff (p := p) (R := S₀)) (prismEq (p := p) ξ gLift n)

lemma prismEqModP_decomp {S₀ : Type u} [CommRing S₀] [CharP S₀ p]
    (ξ gLift : WittVector p S₀) (n : ℕ) :
    ∃ Cm_n Bm_n : MvPolynomial ℕ S₀,
      Cm_n.vars ⊆ Finset.range n ∧
      Bm_n.vars ⊆ Finset.range (n + 1) ∧
      prismEqModP (p := p) ξ gLift n =
        MvPolynomial.C ((ξ.coeff 0) ^ (p ^ (n + 1))) * MvPolynomial.X (n + 1) +
        MvPolynomial.C ((ξ.coeff 1) ^ (p ^ n)) * MvPolynomial.X n ^ p +
        Cm_n + MvPolynomial.C (ξ.coeff 0) * Bm_n := by
  obtain ⟨C_n, B_n, A_n, hC, hB, _, hEq⟩ := prismEq_decomp (p := p) ξ gLift n
  let red : MvPolynomial ℕ (WittVector p S₀) →+* MvPolynomial ℕ S₀ :=
    MvPolynomial.map (WittVector.constantCoeff (p := p) (R := S₀))
  refine ⟨red C_n, red B_n, (MvPolynomial.vars_map _ _).trans hC,
    (MvPolynomial.vars_map _ _).trans hB, ?_⟩
  have hp0 : (p : MvPolynomial ℕ S₀) = 0 := by
    rw [← map_natCast MvPolynomial.C, CharP.cast_eq_zero S₀ p, map_zero]
  rw [prismEqModP, hEq]
  simp only [map_add, map_mul, map_pow, map_natCast, MvPolynomial.map_C, MvPolynomial.map_X,
    WittVector.constantCoeff_apply, coeff_zero_iterate_frobenius, WittVector.delta_coeff_zero,
    hp0, zero_mul, add_zero]
  rfl

end PrismEquations

end DirectSummand
end

section
-- PrismStages
open Ideal MvPolynomial

universe u

namespace DirectSummand

section NilpotentBasis

private lemma mvq_smul {σ R : Type*} [CommRing R] {I : Ideal (MvPolynomial σ R)}
    (a : R) (y : MvPolynomial σ R ⧸ I) :
    a • y = Ideal.Quotient.mk I (MvPolynomial.C a) * y := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
  change Ideal.Quotient.mk I (a • f) = _
  rw [MvPolynomial.smul_eq_C_mul, map_mul]

private lemma mvq_sum_smul {A : Type*} [CommRing A] {g : Polynomial A}
    {ι : Type*} [Fintype ι] (f : ι → A) (x : AdjoinRoot g) :
    (∑ i, f i • x) = (∑ i, f i) • x := Finset.sum_smul.symm

variable {p : ℕ} [Fact p.Prime]

abbrev FinExp (p n : ℕ) := Fin n → Fin p

noncomputable def finMonomial {R : Type*} [CommRing R] {n : ℕ} (e : FinExp p n) :
    MvPolynomial (Fin n) R :=
  ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (e i : ℕ)

private lemma vars_X_mem_eq {σ R : Type*} [CommRing R] {i j : σ}
    (h : j ∈ (MvPolynomial.X i : MvPolynomial σ R).vars) : j = i := by
  classical
  obtain ⟨d, hd, hjd⟩ := (MvPolynomial.mem_vars_iff_mem_support j).mp h
  rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hd
  split_ifs at hd with h1
  · subst h1
    rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hjd
    split_ifs at hjd with h2
    · exact h2.symm
    · exact (hjd rfl).elim
  · exact (hd rfl).elim

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 320000 in
set_option synthInstance.maxSize 1024 in
private lemma triangular_basis_and_regular {R : Type u} [CommRing R] :
    ∀ (n : ℕ) (q : Fin n → MvPolynomial (Fin n) R),
      (∀ i : Fin n, ∃ (u : Rˣ) (c : MvPolynomial (Fin n) R),
        (∀ j ∈ c.vars, j < i) ∧ q i = MvPolynomial.C (u : R) * MvPolynomial.X i ^ p + c) →
      let I : Ideal (MvPolynomial (Fin n) R) := Ideal.span (Set.range q)
      let Φ : (FinExp p n → R) →ₗ[R] MvPolynomial (Fin n) R ⧸ I :=
        { toFun := fun a ↦ ∑ e : FinExp p n,
            a e • Ideal.Quotient.mk I (finMonomial (p := p) e)
          map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r a ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
      Function.Bijective Φ ∧
      (∀ (i : Fin n) (f : MvPolynomial (Fin n) R),
        f * q i ∈ Ideal.span (Set.range fun j : Fin i.val ↦ q ⟨j.val, j.isLt.trans i.isLt⟩) →
        f ∈ Ideal.span (Set.range fun j : Fin i.val ↦ q ⟨j.val, j.isLt.trans i.isLt⟩))
  | 0, q, _ => by
    dsimp only
    have hI : Ideal.span (Set.range q) = ⊥ := by
      rw [Set.range_eq_empty_iff.mpr inferInstance, Ideal.span_empty]
    refine ⟨⟨fun a b hab ↦ funext fun e ↦ ?_, fun y ↦ ?_⟩, fun i ↦ Fin.elim0 i⟩
    · have he : e = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      subst he
      have h1 : Ideal.Quotient.mk (Ideal.span (Set.range q))
          (MvPolynomial.C (a Fin.elim0)) =
          Ideal.Quotient.mk (Ideal.span (Set.range q)) (MvPolynomial.C (b Fin.elim0)) := by
        have hsum : ∀ x : FinExp p 0 → R,
            (∑ e' : FinExp p 0, x e' • Ideal.Quotient.mk (Ideal.span (Set.range q))
              (finMonomial (p := p) e')) =
            Ideal.Quotient.mk (Ideal.span (Set.range q)) (MvPolynomial.C (x Fin.elim0)) := by
          intro x
          rw [Fintype.sum_unique]
          simp only [finMonomial, Finset.univ_eq_empty, Finset.prod_empty, map_one,
            Algebra.smul_def, mul_one]
          erw [mvq_smul, mul_one]
          exact congrArg (fun i ↦ Ideal.Quotient.mk (Ideal.span (Set.range q))
            (MvPolynomial.C (x i))) (Subsingleton.elim _ _)

        change (∑ e' : FinExp p 0, a e' • Ideal.Quotient.mk (Ideal.span (Set.range q))
            (finMonomial (p := p) e')) =
          ∑ e' : FinExp p 0, b e' • Ideal.Quotient.mk (Ideal.span (Set.range q))
            (finMonomial (p := p) e') at hab
        rw [hsum, hsum] at hab
        exact hab
      rw [← sub_eq_zero, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, hI,
        Ideal.mem_bot] at h1
      exact sub_eq_zero.mp (MvPolynomial.C_injective _ _ (by simpa using h1))
    · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      let r := MvPolynomial.isEmptyRingEquiv R (Fin 0) f
      have hf : f = MvPolynomial.C r := by
        have h0 := (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm_apply_apply f
        rw [MvPolynomial.isEmptyRingEquiv_symm_apply] at h0
        exact h0.symm
      refine ⟨fun _ ↦ r, ?_⟩
      change (∑ e' : FinExp p 0, r • Ideal.Quotient.mk (Ideal.span (Set.range q))
        (finMonomial (p := p) e')) = _
      rw [Fintype.sum_unique]
      simp only [finMonomial, Finset.univ_eq_empty, Finset.prod_empty, map_one,
        Algebra.smul_def, mul_one, hf]
      erw [mvq_smul, mul_one]

  | n + 1, q, hq => by
    rcases subsingleton_or_nontrivial R with hsub | hnt
    · exact ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩,
        fun i f _ ↦ by
          rw [Subsingleton.elim f 0]
          exact Ideal.zero_mem _⟩

    let equivVar : Fin (n + 1) ≃ Option (Fin n) :=
      { toFun := Fin.lastCases none some
        invFun := Option.elim' (Fin.last n) Fin.castSucc
        left_inv := fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
        right_inv := fun o ↦ by cases o <;> simp }
    let ePoly : MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
      (MvPolynomial.renameEquiv R equivVar).trans (MvPolynomial.optionEquivLeft R (Fin n))
    have hePoly_X_last : ePoly (MvPolynomial.X (Fin.last n)) = Polynomial.X := by
      simp [ePoly, equivVar]
    have hePoly_X_cast (j : Fin n) :
        ePoly (MvPolynomial.X j.castSucc) = Polynomial.C (MvPolynomial.X j) := by
      simp [ePoly, equivVar]
    have hePoly_C (r : R) : ePoly (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
      simp [ePoly]

    have hcoeff_of_lt : ∀ f : MvPolynomial (Fin (n + 1)) R,
        (∀ j ∈ f.vars, j < Fin.last n) →
        ∃ f' : MvPolynomial (Fin n) R,
          ePoly f = Polynomial.C f' ∧
          (∀ k : Fin n, k ∈ f'.vars → k.castSucc ∈ f.vars) := by
      intro f hf
      let ev : MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
        MvPolynomial.aeval (Fin.lastCases (motive := fun _ ↦ MvPolynomial (Fin n) R)
          0 MvPolynomial.X)
      have hev_eq : ePoly f = Polynomial.C (ev f) := by
        rw [f.as_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, hePoly_C,
          MvPolynomial.aeval_C]
        congr 1
        rw [Finsupp.prod, map_prod, map_prod, map_prod]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjlt : j < Fin.last n :=
          hf j ((MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨m, hm, hj⟩)
        obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hjlt)
        rw [map_pow, map_pow, map_pow, hePoly_X_cast, MvPolynomial.aeval_X,
          Fin.lastCases_castSucc]
      refine ⟨ev f, hev_eq, fun k hk ↦ ?_⟩

      by_contra hnot
      have hev_sub : (ev f).vars ⊆ (f.vars).biUnion
          (fun j ↦ (Fin.lastCases (motive := fun _ ↦ MvPolynomial (Fin n) R)
            0 MvPolynomial.X j).vars) := by
        nth_rw 1 [f.as_sum]
        rw [map_sum]
        refine (MvPolynomial.vars_sum_subset _ _).trans ?_
        rw [Finset.biUnion_subset]
        intro m hm
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C]
        refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp) ?_)
        rw [Finsupp.prod, map_prod]
        intro x hx
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_prod _ hx)
        rw [map_pow, MvPolynomial.aeval_X] at hxj
        exact Finset.mem_biUnion.mpr
          ⟨j, (MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨m, hm, hj⟩,
            MvPolynomial.vars_pow _ _ hxj⟩
      obtain ⟨j, hjf, hjk⟩ := Finset.mem_biUnion.mp (hev_sub hk)
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j hjf hjk
      · intro _ h0; simp at h0
      · intro hj'f hj'k
        rw [Fin.lastCases_castSucc] at hj'k
        have hkj : k = j' := vars_X_mem_eq hj'k
        subst hkj
        exact hnot hj'f

    have hq_lower : ∀ i : Fin n, ∃ q'i : MvPolynomial (Fin n) R,
        ePoly (q i.castSucc) = Polynomial.C q'i ∧
        (∃ (u : Rˣ) (c : MvPolynomial (Fin n) R),
          (∀ j ∈ c.vars, j < i) ∧ q'i = MvPolynomial.C (u : R) * MvPolynomial.X i ^ p + c) := by
      intro i
      obtain ⟨u, c, hc_vars, hqi⟩ := hq i.castSucc
      obtain ⟨c', hc'_eq, hc'_vars⟩ := hcoeff_of_lt c fun j hj ↦
        (hc_vars j hj).trans (Fin.castSucc_lt_last i)
      refine ⟨MvPolynomial.C (u : R) * MvPolynomial.X i ^ p + c', ?_, u, c', ?_, rfl⟩
      · rw [hqi, map_add, map_mul, map_pow, hePoly_C, hePoly_X_cast, hc'_eq]
        simp
      · intro j hj
        exact Fin.castSucc_lt_castSucc_iff.mp (hc_vars j.castSucc (hc'_vars j hj))
    choose q' hq'_eq hq'_form using hq_lower
    obtain ⟨u_last, c_last, hc_last_vars, hq_last⟩ := hq (Fin.last n)
    obtain ⟨c'_last, hc'_last_eq, _⟩ := hcoeff_of_lt c_last hc_last_vars
    have hIH := triangular_basis_and_regular n q' hq'_form
    dsimp only at hIH
    let I' : Ideal (MvPolynomial (Fin n) R) := Ideal.span (Set.range q')
    let Q' := MvPolynomial (Fin n) R ⧸ I'
    letI : CommRing Q' := inferInstance
    have hntQ' : Nontrivial Q' := by
      let e0 : FinExp p n := fun _ ↦ ⟨0, (Fact.out : p.Prime).pos⟩
      have hntF : Nontrivial (FinExp p n → R) := by
        obtain ⟨a, b, hab⟩ := hnt
        exact ⟨fun _ ↦ a, fun _ ↦ b, fun h ↦ hab (congrFun h e0)⟩
      exact (Equiv.ofBijective _ hIH.1).symm.nontrivial
    let I : Ideal (MvPolynomial (Fin (n + 1)) R) := Ideal.span (Set.range q)
    let I_prev : Ideal (MvPolynomial (Fin (n + 1)) R) :=
      Ideal.span (Set.range fun j : Fin n ↦ q j.castSucc)

    let πPoly : MvPolynomial (Fin (n + 1)) R →+* Polynomial Q' :=
      (Polynomial.mapRingHom (Ideal.Quotient.mk I')).comp ePoly.toRingHom
    have hπPoly_surj : Function.Surjective πPoly :=
      (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp ePoly.surjective
    have hπPoly_ker : RingHom.ker πPoly = I_prev := by
      apply le_antisymm
      · intro f hf
        rw [RingHom.mem_ker] at hf
        change Polynomial.mapRingHom (Ideal.Quotient.mk I') (ePoly f) = 0 at hf

        have hcoeff : ∀ k : ℕ, (ePoly f).coeff k ∈ I' := fun k ↦ by
          have hk := congrArg (fun g : Polynomial Q' ↦ g.coeff k) hf
          rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero,
            Ideal.Quotient.eq_zero_iff_mem] at hk
          exact hk

        have hf_eq : f = ∑ k ∈ (ePoly f).support,
            ePoly.symm (Polynomial.C ((ePoly f).coeff k)) * MvPolynomial.X (Fin.last n) ^ k := by
          apply ePoly.injective
          rw [map_sum]
          conv_lhs => rw [(ePoly f).as_sum_support_C_mul_X_pow]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, map_pow, ePoly.apply_symm_apply, hePoly_X_last]
        rw [hf_eq]
        refine Ideal.sum_mem I_prev fun k _ ↦ Ideal.mul_mem_right _ I_prev ?_

        have hmem_prev : ∀ r ∈ I', ePoly.symm (Polynomial.C r) ∈ I_prev := by
          intro r hr
          refine Submodule.span_induction (p := fun r _ ↦ ePoly.symm (Polynomial.C r) ∈ I_prev)
            ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [map_add, map_add]; exact I_prev.add_mem ha hb)
            (fun a b _ hb ↦ by
              rw [smul_eq_mul, map_mul, map_mul]; exact I_prev.mul_mem_left _ hb) hr
          rintro _ ⟨i, rfl⟩
          rw [← hq'_eq i, ePoly.symm_apply_apply]
          exact Ideal.subset_span ⟨i, rfl⟩
        exact hmem_prev _ (hcoeff k)
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        change Polynomial.mapRingHom (Ideal.Quotient.mk I') (ePoly (q i.castSucc)) = 0
        rw [hq'_eq i, Polynomial.coe_mapRingHom, Polynomial.map_C]
        have hi : Ideal.Quotient.mk I' (q' i) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
        rw [hi, map_zero]

    let g : Polynomial Q' :=
      Polynomial.X ^ p +
        Polynomial.C (Ideal.Quotient.mk I' (MvPolynomial.C (↑u_last⁻¹ : R) * c'_last))
    have hg_monic : g.Monic := by
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      exact Polynomial.monic_X_pow_add (lt_of_le_of_lt Polynomial.degree_C_le
        (by exact_mod_cast hp_pos))
    have hg_natDeg : g.natDegree = p := by
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow p
      · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hp_pos
    have hπ_last : πPoly (q (Fin.last n)) =
        Polynomial.C (algebraMap R Q' (u_last : R)) * g := by
      change Polynomial.mapRingHom (Ideal.Quotient.mk I') (ePoly (q (Fin.last n))) = _
      rw [hq_last, map_add, map_mul, map_pow, hePoly_C, hePoly_X_last, hc'_last_eq]
      rw [Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_C, Polynomial.map_X]
      dsimp only [g]
      rw [mul_add, ← Polynomial.C_mul]
      congr 1
      change Polynomial.C (Ideal.Quotient.mk I' c'_last) =
        Polynomial.C (Ideal.Quotient.mk I' (MvPolynomial.C (u_last : R)) *
          Ideal.Quotient.mk I' (MvPolynomial.C (↑u_last⁻¹ : R) * c'_last))
      rw [← map_mul, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

    let πQ : MvPolynomial (Fin (n + 1)) R →+* AdjoinRoot g :=
      (AdjoinRoot.mk g).comp πPoly
    have hπQ_surj : Function.Surjective πQ := (AdjoinRoot.mk_surjective (g := g)).comp hπPoly_surj
    have hπQ_ker : RingHom.ker πQ = I := by
      apply le_antisymm
      · intro f hf
        change AdjoinRoot.mk g (πPoly f) = 0 at hf
        rw [AdjoinRoot.mk_eq_zero] at hf
        obtain ⟨h, hh⟩ := hf
        obtain ⟨h₀, hh₀⟩ := hπPoly_surj h
        have hdiff : f - h₀ * MvPolynomial.C (↑u_last⁻¹ : R) * q (Fin.last n) ∈
            RingHom.ker πPoly := by
          rw [RingHom.mem_ker, map_sub, map_mul, map_mul, hh, hh₀, hπ_last]
          have hu_inv : πPoly (MvPolynomial.C (↑u_last⁻¹ : R)) *
              Polynomial.C (algebraMap R Q' (u_last : R)) = 1 := by
            change Polynomial.mapRingHom (Ideal.Quotient.mk I')
                (ePoly (MvPolynomial.C (↑u_last⁻¹ : R))) *
              Polynomial.C (Ideal.Quotient.mk I' (MvPolynomial.C (u_last : R))) = 1
            rw [hePoly_C, Polynomial.coe_mapRingHom, Polynomial.map_C, ← Polynomial.C_mul,
              ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one, map_one]
          linear_combination -h * g * hu_inv
        rw [hπPoly_ker] at hdiff
        have hle : I_prev ≤ I := Ideal.span_mono fun x hx ↦ by
          obtain ⟨i, rfl⟩ := hx; exact ⟨i.castSucc, rfl⟩
        have hmem_last : h₀ * MvPolynomial.C (↑u_last⁻¹ : R) * q (Fin.last n) ∈ I :=
          Ideal.mul_mem_left I _ (Ideal.subset_span ⟨Fin.last n, rfl⟩)
        have := I.add_mem (hle hdiff) hmem_last
        simpa using this
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        change AdjoinRoot.mk g (πPoly (q i)) = 0
        rw [AdjoinRoot.mk_eq_zero, ← Ideal.mem_span_singleton]
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [hπ_last]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
        · have hj : q j.castSucc ∈ RingHom.ker πPoly := by
            rw [hπPoly_ker]; exact Ideal.subset_span ⟨j, rfl⟩
          rw [RingHom.mem_ker.mp hj]; exact Ideal.zero_mem _
    let eQ : MvPolynomial (Fin (n + 1)) R ⧸ I ≃+* AdjoinRoot g :=
      (Ideal.quotEquivOfEq hπQ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hπQ_surj)
    have heQ_mk (f : MvPolynomial (Fin (n + 1)) R) : eQ (Ideal.Quotient.mk I f) = πQ f := rfl

    have hbi : Function.Bijective
        (fun a : FinExp p (n + 1) → R ↦
          ∑ e : FinExp p (n + 1), a e • Ideal.Quotient.mk I (finMonomial (p := p) e)) := by
      let pb := AdjoinRoot.powerBasis' hg_monic
      have hdim : pb.dim = p := hg_natDeg

      let splitExp : FinExp p (n + 1) ≃ FinExp p n × Fin p :=
        { toFun := fun e ↦ (fun j ↦ e j.castSucc, e (Fin.last n))
          invFun := fun ⟨e', d⟩ ↦ Fin.lastCases d e'
          left_inv := fun e ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
          right_inv := fun ⟨e', d⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp) }
      let Φ' : (FinExp p n → R) ≃ Q' := Equiv.ofBijective _ hIH.1
      let eCoeff : (FinExp p (n + 1) → R) ≃ (Fin pb.dim → Q') :=
        (Equiv.arrowCongr splitExp (Equiv.refl R)).trans <|
        (Equiv.curry (FinExp p n) (Fin p) R).trans <|
        { toFun := fun f k ↦ Φ' (fun e' ↦ f e' (Fin.cast hdim k))
          invFun := fun h e' d ↦ Φ'.symm (h (Fin.cast hdim.symm d)) e'
          left_inv := fun f ↦ funext fun e' ↦ funext fun d ↦ by
            simp only [Equiv.symm_apply_apply]
            congr 1
          right_inv := fun h ↦ funext fun k ↦ by
            dsimp only
            have : (fun e' ↦ Φ'.symm (h (Fin.cast hdim.symm (Fin.cast hdim k))) e') =
                Φ'.symm (h k) := funext fun e' ↦ by simp
            rw [this, Equiv.apply_symm_apply] }
      let eAdjoin : (Fin pb.dim → Q') ≃ AdjoinRoot g :=
        (Finsupp.linearEquivFunOnFinite Q' Q' (Fin pb.dim)).symm.toEquiv.trans
          pb.basis.repr.symm.toEquiv
      have hcomm : ∀ a : FinExp p (n + 1) → R,
          eQ (∑ e : FinExp p (n + 1), a e • Ideal.Quotient.mk I (finMonomial (p := p) e)) =
            eAdjoin (eCoeff a) := by
        intro a
        rw [map_sum]
        have hterm : ∀ e : FinExp p (n + 1),
            eQ (a e • Ideal.Quotient.mk I (finMonomial (p := p) e)) =
              (Ideal.Quotient.mk I' (MvPolynomial.C (a e) *
                finMonomial (p := p) (fun j : Fin n ↦ e j.castSucc))) •
                pb.gen ^ (e (Fin.last n) : ℕ) := by
          intro e
          erw [mvq_smul, map_mul, heQ_mk]
          change πQ (MvPolynomial.C (a e)) * πQ (finMonomial (p := p) e) = _
          rw [finMonomial, Fin.prod_univ_castSucc, map_mul, map_prod, map_pow]
          have hlast : πQ (MvPolynomial.X (Fin.last n)) = pb.gen := by
            change AdjoinRoot.mk g
                (Polynomial.mapRingHom (Ideal.Quotient.mk I')
                  (ePoly (MvPolynomial.X (Fin.last n)))) =
              AdjoinRoot.root g
            rw [hePoly_X_last, Polynomial.coe_mapRingHom, Polynomial.map_X]
            rfl
          have hcast (j : Fin n) : πQ (MvPolynomial.X j.castSucc) =
              AdjoinRoot.of g (Ideal.Quotient.mk I' (MvPolynomial.X j)) := by
            change AdjoinRoot.mk g
                (Polynomial.mapRingHom (Ideal.Quotient.mk I')
                  (ePoly (MvPolynomial.X j.castSucc))) =
              AdjoinRoot.mk g
                (Polynomial.C (Ideal.Quotient.mk I' (MvPolynomial.X j)))
            rw [hePoly_X_cast, Polynomial.coe_mapRingHom, Polynomial.map_C]
          have hC : πQ (MvPolynomial.C (a e)) =
              AdjoinRoot.of g (Ideal.Quotient.mk I' (MvPolynomial.C (a e))) := by
            change AdjoinRoot.mk g
                (Polynomial.mapRingHom (Ideal.Quotient.mk I') (ePoly (MvPolynomial.C (a e)))) = _
            rw [hePoly_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
            rfl
          rw [← mul_assoc]
          simp_rw [map_pow, hcast, hlast, hC, ← map_pow, ← map_prod, ← map_mul]
          erw [Algebra.smul_def]
          rfl
        simp_rw [hterm]

        rw [← Equiv.sum_comp splitExp.symm, Fintype.sum_prod_type_right]
        have hreindex : ∀ d : Fin p,
            ∑ e' : FinExp p n,
              Ideal.Quotient.mk I' (MvPolynomial.C (a (splitExp.symm (e', d))) *
                finMonomial (p := p) (fun j : Fin n ↦ (splitExp.symm (e', d)) j.castSucc)) •
                pb.gen ^ ((splitExp.symm (e', d)) (Fin.last n) : ℕ) =
            (Φ' fun e' ↦ a (splitExp.symm (e', d))) • pb.gen ^ (d : ℕ) := by
          intro d
          have hsplit2 (e' : FinExp p n) : (splitExp.symm (e', d)) (Fin.last n) = d := by
            simp [splitExp]
          simp_rw [hsplit2]
          erw [mvq_sum_smul (g := g)]
          congr 1
          change _ = ∑ e' : FinExp p n,
            a (splitExp.symm (e', d)) • Ideal.Quotient.mk I' (finMonomial (p := p) e')
          refine Finset.sum_congr rfl fun e' _ ↦ ?_
          have hsplit1 : (fun j : Fin n ↦ (splitExp.symm (e', d)) j.castSucc) = e' :=
            funext fun _ ↦ by simp [splitExp]
          erw [hsplit1, mvq_smul, map_mul]

        simp_rw [hreindex]
        rw [← Equiv.sum_comp (Fin.castOrderIso hdim).toEquiv]
        change _ = (pb.basis.repr.symm (Finsupp.equivFunOnFinite.symm (eCoeff a)))
        rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
          Finsupp.sum_fintype _ _ (fun i ↦ zero_smul Q' (pb.basis i))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk_eq : (Finsupp.equivFunOnFinite.symm (eCoeff a)) k = eCoeff a k := rfl
        rw [hk_eq, PowerBasis.coe_basis]
        rfl
      have hcomp_eq : eQ ∘ (fun a : FinExp p (n + 1) → R ↦
          ∑ e : FinExp p (n + 1), a e • Ideal.Quotient.mk I (finMonomial (p := p) e)) =
          eAdjoin ∘ eCoeff := funext hcomm
      have hbi_comp : Function.Bijective (eQ ∘ (fun a : FinExp p (n + 1) → R ↦
          ∑ e : FinExp p (n + 1), a e • Ideal.Quotient.mk I (finMonomial (p := p) e))) := by
        rw [hcomp_eq]; exact eAdjoin.bijective.comp eCoeff.bijective
      exact (eQ.bijective.of_comp_iff' _).mp hbi_comp

    refine ⟨hbi, fun i f hf ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i f hf
    ·
      intro f hf
      have hspan_eq : Ideal.span (Set.range fun j : Fin (Fin.last n).val ↦
            q ⟨j.val, j.isLt.trans (Fin.last n).isLt⟩) = I_prev := rfl
      rw [hspan_eq] at hf ⊢
      rw [← hπPoly_ker, RingHom.mem_ker] at hf ⊢
      rw [map_mul, hπ_last] at hf
      have hmul : πPoly f * g = 0 := by
        have hunit : IsUnit (Polynomial.C (algebraMap R Q' (u_last : R))) :=
          (u_last.isUnit.map (algebraMap R Q')).map Polynomial.C
        exact hunit.mul_left_eq_zero.mp (by linear_combination hf)
      exact hg_monic.isRegular.right (by simpa only [zero_mul] using hmul)
    ·
      intro f hf
      let J : Ideal (MvPolynomial (Fin (n + 1)) R) :=
        Ideal.span (Set.range fun j : Fin i₀.castSucc.val ↦
          q ⟨j.val, j.isLt.trans i₀.castSucc.isLt⟩)
      let J' : Ideal (MvPolynomial (Fin n) R) :=
        Ideal.span (Set.range fun j : Fin i₀.val ↦
          q' ⟨j.val, j.isLt.trans i₀.isLt⟩)
      have hmem_iff : ∀ h : MvPolynomial (Fin (n + 1)) R,
          h ∈ J ↔ ∀ k : ℕ, (ePoly h).coeff k ∈ J' := by
        intro h
        constructor
        · intro hh
          refine Submodule.span_induction (p := fun x _ ↦ ∀ k, (ePoly x).coeff k ∈ J')
            ?_ (fun _ ↦ by simp) (fun a b _ _ ha hb k ↦ by
              rw [map_add, Polynomial.coeff_add]; exact J'.add_mem (ha k) (hb k))
            (fun a b _ hb k ↦ by
              rw [smul_eq_mul, map_mul, Polynomial.coeff_mul]
              exact J'.sum_mem fun xy _ ↦ J'.mul_mem_left _ (hb xy.2)) hh
          rintro _ ⟨j, rfl⟩ k
          have hqj : ePoly (q ⟨j.val, j.isLt.trans i₀.castSucc.isLt⟩) =
              Polynomial.C (q' ⟨j.val, j.isLt.trans i₀.isLt⟩) :=
            hq'_eq ⟨j.val, j.isLt.trans i₀.isLt⟩
          rw [hqj, Polynomial.coeff_C]
          split_ifs
          · exact Ideal.subset_span ⟨j, rfl⟩
          · exact J'.zero_mem
        · intro hcoeff
          have hh_eq : h = ∑ k ∈ (ePoly h).support,
              ePoly.symm (Polynomial.C ((ePoly h).coeff k)) * MvPolynomial.X (Fin.last n) ^ k := by
            apply ePoly.injective
            rw [map_sum]
            conv_lhs => rw [(ePoly h).as_sum_support_C_mul_X_pow]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_mul, map_pow, ePoly.apply_symm_apply, hePoly_X_last]
          rw [hh_eq]
          refine Ideal.sum_mem J fun k _ ↦ Ideal.mul_mem_right _ J ?_
          refine Submodule.span_induction (p := fun r _ ↦ ePoly.symm (Polynomial.C r) ∈ J)
            ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [map_add, map_add]; exact J.add_mem ha hb)
            (fun a b _ hb ↦ by
              rw [smul_eq_mul, map_mul, map_mul]; exact J.mul_mem_left _ hb) (hcoeff k)
          rintro _ ⟨j, rfl⟩
          have hqj : ePoly (q ⟨j.val, j.isLt.trans i₀.castSucc.isLt⟩) =
              Polynomial.C (q' ⟨j.val, j.isLt.trans i₀.isLt⟩) :=
            hq'_eq ⟨j.val, j.isLt.trans i₀.isLt⟩
          rw [← hqj, ePoly.symm_apply_apply]
          exact Ideal.subset_span ⟨j, rfl⟩
      rw [hmem_iff] at hf ⊢
      intro k
      have hk := hf k
      rw [map_mul, hq'_eq i₀, Polynomial.coeff_mul_C] at hk
      exact hIH.2 i₀ ((ePoly f).coeff k) hk

private lemma koszul_syzygy_of_regular {P : Type*} [CommRing P] :
    ∀ (n : ℕ) (q : Fin n → P),
      (∀ (i : Fin n) (f : P),
        f * q i ∈ Ideal.span (Set.range fun j : Fin i.val ↦ q ⟨j.val, j.isLt.trans i.isLt⟩) →
        f ∈ Ideal.span (Set.range fun j : Fin i.val ↦ q ⟨j.val, j.isLt.trans i.isLt⟩)) →
      ∀ g : Fin n → P, (∑ i : Fin n, g i * q i = 0) →
        ∃ s : Fin n → Fin n → P,
          (∀ i j, s j i = -s i j) ∧ (∀ i, s i i = 0) ∧
          (∀ i, g i = ∑ j : Fin n, s i j * q j)
  | 0, _, _, _, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | n + 1, q, hreg, g, hsum => by
    let q' : Fin n → P := fun j ↦ q j.castSucc
    have hlast_mem : g (Fin.last n) * q (Fin.last n) ∈
        Ideal.span (Set.range fun j : Fin (Fin.last n).val ↦
          q ⟨j.val, j.isLt.trans (Fin.last n).isLt⟩) := by
      rw [Fin.sum_univ_castSucc] at hsum
      have heq : g (Fin.last n) * q (Fin.last n) =
          ∑ j : Fin n, (-g j.castSucc) * q j.castSucc := by
        have h1 : g (Fin.last n) * q (Fin.last n) =
            -(∑ j : Fin n, g j.castSucc * q j.castSucc) := by linear_combination hsum
        rw [h1, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
      exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    have hglast : g (Fin.last n) ∈ Ideal.span (Set.range q') := by
      have h := hreg (Fin.last n) (g (Fin.last n)) hlast_mem
      convert h using 2
      ext x
      simp only [q', Set.mem_range]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy⟩⟩
    rw [Ideal.mem_span_range_iff_exists_fun] at hglast
    obtain ⟨c, hc⟩ := hglast

    let g' : Fin n → P := fun j ↦ g j.castSucc + c j * q (Fin.last n)
    have hsum' : ∑ j : Fin n, g' j * q' j = 0 := by
      rw [Fin.sum_univ_castSucc] at hsum
      have hc' : g (Fin.last n) * q (Fin.last n) =
          ∑ j : Fin n, (c j * q (Fin.last n)) * q' j := by
        rw [← hc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [q']; ring
      have hsplit : ∑ j : Fin n, g' j * q' j =
          (∑ j : Fin n, g j.castSucc * q j.castSucc) +
            ∑ j : Fin n, (c j * q (Fin.last n)) * q' j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [g', q']; ring
      rw [hsplit, ← hc', hsum]
    have hreg' : ∀ (i : Fin n) (f : P),
        f * q' i ∈ Ideal.span (Set.range fun j : Fin i.val ↦ q' ⟨j.val, j.isLt.trans i.isLt⟩) →
        f ∈ Ideal.span (Set.range fun j : Fin i.val ↦ q' ⟨j.val, j.isLt.trans i.isLt⟩) :=
      fun i f hf ↦ hreg i.castSucc f hf
    obtain ⟨s', hskew', hdiag', hrep'⟩ := koszul_syzygy_of_regular n q' hreg' g' hsum'
    let s : Fin (n + 1) → Fin (n + 1) → P :=
      Fin.lastCases (Fin.lastCases 0 c) (fun i ↦ Fin.lastCases (-c i) (fun j ↦ s' i j))
    refine ⟨s, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [s]
      · simp [s]
      · simp [s]
      · simp only [s, Fin.lastCases_castSucc]
        exact hskew' i' j'
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp [s]
      · simp only [s, Fin.lastCases_castSucc]
        exact hdiag' i'
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · rw [Fin.sum_univ_castSucc]
        simp only [s, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero]
        simpa [q', smul_eq_mul] using hc.symm
      · rw [Fin.sum_univ_castSucc]
        simp only [s, Fin.lastCases_last, Fin.lastCases_castSucc]
        have h := hrep' i'
        dsimp only [g', q'] at h
        linear_combination h

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 320000 in
set_option synthInstance.maxSize 1024 in
lemma nilpotent_basis_bijective {S₀ : Type u} [CommRing S₀] {ξ₀ : S₀}
    (hξ₀ : IsSMulRegular S₀ ξ₀) (n : ℕ) (q : Fin n → MvPolynomial (Fin n) S₀)
    (hq : ∀ i : Fin n, ∃ (u : S₀ˣ) (c b : MvPolynomial (Fin n) S₀),
      (∀ j ∈ c.vars, j < i) ∧
      q i = MvPolynomial.C (u : S₀) * MvPolynomial.X i ^ p + c + MvPolynomial.C ξ₀ * b)
    (k : ℕ) :
    let Rk := S₀ ⧸ Ideal.span {ξ₀ ^ k}
    let mk_k : S₀ →+* Rk := Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k})
    let Ik : Ideal (MvPolynomial (Fin n) Rk) :=
      Ideal.span (Set.range fun i ↦ MvPolynomial.map mk_k (q i))
    Function.Bijective (fun a : FinExp p n → Rk ↦
      ∑ e : FinExp p n, a e • Ideal.Quotient.mk Ik (finMonomial (p := p) e)) := by
  dsimp only
  let Rk := S₀ ⧸ Ideal.span {ξ₀ ^ k}
  let mk_k : S₀ →+* Rk := Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k})
  let Ik : Ideal (MvPolynomial (Fin n) Rk) :=
    Ideal.span (Set.range fun i ↦ MvPolynomial.map mk_k (q i))
  let R₁ := S₀ ⧸ Ideal.span {ξ₀}
  let mk₁ : S₀ →+* R₁ := Ideal.Quotient.mk (Ideal.span {ξ₀})
  let q₁ : Fin n → MvPolynomial (Fin n) R₁ := fun i ↦ MvPolynomial.map mk₁ (q i)
  have hq₁ : ∀ i : Fin n, ∃ (u : R₁ˣ) (c : MvPolynomial (Fin n) R₁),
      (∀ j ∈ c.vars, j < i) ∧ q₁ i = MvPolynomial.C (u : R₁) * MvPolynomial.X i ^ p + c := by
    intro i
    obtain ⟨u, c, b, hc, hqi⟩ := hq i
    refine ⟨Units.map mk₁.toMonoidHom u, MvPolynomial.map mk₁ c,
      fun j hj ↦ hc j (MvPolynomial.vars_map _ _ hj), ?_⟩
    simp only [q₁, hqi, map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
      Units.coe_map]
    have hξ0 : mk₁ ξ₀ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hξ0, map_zero, zero_mul, add_zero]
    rfl
  have hbase := triangular_basis_and_regular (p := p) n q₁ hq₁
  dsimp only at hbase
  let I₁ : Ideal (MvPolynomial (Fin n) R₁) := Ideal.span (Set.range q₁)

  have hCξ₀_reg : IsSMulRegular (MvPolynomial (Fin n) S₀)
      (MvPolynomial.C ξ₀ : MvPolynomial (Fin n) S₀) := by
    intro f g hfg
    ext m
    have hm := congrArg (fun p : MvPolynomial (Fin n) S₀ ↦ p.coeff m) hfg
    simp only [smul_eq_mul, MvPolynomial.coeff_C_mul] at hm
    exact hξ₀ hm

  have hinj_lift : ∀ (r : ℕ) (a : FinExp p n → S₀) (g : Fin n → MvPolynomial (Fin n) S₀)
      (h : MvPolynomial (Fin n) S₀),
      (∑ e : FinExp p n, MvPolynomial.C (a e) * finMonomial (p := p) e) =
        (∑ i : Fin n, g i * q i) + MvPolynomial.C (ξ₀ ^ r) * h →
      ∀ e : FinExp p n, ξ₀ ^ r ∣ a e := by
    intro r
    induction r with
    | zero => intro a _ _ _ e; simp
    | succ r ih =>
      intro a g h heq

      have hmod1 : (∑ e : FinExp p n, mk₁ (a e) • Ideal.Quotient.mk I₁ (finMonomial (p := p) e)) =
          0 := by
        have h1 := congrArg (fun x ↦ Ideal.Quotient.mk I₁ (MvPolynomial.map mk₁ x)) heq
        have hlhs : Ideal.Quotient.mk I₁ (MvPolynomial.map mk₁
            (∑ e : FinExp p n, MvPolynomial.C (a e) * finMonomial (p := p) e)) =
            ∑ e : FinExp p n, mk₁ (a e) • Ideal.Quotient.mk I₁ (finMonomial (p := p) e) := by
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [map_mul, map_mul, MvPolynomial.map_C]
          have hfm : MvPolynomial.map mk₁ (finMonomial (p := p) e) = finMonomial (p := p) e := by
            simp [finMonomial, map_prod, map_pow]
          erw [hfm, mvq_smul]

        have hrhs : Ideal.Quotient.mk I₁ (MvPolynomial.map mk₁
            ((∑ i : Fin n, g i * q i) + MvPolynomial.C (ξ₀ ^ (r + 1)) * h)) = 0 := by
          have hξ0 : mk₁ ξ₀ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [map_add, map_add, map_sum, map_sum, map_mul, map_mul, MvPolynomial.map_C,
            map_pow, hξ0, zero_pow (Nat.succ_ne_zero r), map_zero, map_zero, zero_mul, add_zero]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [map_mul, map_mul]
          have hqi0 : Ideal.Quotient.mk I₁ (MvPolynomial.map mk₁ (q i)) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
          rw [hqi0, mul_zero]
        rw [← hlhs, h1, hrhs]
      have ha0 : ∀ e, mk₁ (a e) = 0 := by
        have hzero : (fun _ : FinExp p n ↦ (0 : R₁)) = fun e ↦ mk₁ (a e) :=
          hbase.1.1 (by
            change (∑ e : FinExp p n, (0 : R₁) • Ideal.Quotient.mk I₁ (finMonomial (p := p) e)) =
              ∑ e : FinExp p n, mk₁ (a e) • Ideal.Quotient.mk I₁ (finMonomial (p := p) e)
            simp [hmod1])
        exact fun e ↦ (congrFun hzero e).symm
      have ha_dvd : ∀ e, ∃ a' : S₀, a e = ξ₀ * a' := fun e ↦
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (ha0 e))
      choose a' ha' using ha_dvd

      have hsyz : ∑ i : Fin n, MvPolynomial.map mk₁ (g i) * q₁ i = 0 := by
        have h1 := congrArg (MvPolynomial.map mk₁) heq
        have hξ0 : mk₁ ξ₀ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [map_sum, map_add, map_sum, map_mul, MvPolynomial.map_C, map_pow, hξ0,
          zero_pow (Nat.succ_ne_zero r), map_zero, zero_mul, add_zero] at h1
        have hlhs0 : ∑ e : FinExp p n, MvPolynomial.map mk₁
            (MvPolynomial.C (a e) * finMonomial (p := p) e) = 0 :=
          Finset.sum_eq_zero fun e _ ↦ by
            rw [map_mul, MvPolynomial.map_C, ha0 e, map_zero, zero_mul]
        rw [hlhs0] at h1
        simpa only [map_mul, q₁] using h1.symm
      obtain ⟨s₁, hskew₁, hdiag₁, hrep₁⟩ :=
        koszul_syzygy_of_regular n q₁ hbase.2 (fun i ↦ MvPolynomial.map mk₁ (g i)) hsyz

      have hsurj_map : Function.Surjective (MvPolynomial.map mk₁ :
          MvPolynomial (Fin n) S₀ →+* MvPolynomial (Fin n) R₁) :=
        MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
      let S_raw : Fin n → Fin n → MvPolynomial (Fin n) S₀ :=
        fun i j ↦ Classical.choose (hsurj_map (s₁ i j))
      have hS_raw (i j : Fin n) : MvPolynomial.map mk₁ (S_raw i j) = s₁ i j :=
        Classical.choose_spec (hsurj_map (s₁ i j))
      let S : Fin n → Fin n → MvPolynomial (Fin n) S₀ :=
        fun i j ↦ if i < j then S_raw i j else if j < i then -S_raw j i else 0
      have hS_skew : ∀ i j, S j i = -S i j := by
        intro i j
        dsimp only [S]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, not_lt.mpr hij.le]
        · simp
        · simp [hji, not_lt.mpr hji.le]
      have hS_map : ∀ i j, MvPolynomial.map mk₁ (S i j) = s₁ i j := by
        intro i j
        dsimp only [S]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, hS_raw]
        · simp [hdiag₁]
        · simp only [not_lt.mpr hji.le, hji, ↓reduceIte, map_neg, hS_raw]
          rw [hskew₁, neg_neg]

      have hg_div : ∀ i : Fin n, ∃ g' : MvPolynomial (Fin n) S₀,
          g i - ∑ j : Fin n, S i j * q j = MvPolynomial.C ξ₀ * g' := by
        intro i
        have h0 : MvPolynomial.map mk₁ (g i - ∑ j : Fin n, S i j * q j) = 0 := by
          rw [map_sub, map_sum]
          simp_rw [map_mul, hS_map]
          rw [← hrep₁ i, sub_self]
        let f := g i - ∑ j : Fin n, S i j * q j
        have hcoeff_div : ∀ m : Fin n →₀ ℕ, ∃ c : S₀, f.coeff m = ξ₀ * c := fun m ↦ by
          have hm : mk₁ (f.coeff m) = 0 := by
            have hcm := congrArg (fun p : MvPolynomial (Fin n) R₁ ↦ p.coeff m) h0
            rw [MvPolynomial.coeff_map] at hcm
            simpa only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] using hcm
          exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
        refine ⟨∑ m ∈ f.support, MvPolynomial.monomial m (Classical.choose (hcoeff_div m)), ?_⟩
        ext m
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_monomial]
        rw [Finset.sum_ite_eq']
        split_ifs with hm
        · exact Classical.choose_spec (hcoeff_div m)
        · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
      choose g' hg' using hg_div

      have hskew_sum : ∑ i : Fin n, (∑ j : Fin n, S i j * q j) * q i = 0 := by
        have hdouble : (∑ i : Fin n, (∑ j : Fin n, S i j * q j) * q i) =
            ∑ x : Fin n × Fin n, S x.1 x.2 * q x.2 * q x.1 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
        rw [hdouble]

        let lower : Finset (Fin n × Fin n) := Finset.univ.filter fun x ↦ x.1 < x.2
        have hsplit : ∑ x : Fin n × Fin n, S x.1 x.2 * q x.2 * q x.1 =
            ∑ x ∈ lower, (S x.1 x.2 * q x.2 * q x.1 + S x.2 x.1 * q x.1 * q x.2) := by
          let upper : Finset (Fin n × Fin n) := Finset.univ.filter fun x ↦ x.2 < x.1
          let diag : Finset (Fin n × Fin n) := Finset.univ.filter fun x ↦ x.1 = x.2
          have hunion : (Finset.univ : Finset (Fin n × Fin n)) = lower ∪ upper ∪ diag := by
            ext ⟨i, j⟩
            simp only [lower, upper, diag, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
              true_and, true_iff]
            rcases lt_trichotomy i j with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
            · exact Or.inl (Or.inr h)
          have hd1 : Disjoint lower upper := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
            lt_asymm h1 h2
          have hd2 : Disjoint (lower ∪ upper) diag := by
            rw [Finset.disjoint_union_left]
            exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_lt h1 h2,
              Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_gt h1 h2⟩
          rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
          have hdiag0 : ∑ x ∈ diag, S x.1 x.2 * q x.2 * q x.1 = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hxx : x.1 = x.2 := (Finset.mem_filter.mp hx).2
              rw [hxx]
              have h0 : S x.2 x.2 = 0 := by simp [S]
              rw [h0, zero_mul, zero_mul]
          have hupper : ∑ x ∈ upper, S x.1 x.2 * q x.2 * q x.1 =
              ∑ x ∈ lower, S x.2 x.1 * q x.1 * q x.2 :=
            Finset.sum_nbij Prod.swap
              (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
              (fun _ _ _ _ h ↦ Prod.swap_injective h)
              (fun y hy ↦ ⟨Prod.swap y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hy).2⟩, Prod.swap_swap y⟩)
              (fun _ _ ↦ rfl)
          rw [hdiag0, add_zero, hupper, Finset.sum_add_distrib]
        rw [hsplit]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [hS_skew x.1 x.2]
        ring

      have hcancel : (∑ e : FinExp p n, MvPolynomial.C (a' e) * finMonomial (p := p) e) =
          (∑ i : Fin n, g' i * q i) + MvPolynomial.C (ξ₀ ^ r) * h := by
        refine hCξ₀_reg ?_
        simp only [smul_eq_mul, mul_add, Finset.mul_sum]
        have hL : (∑ e : FinExp p n, MvPolynomial.C ξ₀ *
            (MvPolynomial.C (a' e) * finMonomial (p := p) e)) =
            ∑ e : FinExp p n, MvPolynomial.C (a e) * finMonomial (p := p) e :=
          Finset.sum_congr rfl fun e _ ↦ by rw [ha' e, map_mul, mul_assoc]
        have hR : (∑ i : Fin n, MvPolynomial.C ξ₀ * (g' i * q i)) =
            ∑ i : Fin n, g i * q i := by
          have hg_eq : ∀ i, g i = (∑ j : Fin n, S i j * q j) + MvPolynomial.C ξ₀ * g' i :=
            fun i ↦ by linear_combination hg' i
          calc ∑ i : Fin n, MvPolynomial.C ξ₀ * (g' i * q i)
              = (∑ i : Fin n, (∑ j : Fin n, S i j * q j) * q i) +
                  ∑ i : Fin n, (MvPolynomial.C ξ₀ * g' i) * q i := by
                rw [hskew_sum, zero_add]; exact Finset.sum_congr rfl fun i _ ↦ by ring
            _ = ∑ i : Fin n, g i * q i := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ by rw [hg_eq i]; ring
        rw [hL, hR, ← mul_assoc, ← map_mul, ← pow_succ', heq]
      intro e
      obtain ⟨d, hd⟩ := ih a' g' h hcancel e
      refine ⟨d, ?_⟩
      rw [ha' e, hd, pow_succ', mul_assoc]

  constructor
  ·
    intro a₁ a₂ ha
    dsimp only at ha
    have hdiff : ∑ e : FinExp p n,
        (a₁ e - a₂ e) • Ideal.Quotient.mk Ik (finMonomial (p := p) e) = 0 := by
      simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib, ha, sub_self]
    let a : FinExp p n → S₀ := fun e ↦ Classical.choose (Ideal.Quotient.mk_surjective (a₁ e - a₂ e))
    have ha_mk : ∀ e, mk_k (a e) = a₁ e - a₂ e :=
      fun e ↦ Classical.choose_spec (Ideal.Quotient.mk_surjective (a₁ e - a₂ e))
    have hmem : (∑ e : FinExp p n, MvPolynomial.C (a₁ e - a₂ e) * finMonomial (p := p) e) ∈ Ik := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      have hsum : (∑ e : FinExp p n, Ideal.Quotient.mk Ik
          (MvPolynomial.C (a₁ e - a₂ e) * finMonomial (p := p) e)) =
          ∑ e : FinExp p n, (a₁ e - a₂ e) • Ideal.Quotient.mk Ik (finMonomial (p := p) e) :=
        Finset.sum_congr rfl fun e _ ↦ by erw [map_mul, mvq_smul]
      rw [hsum]
      exact hdiff
    rw [Ideal.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨gk, hgk⟩ := hmem
    have hsurj_k : Function.Surjective (MvPolynomial.map mk_k :
        MvPolynomial (Fin n) S₀ →+* MvPolynomial (Fin n) Rk) :=
      MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
    let g : Fin n → MvPolynomial (Fin n) S₀ := fun i ↦ Classical.choose (hsurj_k (gk i))
    have hg_mk : ∀ i, MvPolynomial.map mk_k (g i) = gk i :=
      fun i ↦ Classical.choose_spec (hsurj_k (gk i))
    let diff : MvPolynomial (Fin n) S₀ :=
      (∑ e : FinExp p n, MvPolynomial.C (a e) * finMonomial (p := p) e) - ∑ i : Fin n, g i * q i
    have hdiff0 : MvPolynomial.map mk_k diff = 0 := by
      rw [map_sub, map_sum, map_sum]
      have hL : (∑ e : FinExp p n, MvPolynomial.map mk_k
          (MvPolynomial.C (a e) * finMonomial (p := p) e)) =
          ∑ e : FinExp p n, MvPolynomial.C (a₁ e - a₂ e) * finMonomial (p := p) e :=
        Finset.sum_congr rfl fun e _ ↦ by
          rw [map_mul, MvPolynomial.map_C, ha_mk e]
          congr 1; simp [finMonomial, map_prod, map_pow]
      have hR : (∑ i : Fin n, MvPolynomial.map mk_k (g i * q i)) =
          ∑ i : Fin n, gk i * MvPolynomial.map mk_k (q i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hg_mk i]
      rw [hL, hR, hgk, sub_self]
    have hdiff_div : ∀ m : Fin n →₀ ℕ, ∃ c : S₀, diff.coeff m = ξ₀ ^ k * c := fun m ↦ by
      have hm : mk_k (diff.coeff m) = 0 := by
        have hcm := congrArg (fun p : MvPolynomial (Fin n) Rk ↦ p.coeff m) hdiff0
        rw [MvPolynomial.coeff_map] at hcm
        simpa only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] using hcm
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
    let h : MvPolynomial (Fin n) S₀ :=
      ∑ m ∈ diff.support, MvPolynomial.monomial m (Classical.choose (hdiff_div m))
    have hdiff_eq : diff = MvPolynomial.C (ξ₀ ^ k) * h := by
      ext m
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      split_ifs with hm
      · exact Classical.choose_spec (hdiff_div m)
      · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
    have hlift_eq : (∑ e : FinExp p n, MvPolynomial.C (a e) * finMonomial (p := p) e) =
        (∑ i : Fin n, g i * q i) + MvPolynomial.C (ξ₀ ^ k) * h := by
      linear_combination hdiff_eq
    have hdvd := hinj_lift k a g h hlift_eq
    funext e
    have h0 : mk_k (a e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hdvd e))
    rw [ha_mk e] at h0
    exact sub_eq_zero.mp h0
  ·
    have hstep : ∀ j : ℕ, ∀ y : MvPolynomial (Fin n) Rk ⧸ Ik,
        ∃ (a : FinExp p n → Rk) (z : MvPolynomial (Fin n) Rk ⧸ Ik),
          y = (∑ e : FinExp p n, a e • Ideal.Quotient.mk Ik (finMonomial (p := p) e)) +
            (mk_k ξ₀) ^ j • z := by
      intro j
      induction j with
      | zero =>
        intro y
        exact ⟨0, y, by simp⟩
      | succ j ih =>
        intro y
        obtain ⟨a, z, hy⟩ := ih y

        obtain ⟨zf, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨z₀, hz₀⟩ := MvPolynomial.map_surjective mk_k Ideal.Quotient.mk_surjective zf
        obtain ⟨a₁, ha₁⟩ := hbase.1.2 (Ideal.Quotient.mk I₁ (MvPolynomial.map mk₁ z₀))
        change (∑ e : FinExp p n, a₁ e • Ideal.Quotient.mk I₁ (finMonomial (p := p) e)) = _ at ha₁
        let lift_a : FinExp p n → S₀ :=
          fun e ↦ Classical.choose (Ideal.Quotient.mk_surjective (a₁ e))
        have hlift_a : ∀ e, mk₁ (lift_a e) = a₁ e :=
          fun e ↦ Classical.choose_spec (Ideal.Quotient.mk_surjective (a₁ e))

        have hmod1_z : MvPolynomial.map mk₁
            (z₀ - ∑ e : FinExp p n, MvPolynomial.C (lift_a e) * finMonomial (p := p) e) ∈ I₁ := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_sum, map_sum]
          have hsum : (∑ e : FinExp p n, Ideal.Quotient.mk I₁
              (MvPolynomial.map mk₁ (MvPolynomial.C (lift_a e) * finMonomial (p := p) e))) =
              ∑ e : FinExp p n, a₁ e • Ideal.Quotient.mk I₁ (finMonomial (p := p) e) :=
            Finset.sum_congr rfl fun e _ ↦ by
              rw [map_mul, MvPolynomial.map_C, hlift_a e, map_mul]
              have hfm : MvPolynomial.map mk₁ (finMonomial (p := p) e) =
                  finMonomial (p := p) e := by
                simp [finMonomial, map_prod, map_pow]
              erw [hfm, mvq_smul]
          rw [hsum, ha₁, sub_self]
        rw [Ideal.mem_span_range_iff_exists_fun] at hmod1_z
        obtain ⟨g₁, hg₁⟩ := hmod1_z
        have hsurj₁ : Function.Surjective (MvPolynomial.map mk₁ :
            MvPolynomial (Fin n) S₀ →+* MvPolynomial (Fin n) R₁) :=
          MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
        let g₀ : Fin n → MvPolynomial (Fin n) S₀ := fun i ↦ Classical.choose (hsurj₁ (g₁ i))
        have hg₀ : ∀ i, MvPolynomial.map mk₁ (g₀ i) = g₁ i :=
          fun i ↦ Classical.choose_spec (hsurj₁ (g₁ i))
        let rem : MvPolynomial (Fin n) S₀ :=
          z₀ - (∑ e : FinExp p n, MvPolynomial.C (lift_a e) * finMonomial (p := p) e) -
            ∑ i : Fin n, g₀ i * q i
        have hrem0 : MvPolynomial.map mk₁ rem = 0 := by
          rw [map_sub, map_sum]
          have hR : (∑ i : Fin n, MvPolynomial.map mk₁ (g₀ i * q i)) =
              ∑ i : Fin n, g₁ i * q₁ i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hg₀ i]
          rw [hR, hg₁, sub_self]
        have hrem_div : ∀ m : Fin n →₀ ℕ, ∃ c : S₀, rem.coeff m = ξ₀ * c := fun m ↦ by
          have hm : mk₁ (rem.coeff m) = 0 := by
            have hcm := congrArg (fun p : MvPolynomial (Fin n) R₁ ↦ p.coeff m) hrem0
            rw [MvPolynomial.coeff_map] at hcm
            simpa only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] using hcm
          exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
        let w₀ : MvPolynomial (Fin n) S₀ :=
          ∑ m ∈ rem.support, MvPolynomial.monomial m (Classical.choose (hrem_div m))
        have hrem_eq : rem = MvPolynomial.C ξ₀ * w₀ := by
          ext m
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
          simp_rw [MvPolynomial.coeff_monomial]
          rw [Finset.sum_ite_eq']
          split_ifs with hm
          · exact Classical.choose_spec (hrem_div m)
          · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
        have hz_eq : Ideal.Quotient.mk Ik zf =
            (∑ e : FinExp p n, mk_k (lift_a e) • Ideal.Quotient.mk Ik (finMonomial (p := p) e)) +
            mk_k ξ₀ • Ideal.Quotient.mk Ik (MvPolynomial.map mk_k w₀) := by
          rw [← hz₀]
          have hz₀_eq : z₀ =
              (∑ e : FinExp p n, MvPolynomial.C (lift_a e) * finMonomial (p := p) e) +
              (∑ i : Fin n, g₀ i * q i) + MvPolynomial.C ξ₀ * w₀ := by
            linear_combination hrem_eq
          rw [hz₀_eq, map_add, map_add, map_add, map_add, map_sum, map_sum, map_sum, map_sum,
            map_mul, map_mul, MvPolynomial.map_C]
          have hI0 : ∑ i : Fin n, Ideal.Quotient.mk Ik (MvPolynomial.map mk_k (g₀ i * q i)) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [map_mul, map_mul]
              have hqi0 : Ideal.Quotient.mk Ik (MvPolynomial.map mk_k (q i)) = 0 :=
                Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
              rw [hqi0, mul_zero]
          have hsum_eq : (∑ e : FinExp p n, Ideal.Quotient.mk Ik
              (MvPolynomial.map mk_k (MvPolynomial.C (lift_a e) * finMonomial (p := p) e))) =
              ∑ e : FinExp p n, mk_k (lift_a e) • Ideal.Quotient.mk Ik (finMonomial (p := p) e) :=
            Finset.sum_congr rfl fun e _ ↦ by
              rw [map_mul, MvPolynomial.map_C, map_mul]
              have hfm : MvPolynomial.map mk_k (finMonomial (p := p) e) =
                  finMonomial (p := p) e := by
                simp [finMonomial, map_prod, map_pow]
              erw [hfm, mvq_smul]
          erw [hI0, add_zero, hsum_eq, mvq_smul]

        refine ⟨fun e ↦ a e + (mk_k ξ₀) ^ j * mk_k (lift_a e),
          Ideal.Quotient.mk Ik (MvPolynomial.map mk_k w₀), ?_⟩
        rw [hy, hz_eq, smul_add, Finset.smul_sum, ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [add_smul, mul_smul]
        · rw [smul_smul, ← pow_succ]
    intro y
    obtain ⟨a, z, hy⟩ := hstep k y
    refine ⟨a, ?_⟩
    have h0 : (mk_k ξ₀) ^ k = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hy, h0, zero_smul, add_zero]

abbrev InfExp (p : ℕ) := { e : ℕ →₀ ℕ // ∀ i : ℕ, e i < p }

noncomputable def infMonomial {R : Type*} [CommRing R] (e : InfExp p) : MvPolynomial ℕ R :=
  MvPolynomial.monomial e.1 1

noncomputable abbrev PrismStage {S₀ : Type u} [CommRing S₀] (ξ gLift : WittVector p S₀) (k : ℕ) :
    Type u :=
  MvPolynomial ℕ (S₀ ⧸ Ideal.span {(ξ.coeff 0) ^ k}) ⧸
    Ideal.span (Set.range fun n : ℕ ↦
      MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {(ξ.coeff 0) ^ k}))
        (prismEqModP (p := p) ξ gLift n))

noncomputable def prismStageBasisMap {S₀ : Type u} [CommRing S₀]
    (ξ gLift : WittVector p S₀) (k : ℕ) :
    (InfExp p →₀ (S₀ ⧸ Ideal.span {(ξ.coeff 0) ^ k})) →ₗ[S₀ ⧸ Ideal.span {(ξ.coeff 0) ^ k}]
      PrismStage (p := p) ξ gLift k :=
  Finsupp.linearCombination (S₀ ⧸ Ideal.span {(ξ.coeff 0) ^ k}) fun e : InfExp p ↦
    Ideal.Quotient.mk _ (infMonomial (p := p) e)

@[simp]
lemma prismStageBasisMap_single {S₀ : Type u} [CommRing S₀]
    (ξ gLift : WittVector p S₀) (k : ℕ) (e : InfExp p)
    (r : S₀ ⧸ Ideal.span {(ξ.coeff 0) ^ k}) :
    prismStageBasisMap (p := p) ξ gLift k (Finsupp.single e r) =
      r • Ideal.Quotient.mk _ (infMonomial (p := p) e) :=
  Finsupp.linearCombination_single _ _ _

lemma prismStageBasisMap_bijective {S₀ : Type u} [CommRing S₀] [CharP S₀ p]
    {ξ : WittVector p S₀} (hξ : ξ.IsDistinguished) (hξ₀ : IsSMulRegular S₀ (ξ.coeff 0))
    (gLift : WittVector p S₀) (k : ℕ) :
    Function.Bijective (prismStageBasisMap (p := p) ξ gLift k) := by
  let ξ₀ : S₀ := ξ.coeff 0
  let Rk := S₀ ⧸ Ideal.span {ξ₀ ^ k}
  let mk_k : S₀ →+* Rk := Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k})
  let Ik : Ideal (MvPolynomial ℕ Rk) :=
    Ideal.span (Set.range fun n : ℕ ↦ MvPolynomial.map mk_k (prismEqModP (p := p) ξ gLift n))
  have hu1 : IsUnit (ξ.coeff 1) := WittVector.isDistinguished_iff.mp hξ
  obtain ⟨u1, hu1_eq⟩ := hu1

  have hdec := fun n ↦ prismEqModP_decomp (p := p) ξ gLift n
  choose Cm Bm hCm hBm hE_eq using hdec

  let trunc (m : ℕ) : MvPolynomial ℕ S₀ →+* MvPolynomial (Fin (m + 1)) S₀ :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun j ↦
      if h : j < m + 1 then MvPolynomial.X ⟨j, h⟩ else 0
  let emb (m : ℕ) : MvPolynomial (Fin (m + 1)) S₀ →+* MvPolynomial ℕ S₀ :=
    (MvPolynomial.rename (Fin.val : Fin (m + 1) → ℕ)).toRingHom
  let truncK (m : ℕ) : MvPolynomial ℕ Rk →+* MvPolynomial (Fin (m + 1)) Rk :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun j ↦
      if h : j < m + 1 then MvPolynomial.X ⟨j, h⟩ else 0
  let embK (m : ℕ) : MvPolynomial (Fin (m + 1)) Rk →+* MvPolynomial ℕ Rk :=
    (MvPolynomial.rename (Fin.val : Fin (m + 1) → ℕ)).toRingHom
  have hemb_trunc_id : ∀ {R : Type u} [CommRing R] (m : ℕ) (f : MvPolynomial ℕ R),
      f.vars ⊆ Finset.range (m + 1) →
      MvPolynomial.rename (Fin.val : Fin (m + 1) → ℕ)
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun j ↦ if h : j < m + 1 then
            (MvPolynomial.X ⟨j, h⟩ : MvPolynomial (Fin (m + 1)) R) else 0)
          f) = f := by
    intro R _ m f hf
    rw [f.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.eval₂Hom_C,
      MvPolynomial.rename_C]
    congr 1
    rw [Finsupp.prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjm : j < m + 1 := Finset.mem_range.mp
      (hf ((MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨d, hd, hj⟩))
    rw [map_pow, map_pow, MvPolynomial.eval₂Hom_X']
    simp only [hjm, ↓reduceDIte, MvPolynomial.rename_X]
  have htrunc_emb_id : ∀ {R : Type u} [CommRing R] (m : ℕ) (f : MvPolynomial (Fin (m + 1)) R),
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun j ↦ if h : j < m + 1 then
          (MvPolynomial.X ⟨j, h⟩ : MvPolynomial (Fin (m + 1)) R) else 0)
        (MvPolynomial.rename (Fin.val : Fin (m + 1) → ℕ) f) = f := by
    intro R _ m f
    let comp : MvPolynomial (Fin (m + 1)) R →+* MvPolynomial (Fin (m + 1)) R :=
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun j ↦ if h : j < m + 1 then MvPolynomial.X ⟨j, h⟩ else 0)).comp
        (MvPolynomial.rename (Fin.val : Fin (m + 1) → ℕ)).toRingHom
    have hcomp : comp = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.rename _ (MvPolynomial.C r)) =
          MvPolynomial.C r
        rw [MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]
      · intro i
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.rename _ (MvPolynomial.X i)) =
          MvPolynomial.X i
        rw [MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']
        simp only [i.isLt, ↓reduceDIte]
    exact RingHom.congr_fun hcomp f
  have htrunc_map : ∀ (m : ℕ) (f : MvPolynomial ℕ S₀),
      truncK m (MvPolynomial.map mk_k f) = MvPolynomial.map mk_k (trunc m f) := by
    intro m f
    let lhs := (truncK m).comp (MvPolynomial.map mk_k)
    let rhs := (MvPolynomial.map mk_k).comp (trunc m)
    have heq : lhs = rhs := by
      apply MvPolynomial.ringHom_ext
      · intro s
        change truncK m (MvPolynomial.map mk_k (MvPolynomial.C s)) =
          MvPolynomial.map mk_k (trunc m (MvPolynomial.C s))
        simp [truncK, trunc]
      · intro j
        change truncK m (MvPolynomial.map mk_k (MvPolynomial.X j)) =
          MvPolynomial.map mk_k (trunc m (MvPolynomial.X j))
        dsimp only [truncK, trunc]
        rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        split_ifs <;> simp
    exact RingHom.congr_fun heq f
  have hemb_map : ∀ (m : ℕ) (f : MvPolynomial (Fin (m + 1)) S₀),
      embK m (MvPolynomial.map mk_k f) = MvPolynomial.map mk_k (emb m f) := by
    intro m f
    let lhs := (embK m).comp (MvPolynomial.map mk_k)
    let rhs := (MvPolynomial.map mk_k).comp (emb m)
    have heq : lhs = rhs := by
      apply MvPolynomial.ringHom_ext
      · intro s
        change embK m (MvPolynomial.map mk_k (MvPolynomial.C s)) =
          MvPolynomial.map mk_k (emb m (MvPolynomial.C s))
        simp [embK, emb]
      · intro i
        change embK m (MvPolynomial.map mk_k (MvPolynomial.X i)) =
          MvPolynomial.map mk_k (emb m (MvPolynomial.X i))
        simp [embK, emb]
    exact RingHom.congr_fun heq f

  have hqm_props : ∀ (m : ℕ), k ≤ m →
      let qm : Fin (m + 1) → MvPolynomial (Fin (m + 1)) S₀ :=
        fun i ↦ trunc m (prismEqModP (p := p) ξ gLift i.val)
      (∀ i : Fin (m + 1), ∃ (u : S₀ˣ) (c b : MvPolynomial (Fin (m + 1)) S₀),
        (∀ j ∈ c.vars, j < i) ∧
        qm i = MvPolynomial.C (u : S₀) * MvPolynomial.X i ^ p + c + MvPolynomial.C ξ₀ * b) ∧
      (∀ i : Fin (m + 1), embK m (MvPolynomial.map mk_k (qm i)) =
        MvPolynomial.map mk_k (prismEqModP (p := p) ξ gLift i.val)) := by
    intro m hkm
    dsimp only
    constructor
    · intro i
      refine ⟨u1 ^ (p ^ i.val), trunc m (Cm i.val),
        trunc m (MvPolynomial.C (ξ₀ ^ (p ^ (i.val + 1) - 1)) * MvPolynomial.X (i.val + 1) +
          Bm i.val), ?_, ?_⟩
      · intro j hj
        have hsub : (trunc m (Cm i.val)).vars ⊆ (Cm i.val).vars.biUnion
            (fun l ↦ (if h : l < m + 1 then
              (MvPolynomial.X ⟨l, h⟩ : MvPolynomial (Fin (m + 1)) S₀) else 0).vars) := by
          nth_rw 1 [(Cm i.val).as_sum]
          rw [map_sum]
          refine (MvPolynomial.vars_sum_subset _ _).trans ?_
          rw [Finset.biUnion_subset]
          intro d hd
          dsimp only [trunc]
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C]
          refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp) ?_)
          rw [Finsupp.prod, map_prod]
          intro x hx
          obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_prod _ hx)
          rw [map_pow, MvPolynomial.eval₂Hom_X'] at hxl
          exact Finset.mem_biUnion.mpr
            ⟨l, (MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨d, hd, hl⟩,
              MvPolynomial.vars_pow _ _ hxl⟩
        obtain ⟨l, hlC, hjl⟩ := Finset.mem_biUnion.mp (hsub hj)
        have hli : l < i.val := Finset.mem_range.mp (hCm i.val hlC)
        have hlm : l < m + 1 := hli.trans i.isLt
        simp only [hlm, ↓reduceDIte] at hjl
        have hjeq := vars_X_mem_eq hjl
        subst hjeq
        exact hli
      · have hpos : 1 ≤ p ^ (i.val + 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
        have hpow : ξ₀ ^ (p ^ (i.val + 1)) = ξ₀ * ξ₀ ^ (p ^ (i.val + 1) - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        rw [hE_eq i.val, hpow]
        dsimp only [trunc]
        simp only [map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          i.isLt, ↓reduceDIte, Units.val_pow_eq_pow_val, hu1_eq]
        ring
    · intro i
      rw [hemb_map, hE_eq i.val]
      have hC_id : emb m (trunc m (Cm i.val)) = Cm i.val :=
        hemb_trunc_id m (Cm i.val) ((hCm i.val).trans (Finset.range_mono (by omega)))
      have hB_id : emb m (trunc m (Bm i.val)) = Bm i.val :=
        hemb_trunc_id m (Bm i.val) ((hBm i.val).trans (Finset.range_mono (by omega)))
      simp only [map_add, map_mul, map_pow]
      rw [hC_id, hB_id]
      dsimp only [emb, trunc]
      simp only [MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_C, MvPolynomial.rename_X, i.isLt, ↓reduceDIte]
      by_cases hi : i.val + 1 < m + 1
      · simp only [hi, ↓reduceDIte, MvPolynomial.rename_X, MvPolynomial.map_X]
      · have him : i.val = m := by omega
        have hk_le : k ≤ p ^ (i.val + 1) := Nat.le_of_lt <| by
          have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
          calc k ≤ m := hkm
            _ < m + 1 := Nat.lt_succ_self m
            _ < 2 ^ (m + 1) := Nat.lt_two_pow_self
            _ ≤ p ^ (m + 1) := Nat.pow_le_pow_left hp2 (m + 1)
            _ = p ^ (i.val + 1) := by rw [him]
        have hξ_zero : mk_k (ξ.coeff 0 ^ (p ^ (i.val + 1))) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          exact pow_dvd_pow ξ₀ hk_le
        have hCξ_zero : (MvPolynomial.C (mk_k (ξ.coeff 0)) ^ (p ^ (i.val + 1)) :
            MvPolynomial ℕ Rk) = 0 := by
          rw [← map_pow, ← map_pow, hξ_zero, map_zero]
        simp only [hi, ↓reduceDIte, map_zero, mul_zero, hCξ_zero, zero_mul]

  let liftExp (m : ℕ) (e : FinExp p (m + 1)) : InfExp p :=
    ⟨(Finsupp.equivFunOnFinite.symm (fun i ↦ (e i : ℕ))).embDomain
      ⟨Fin.val, Fin.val_injective⟩, fun j ↦ by
      by_cases hj : j < m + 1
      · have h1 : (Finsupp.embDomain ⟨Fin.val, Fin.val_injective⟩
            (Finsupp.equivFunOnFinite.symm (fun i ↦ (e i : ℕ)))) j = (e ⟨j, hj⟩ : ℕ) :=
          Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ ⟨j, hj⟩
        rw [h1]
        exact (e ⟨j, hj⟩).isLt
      · have hnot : j ∉ Set.range (Fin.val : Fin (m + 1) → ℕ) := by
          rintro ⟨a, rfl⟩; exact hj a.isLt
        rw [Finsupp.embDomain_of_notMem_range _ _ _ hnot]
        exact (Fact.out : p.Prime).pos⟩
  have hemb_finMonomial : ∀ (m : ℕ) (e : FinExp p (m + 1)),
      embK m (finMonomial (p := p) e) = infMonomial (p := p) (liftExp m e) := by
    intro m e
    dsimp only [embK]
    rw [finMonomial, infMonomial, MvPolynomial.monomial_eq, map_one, one_mul, map_prod]
    simp_rw [map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
    rw [Finsupp.prod_embDomain]
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    rfl
  constructor
  ·
    intro c₁ c₂ hc
    have hdiff : prismStageBasisMap (p := p) ξ gLift k (c₁ - c₂) = 0 := by
      rw [map_sub, hc, sub_self]
    let c := c₁ - c₂
    have hmem : (∑ e ∈ c.support, MvPolynomial.C (c e) * infMonomial (p := p) e) ∈ Ik := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      have hsum : (∑ e ∈ c.support, Ideal.Quotient.mk Ik
          (MvPolynomial.C (c e) * infMonomial (p := p) e)) =
          prismStageBasisMap (p := p) ξ gLift k c := by
        rw [prismStageBasisMap, Finsupp.linearCombination_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        erw [map_mul, mvq_smul]

      rw [hsum]
      exact hdiff
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨g, hg⟩ := hmem

    let sVars : Finset ℕ :=
      c.support.biUnion (fun e ↦ e.1.support) ∪
      g.support.biUnion (fun n ↦ (g n).vars ∪ Finset.range (n + 2))
    let m : ℕ := max k (sVars.sup id)
    have hkm : k ≤ m := le_max_left _ _
    have hlt_m : ∀ j ∈ sVars, j < m + 1 := fun j hj ↦
      Nat.lt_succ_of_le ((Finset.le_sup (f := id) hj).trans (le_max_right _ _))
    have hqm := hqm_props m hkm
    let qm : Fin (m + 1) → MvPolynomial (Fin (m + 1)) S₀ :=
      fun i ↦ trunc m (prismEqModP (p := p) ξ gLift i.val)
    let Ikm : Ideal (MvPolynomial (Fin (m + 1)) Rk) :=
      Ideal.span (Set.range fun i ↦ MvPolynomial.map mk_k (qm i))
    have hbi_m := nilpotent_basis_bijective (p := p) hξ₀ (m + 1) qm hqm.1 k

    let a : FinExp p (m + 1) → Rk := fun e ↦ c (liftExp m e)

    have htrunc_hg : truncK m (∑ n ∈ g.support, g n •
        MvPolynomial.map mk_k (prismEqModP (p := p) ξ gLift n)) =
        truncK m (∑ e ∈ c.support, MvPolynomial.C (c e) * infMonomial (p := p) e) :=
      congrArg (truncK m) hg
    have hrhs_mem : truncK m (∑ e ∈ c.support, MvPolynomial.C (c e) * infMonomial (p := p) e) ∈
        Ikm := by
      rw [← htrunc_hg, map_sum]
      refine Ideal.sum_mem Ikm fun n hn ↦ ?_
      have hnm : n < m + 1 := hlt_m n (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_union_right _
          (Finset.mem_range.mpr (by omega))⟩))
      rw [smul_eq_mul, map_mul, htrunc_map]
      exact Ideal.mul_mem_left Ikm _ (Ideal.subset_span ⟨⟨n, hnm⟩, rfl⟩)
    have hlhs_eq : truncK m (∑ e ∈ c.support, MvPolynomial.C (c e) * infMonomial (p := p) e) =
        ∑ e : FinExp p (m + 1), MvPolynomial.C (a e) * finMonomial (p := p) e := by
      rw [map_sum]

      have hsupp : ∀ e ∈ c.support, ∃ e' : FinExp p (m + 1), liftExp m e' = e := by
        intro e he
        refine ⟨fun i ↦ ⟨e.1 i.val, e.2 i.val⟩, Subtype.ext (Finsupp.ext fun j ↦ ?_)⟩
        by_cases hj : j < m + 1
        · exact Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ ⟨j, hj⟩
        · have hnot : j ∉ Set.range (Fin.val : Fin (m + 1) → ℕ) := by
            rintro ⟨i, rfl⟩; exact hj i.isLt
          rw [Finsupp.embDomain_of_notMem_range _ _ _ hnot]
          by_contra hne
          exact hj (hlt_m j (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨e, he, Finsupp.mem_support_iff.mpr (Ne.symm hne)⟩)))
      have hinj_liftExp : Function.Injective (liftExp m) := by
        intro e₁ e₂ h12
        funext i
        have hi := congrArg (fun x : InfExp p ↦ x.1 i.val) h12
        have h1 : (liftExp m e₁).1 i.val = (e₁ i : ℕ) :=
          Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ i
        have h2 : (liftExp m e₂).1 i.val = (e₂ i : ℕ) :=
          Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ i
        rw [h1, h2] at hi
        exact Fin.ext hi
      rw [← Finset.sum_subset (Finset.subset_univ (c.support.preimage (liftExp m)
        (hinj_liftExp.injOn))) fun e' _ he' ↦ ?_]
      · refine Finset.sum_nbij' (fun e ↦ fun i ↦ ⟨e.1 i.val, e.2 i.val⟩) (liftExp m)
          (fun e he ↦ by
            rw [Finset.mem_preimage]
            obtain ⟨e', he'⟩ := hsupp e he
            have : (fun i : Fin (m + 1) ↦ (⟨e.1 i.val, e.2 i.val⟩ : Fin p)) = e' := by
              funext i; rw [← he']
              exact Fin.ext (Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ i)
            rw [this, he']; exact he)
          (fun e' he' ↦ Finset.mem_preimage.mp he')
          (fun e he ↦ by
            obtain ⟨e', he'⟩ := hsupp e he
            have : (fun i : Fin (m + 1) ↦ (⟨e.1 i.val, e.2 i.val⟩ : Fin p)) = e' := by
              funext i; rw [← he']
              exact Fin.ext (Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ i)
            rw [this, he'])
          (fun e' _ ↦ by
            funext i
            exact Fin.ext (Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ i))
          (fun e he ↦ ?_)
        obtain ⟨e', he'⟩ := hsupp e he
        have he'_eq : (fun i : Fin (m + 1) ↦ (⟨e.1 i.val, e.2 i.val⟩ : Fin p)) = e' := by
          funext i; rw [← he']
          exact Fin.ext (Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ i)
        have hte : truncK m (embK m (finMonomial (p := p) e')) = finMonomial (p := p) e' := by
          dsimp only [truncK, embK]
          rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          exact htrunc_emb_id m (finMonomial (p := p) e')
        rw [he'_eq, ← he', map_mul, MvPolynomial.eval₂Hom_C, ← hemb_finMonomial, hte]
      · simp only [Finset.mem_preimage, Finsupp.mem_support_iff, not_not] at he'
        simp [a, he']
    rw [hlhs_eq] at hrhs_mem
    have ha_sum0 : (∑ e : FinExp p (m + 1), a e •
        Ideal.Quotient.mk Ikm (finMonomial (p := p) e)) = 0 := by
      have hq0 := Ideal.Quotient.eq_zero_iff_mem.mpr hrhs_mem
      rw [map_sum] at hq0
      have heq_s : (∑ e : FinExp p (m + 1), Ideal.Quotient.mk Ikm
          (MvPolynomial.C (a e) * finMonomial (p := p) e)) =
          ∑ e : FinExp p (m + 1), a e • Ideal.Quotient.mk Ikm (finMonomial (p := p) e) :=
        Finset.sum_congr rfl fun e _ ↦ by erw [map_mul, mvq_smul]
      rw [← heq_s]
      exact hq0
    have ha0 : a = 0 := hbi_m.1 (by dsimp only; rw [ha_sum0]; simp)
    apply sub_eq_zero.mp
    ext e
    change c e = 0
    by_cases he : e ∈ c.support
    · obtain ⟨e', he'⟩ : ∃ e' : FinExp p (m + 1), liftExp m e' = e := by
        refine ⟨fun i ↦ ⟨e.1 i.val, e.2 i.val⟩, Subtype.ext (Finsupp.ext fun j ↦ ?_)⟩
        by_cases hj : j < m + 1
        · exact Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ ⟨j, hj⟩
        · have hnot : j ∉ Set.range (Fin.val : Fin (m + 1) → ℕ) := by
            rintro ⟨i, rfl⟩; exact hj i.isLt
          rw [Finsupp.embDomain_of_notMem_range _ _ _ hnot]
          by_contra hne
          exact hj (hlt_m j (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨e, he, Finsupp.mem_support_iff.mpr (Ne.symm hne)⟩)))
      rw [← he']
      exact congrFun ha0 e'
    · exact Finsupp.notMem_support_iff.mp he
  ·
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    let m : ℕ := max k (f.vars.sup id)
    have hkm : k ≤ m := le_max_left _ _
    have hf_vars : f.vars ⊆ Finset.range (m + 1) := fun j hj ↦
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hj).trans (le_max_right _ _)))
    have hqm := hqm_props m hkm
    let qm : Fin (m + 1) → MvPolynomial (Fin (m + 1)) S₀ :=
      fun i ↦ trunc m (prismEqModP (p := p) ξ gLift i.val)
    let Ikm : Ideal (MvPolynomial (Fin (m + 1)) Rk) :=
      Ideal.span (Set.range fun i ↦ MvPolynomial.map mk_k (qm i))
    have hbi_m := nilpotent_basis_bijective (p := p) hξ₀ (m + 1) qm hqm.1 k
    obtain ⟨a, ha⟩ := hbi_m.2 (Ideal.Quotient.mk Ikm (truncK m f))
    dsimp only at ha

    let c : InfExp p →₀ Rk :=
      ∑ e : FinExp p (m + 1), Finsupp.single (liftExp m e) (a e)
    refine ⟨c, ?_⟩

    have hmap : Ideal.Quotient.mk Ik (embK m (truncK m f)) =
        ∑ e : FinExp p (m + 1), a e • Ideal.Quotient.mk Ik (embK m (finMonomial (p := p) e)) := by
      have hdiff : (∑ e : FinExp p (m + 1), MvPolynomial.C (a e) * finMonomial (p := p) e) -
          truncK m f ∈ Ikm := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
        have : (∑ e : FinExp p (m + 1), Ideal.Quotient.mk Ikm
            (MvPolynomial.C (a e) * finMonomial (p := p) e)) =
            ∑ e : FinExp p (m + 1), a e • Ideal.Quotient.mk Ikm (finMonomial (p := p) e) :=
          Finset.sum_congr rfl fun e _ ↦ by erw [map_mul, mvq_smul]
        rw [this, ha, sub_self]
      have hdiff_Ik : embK m ((∑ e : FinExp p (m + 1),
          MvPolynomial.C (a e) * finMonomial (p := p) e) - truncK m f) ∈ Ik := by
        refine Submodule.span_induction (p := fun x _ ↦ embK m x ∈ Ik)
          ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [map_add]; exact Ik.add_mem hx hy)
          (fun x y _ hy ↦ by rw [smul_eq_mul, map_mul]; exact Ik.mul_mem_left _ hy) hdiff
        rintro _ ⟨i, rfl⟩
        rw [hqm.2 i]
        exact Ideal.subset_span ⟨i.val, rfl⟩
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hdiff_Ik
      rw [map_sub, map_sub, map_sum, map_sum] at h0
      have hsum : (∑ e : FinExp p (m + 1), Ideal.Quotient.mk Ik
          (embK m (MvPolynomial.C (a e) * finMonomial (p := p) e))) =
          ∑ e : FinExp p (m + 1), a e • Ideal.Quotient.mk Ik (embK m (finMonomial (p := p) e)) :=
        Finset.sum_congr rfl fun e _ ↦ by
          dsimp only [embK]
          erw [map_mul, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.rename_C, mvq_smul]

      rw [hsum, sub_eq_zero] at h0
      exact h0.symm
    have hemb_id : embK m (truncK m f) = f := by
      dsimp only [embK, truncK]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact hemb_trunc_id m f hf_vars
    rw [hemb_id] at hmap
    rw [hmap]
    simp only [c, map_sum, prismStageBasisMap, Finsupp.linearCombination_single, hemb_finMonomial]
    rfl

end NilpotentBasis

end DirectSummand
end

section
-- PrismLimit
open Ideal MvPolynomial
open scoped TensorProduct

universe u

namespace DirectSummand

section PrismLimitAndPerfection

variable {p : ℕ} [Fact p.Prime] {S₀ : Type u} [CommRing S₀]

noncomputable def prismStageStep (ξ gLift : WittVector p S₀) (k : ℕ) :
    PrismStage (p := p) ξ gLift (k + 1) →+* PrismStage (p := p) ξ gLift k :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk _).comp
      (MvPolynomial.map (Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (ξ.coeff 0) (Nat.le_succ k))))))
    fun f hf ↦ by
      refine Submodule.span_induction (p := fun x _ ↦
          Ideal.Quotient.mk _ (MvPolynomial.map (Ideal.Quotient.factor
            (Ideal.span_singleton_le_span_singleton.mpr
              (pow_dvd_pow (ξ.coeff 0) (Nat.le_succ k)))) x) = 0)
        ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, add_zero])
        (fun a b _ hb ↦ by rw [smul_eq_mul, map_mul, map_mul, hb, mul_zero]) hf
      rintro _ ⟨n, rfl⟩
      rw [MvPolynomial.map_map, Ideal.Quotient.factor_comp_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨n, rfl⟩)

noncomputable def prismLimitSubring (ξ gLift : WittVector p S₀) :
    Subring (∀ k : ℕ, PrismStage (p := p) ξ gLift k) where
  carrier := { x | ∀ k : ℕ, prismStageStep (p := p) ξ gLift k (x (k + 1)) = x k }
  zero_mem' := fun k ↦ by simp
  one_mem' := fun k ↦ by simp
  add_mem' := fun hx hy k ↦ by simp [hx k, hy k]
  neg_mem' := fun hx k ↦ by simp [hx k]
  mul_mem' := fun hx hy k ↦ by simp [hx k, hy k]

noncomputable def mvPolyToPrismLimit (ξ gLift : WittVector p S₀) :
    MvPolynomial ℕ S₀ →+* prismLimitSubring (p := p) ξ gLift where
  toFun f := ⟨fun k ↦ Ideal.Quotient.mk _ (MvPolynomial.map
      (Ideal.Quotient.mk (Ideal.span {(ξ.coeff 0) ^ k})) f), fun k ↦ by
    change Ideal.Quotient.mk _ (MvPolynomial.map (Ideal.Quotient.factor _)
      (MvPolynomial.map (Ideal.Quotient.mk _) f)) = _
    rw [MvPolynomial.map_map, Ideal.Quotient.factor_comp_mk]⟩
  map_one' := Subtype.ext (funext fun _ ↦ by simp)
  map_mul' f g := Subtype.ext (funext fun _ ↦ by simp)
  map_zero' := Subtype.ext (funext fun _ ↦ by simp)
  map_add' f g := Subtype.ext (funext fun _ ↦ by simp)

@[simp]
lemma mvPolyToPrismLimit_prismEqModP (ξ gLift : WittVector p S₀) (n : ℕ) :
    mvPolyToPrismLimit (p := p) ξ gLift (prismEqModP (p := p) ξ gLift n) = 0 := by
  refine Subtype.ext (funext fun k ↦ ?_)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨n, rfl⟩)

noncomputable def baseToPrismLimit (ξ gLift : WittVector p S₀) :
    S₀ →+* prismLimitSubring (p := p) ξ gLift :=
  (mvPolyToPrismLimit (p := p) ξ gLift).comp MvPolynomial.C

@[simp]
lemma mvPolyToPrismLimit_C (ξ gLift : WittVector p S₀) (s : S₀) :
    mvPolyToPrismLimit (p := p) ξ gLift (MvPolynomial.C s) =
      baseToPrismLimit (p := p) ξ gLift s := rfl

noncomputable def prismLimitProj (ξ gLift : WittVector p S₀) (k : ℕ) :
    prismLimitSubring (p := p) ξ gLift →+* PrismStage (p := p) ξ gLift k :=
  (Pi.evalRingHom (fun k ↦ PrismStage (p := p) ξ gLift k) k).comp
    (prismLimitSubring (p := p) ξ gLift).subtype

lemma prismStageStep_basisMap (ξ gLift : WittVector p S₀) (k : ℕ)
    (c : InfExp p →₀ (S₀ ⧸ Ideal.span {(ξ.coeff 0) ^ (k + 1)})) :
    prismStageStep (p := p) ξ gLift k (prismStageBasisMap (p := p) ξ gLift (k + 1) c) =
      prismStageBasisMap (p := p) ξ gLift k
        (c.mapRange (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
          (pow_dvd_pow (ξ.coeff 0) (Nat.le_succ k)))) (map_zero _)) := by
  let f := Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
    (pow_dvd_pow (ξ.coeff 0) (Nat.le_succ k)))
  change prismStageStep (p := p) ξ gLift k (Finsupp.linearCombination _ _ c) =
    Finsupp.linearCombination _ _ (c.mapRange f (map_zero f))
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (fun i ↦ zero_smul _ (Ideal.Quotient.mk _ (infMonomial i))),
    Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  erw [mvq_smul, mvq_smul, map_mul]
  congr 1
  · change prismStageStep (p := p) ξ gLift k (Ideal.Quotient.mk _ (MvPolynomial.C (c e))) =
      Ideal.Quotient.mk _ (MvPolynomial.C (f (c e)))
    simp [prismStageStep, f]
  · change prismStageStep (p := p) ξ gLift k (Ideal.Quotient.mk _ (MvPolynomial.monomial e.1 1)) =
      Ideal.Quotient.mk _ (MvPolynomial.monomial e.1 1)
    simp [prismStageStep, MvPolynomial.map_monomial]

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 320000 in
set_option synthInstance.maxSize 1024 in
lemma prismLimit_regular_and_quotient [CharP S₀ p] {ξ : WittVector p S₀}
    (hξ : ξ.IsDistinguished) (hξ₀ : IsSMulRegular S₀ (ξ.coeff 0)) (gLift : WittVector p S₀) :
    IsSMulRegular (prismLimitSubring (p := p) ξ gLift)
      (baseToPrismLimit (p := p) ξ gLift (ξ.coeff 0)) ∧
    (∀ k : ℕ, Function.Surjective (prismLimitProj (p := p) ξ gLift k) ∧
      RingHom.ker (prismLimitProj (p := p) ξ gLift k) =
        Ideal.span {baseToPrismLimit (p := p) ξ gLift (ξ.coeff 0) ^ k}) := by
  let ξ₀ : S₀ := ξ.coeff 0
  let B := prismLimitSubring (p := p) ξ gLift
  let φ_e (k : ℕ) := LinearEquiv.ofBijective (prismStageBasisMap (p := p) ξ gLift k)
    (prismStageBasisMap_bijective (p := p) hξ hξ₀ gLift k)
  let fac {m n : ℕ} (h : m ≤ n) :
      (S₀ ⧸ Ideal.span {ξ₀ ^ n}) →+* (S₀ ⧸ Ideal.span {ξ₀ ^ m}) :=
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow ξ₀ h))

  have hcompat (k : ℕ) (x : B) :
      ((φ_e (k + 1)).symm (x.1 (k + 1))).mapRange (fac (Nat.le_succ k)) (map_zero _) =
        (φ_e k).symm (x.1 k) := by
    apply (φ_e k).injective
    rw [LinearEquiv.apply_symm_apply]
    change prismStageBasisMap (p := p) ξ gLift k _ = x.1 k
    rw [← prismStageStep_basisMap]
    exact (congrArg (prismStageStep (p := p) ξ gLift k)
      ((φ_e (k + 1)).apply_symm_apply (x.1 (k + 1)))).trans (x.2 k)

  have hcompat_le : ∀ {m n : ℕ} (h : m ≤ n) (x : B),
      ((φ_e n).symm (x.1 n)).mapRange (fac h) (map_zero _) = (φ_e m).symm (x.1 m) := by
    intro m n h x
    induction h with
    | refl =>
      ext e
      simp only [Finsupp.mapRange_apply]
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (((φ_e m).symm (x.1 m)) e)
      rw [← hs]; rfl
    | @step n hmn ih =>
      rw [← ih, ← hcompat n x]
      ext e
      simp only [Finsupp.mapRange_apply]
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (((φ_e (n + 1)).symm (x.1 (n + 1))) e)
      rw [← hs]; rfl

  have hsmul_coord (k n : ℕ) (x : B) :
      (φ_e n).symm ((baseToPrismLimit (p := p) ξ gLift ξ₀ ^ k * x).1 n) =
        (Ideal.Quotient.mk (Ideal.span {ξ₀ ^ n}) (ξ₀ ^ k)) • (φ_e n).symm (x.1 n) := by
    apply (φ_e n).injective
    erw [LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply,
      mvq_smul]
    change ((baseToPrismLimit (p := p) ξ gLift ξ₀).1 n) ^ k * x.1 n = _
    congr 1
    dsimp only [baseToPrismLimit, mvPolyToPrismLimit]
    simp only [RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      MvPolynomial.map_C]
    rw [← map_pow, ← map_pow, ← map_pow]

  constructor
  ·
    intro x y hxy
    have hdiff : baseToPrismLimit (p := p) ξ gLift ξ₀ * (x - y) = 0 := by
      exact (mul_sub (baseToPrismLimit (p := p) ξ gLift ξ₀) x y).trans
        (sub_eq_zero.mpr hxy)
    suffices h0 : x - y = 0 from sub_eq_zero.mp h0
    refine Subtype.ext (funext fun k ↦ ?_)
    have h1 := hsmul_coord 1 (k + 1) (x - y)
    rw [pow_one, pow_one, hdiff, ZeroMemClass.coe_zero, Pi.zero_apply, map_zero] at h1
    have hcoord0 : ∀ e : InfExp p,
        fac (Nat.le_succ k) (((φ_e (k + 1)).symm ((x - y).1 (k + 1))) e) = 0 := by
      intro e
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (((φ_e (k + 1)).symm ((x - y).1 (k + 1))) e)
      have he := congrArg (fun f : InfExp p →₀ _ ↦ f e) h1.symm
      rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply, ← hs] at he
      change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ (k + 1)}) ξ₀ *
        Ideal.Quotient.mk (Ideal.span {ξ₀ ^ (k + 1)}) s = 0 at he
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at he
      obtain ⟨t, ht⟩ := he
      have hdvd : ξ₀ ^ k ∣ s :=
        ⟨t, hξ₀ (by simpa only [smul_eq_mul, pow_succ', mul_assoc] using ht)⟩
      rw [← hs]
      change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k}) s = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    have hzero : (φ_e k).symm ((x - y).1 k) = 0 := by
      rw [← hcompat k (x - y)]
      ext e
      rw [Finsupp.mapRange_apply, hcoord0 e, Finsupp.coe_zero, Pi.zero_apply]
    exact (φ_e k).symm.injective (by simpa using hzero)
  ·
    intro k
    constructor
    · intro y
      let c := (φ_e k).symm y
      let lift_c : InfExp p →₀ S₀ :=
        Finsupp.onFinset c.support
          (fun e ↦ if e ∈ c.support then
            Classical.choose (Ideal.Quotient.mk_surjective (c e)) else 0)
          (fun e he ↦ by by_contra h; simp [h] at he)
      have hlift_mk : ∀ e, Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k}) (lift_c e) = c e := by
        intro e
        dsimp only [lift_c]
        rw [Finsupp.onFinset_apply]
        split_ifs with he
        · exact Classical.choose_spec (Ideal.Quotient.mk_surjective (c e))
        · rw [map_zero, (Finsupp.notMem_support_iff.mp he).symm]
      let x : B :=
        ⟨fun n ↦ prismStageBasisMap (p := p) ξ gLift n
            (lift_c.mapRange (Ideal.Quotient.mk (Ideal.span {ξ₀ ^ n})) (map_zero _)),
          fun n ↦ by
            rw [prismStageStep_basisMap]
            congr 1
            ext e
            simp only [Finsupp.mapRange_apply]
            rfl⟩
      refine ⟨x, ?_⟩
      change prismStageBasisMap (p := p) ξ gLift k _ = y
      have hce : lift_c.mapRange (Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k})) (map_zero _) = c := by
        ext e; simp [hlift_mk e]
      rw [hce]
      exact (φ_e k).apply_symm_apply y
    · apply le_antisymm
      · intro x hx
        rw [RingHom.mem_ker] at hx

        have hdiv : ∀ (n : ℕ) (e : InfExp p), ∃ s : S₀,
            Ideal.Quotient.mk (Ideal.span {ξ₀ ^ (n + k)}) (ξ₀ ^ k * s) =
              ((φ_e (n + k)).symm (x.1 (n + k))) e := by
          intro n e
          obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (((φ_e (n + k)).symm (x.1 (n + k))) e)
          have h0 : fac (Nat.le_add_left k n) (((φ_e (n + k)).symm (x.1 (n + k))) e) = 0 := by
            have hc := congrArg (fun f : InfExp p →₀ _ ↦ f e) (hcompat_le (Nat.le_add_left k n) x)
            rw [Finsupp.mapRange_apply] at hc
            rw [hc, show x.1 k = 0 from hx, map_zero, Finsupp.coe_zero, Pi.zero_apply]
          rw [← ht] at h0
          change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k}) t = 0 at h0
          obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
          exact ⟨s, by rw [← hs, ht]⟩

        let d (n : ℕ) : InfExp p →₀ (S₀ ⧸ Ideal.span {ξ₀ ^ n}) :=
          Finsupp.onFinset ((φ_e (n + k)).symm (x.1 (n + k))).support
            (fun e ↦ if e ∈ ((φ_e (n + k)).symm (x.1 (n + k))).support then
              Ideal.Quotient.mk (Ideal.span {ξ₀ ^ n}) (Classical.choose (hdiv n e)) else 0)
            (fun e he ↦ by by_contra h; simp [h] at he)
        have hd_spec (n : ℕ) (e : InfExp p) :
            ∃ s : S₀, Ideal.Quotient.mk (Ideal.span {ξ₀ ^ n}) s = d n e ∧
              Ideal.Quotient.mk (Ideal.span {ξ₀ ^ (n + k)}) (ξ₀ ^ k * s) =
                ((φ_e (n + k)).symm (x.1 (n + k))) e := by
          dsimp only [d]
          rw [Finsupp.onFinset_apply]
          split_ifs with he
          · exact ⟨Classical.choose (hdiv n e), rfl, Classical.choose_spec (hdiv n e)⟩
          · exact ⟨0, map_zero _,
              by rw [mul_zero, map_zero, (Finsupp.notMem_support_iff.mp he).symm]⟩

        have hd_compat (n : ℕ) :
            (d (n + 1)).mapRange (fac (Nat.le_succ n)) (map_zero _) = d n := by
          ext e
          rw [Finsupp.mapRange_apply]
          obtain ⟨s₁, hs₁_d, hs₁_x⟩ := hd_spec (n + 1) e
          obtain ⟨s₀, hs₀_d, hs₀_x⟩ := hd_spec n e
          rw [← hs₁_d, ← hs₀_d]
          change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ n}) s₁ =
            Ideal.Quotient.mk (Ideal.span {ξ₀ ^ n}) s₀
          have hstep := congrArg (fun f : InfExp p →₀ _ ↦ f e)
            (hcompat_le (show n + k ≤ (n + 1) + k by omega) x)
          rw [Finsupp.mapRange_apply, ← hs₁_x, ← hs₀_x] at hstep
          change Ideal.Quotient.mk (Ideal.span {ξ₀ ^ (n + k)}) (ξ₀ ^ k * s₁) =
            Ideal.Quotient.mk (Ideal.span {ξ₀ ^ (n + k)}) (ξ₀ ^ k * s₀) at hstep
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
            Ideal.mem_span_singleton] at hstep ⊢
          obtain ⟨t, ht⟩ := hstep
          refine ⟨t, ?_⟩
          have hpow : ξ₀ ^ (n + k) = ξ₀ ^ k * ξ₀ ^ n := by rw [add_comm, pow_add]
          rw [hpow, mul_assoc, ← mul_sub] at ht
          exact hξ₀.pow k (by simpa only [smul_eq_mul] using ht)
        let y : B := ⟨fun n ↦ prismStageBasisMap (p := p) ξ gLift n (d n), fun n ↦ by
          rw [prismStageStep_basisMap, hd_compat n]⟩
        rw [Ideal.mem_span_singleton]
        refine ⟨y, ?_⟩
        refine Subtype.ext (funext fun n ↦ ?_)
        apply (φ_e n).symm.injective
        rw [hsmul_coord k n y]
        ext e
        rw [Finsupp.smul_apply, smul_eq_mul]
        have hyd : (φ_e n).symm (y.1 n) = d n := (φ_e n).symm_apply_apply (d n)
        rw [hyd]
        obtain ⟨s, hs_d, hs_x⟩ := hd_spec n e
        rw [← hs_d, ← map_mul]
        have hstep := congrArg (fun f : InfExp p →₀ _ ↦ f e)
          (hcompat_le (Nat.le_add_right n k) x)
        rw [Finsupp.mapRange_apply, ← hs_x] at hstep
        exact hstep.symm
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow]
        dsimp only [prismLimitProj, baseToPrismLimit, mvPolyToPrismLimit]
        simp only [RingHom.comp_apply, Subring.coe_subtype, Pi.evalRingHom_apply,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, MvPolynomial.map_C]
        rw [← map_pow, ← map_pow, ← map_pow]
        have h0 : Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k}) (ξ₀ ^ k) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [h0, map_zero, map_zero]

end PrismLimitAndPerfection
end DirectSummand
end

section
-- Monic
open Ideal MvPolynomial
open scoped nonZeroDivisors

universe u

namespace DirectSummand

section MonicSplitting

variable {p : ℕ} [Fact p.Prime]

lemma faithfullyFlat_of_ringEquiv {R R' S S' : Type u} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] [Algebra R S] [Algebra R' S']
    (eR : R ≃+* R') (eS : S ≃+* S')
    (hcomm : ∀ r : R, eS (algebraMap R S r) = algebraMap R' S' (eR r))
    (hff : Module.FaithfullyFlat R S) :
    Module.FaithfullyFlat R' S' := by
  let _ : Algebra R S' := (eS.toRingHom.comp (algebraMap R S)).toAlgebra
  have hflat_R : Module.Flat R S' := by
    let eLin : S ≃ₗ[R] S' :=
      { eS with
        map_smul' := fun r s ↦ by
          rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
          exact map_mul eS _ _ }
    exact Module.Flat.of_linearEquiv eLin.symm
  have hflat_R' : Module.Flat R' S' := by
    refine Module.Flat.of_forall_isTrivialRelation fun {l} r x hrx ↦ ?_
    have hrx' : ∑ i : Fin l, (eR.symm (r i)) • x i = 0 := by
      have hsmul : ∀ i, (eR.symm (r i)) • x i = r i • x i := fun i ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]
        congr 1
        change eS (algebraMap R S (eR.symm (r i))) = algebraMap R' S' (r i)
        rw [hcomm, eR.apply_symm_apply]
      simpa only [hsmul] using hrx
    obtain ⟨m, a, z, hxz, hraz⟩ := (Module.Flat.iff_forall_isTrivialRelation.mp hflat_R) hrx'
    refine ⟨m, fun i j ↦ eR (a i j), z, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hxz i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def]
      congr 1
      change eS (algebraMap R S (a i j)) = algebraMap R' S' (eR (a i j))
      exact hcomm (a i j)
    · apply eR.symm.injective
      rw [map_sum, map_zero]
      simpa only [map_mul, eR.symm_apply_apply] using hraz j
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal R' S').mpr
    ⟨hflat_R', fun I' hI' hI'T ↦ ?_⟩
  let I : Ideal R := I'.map eR.symm.toRingHom
  have hI_ne : I ≠ ⊤ := fun htop ↦ hI' <| by
    rw [Ideal.eq_top_iff_one] at htop ⊢
    obtain ⟨x, hxI', hx1⟩ := (Ideal.mem_map_iff_of_surjective _ eR.symm.surjective).mp htop
    have hx1' : x = 1 := eR.symm.injective (hx1.trans (map_one eR.symm).symm)
    rwa [← hx1']
  have h1' : (1 : S') ∈ I' • (⊤ : Submodule R' S') := by rw [hI'T]; trivial
  have h1S : (1 : S) ∈ I • (⊤ : Submodule R S) := by
    have hmap : eS.symm 1 ∈ I • (⊤ : Submodule R S) := by
      refine Submodule.smul_induction_on (p := fun z ↦ eS.symm z ∈ I • (⊤ : Submodule R S))
        h1' (fun r' hr' z _ ↦ ?_)
        (fun z₁ z₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      have hcomm_symm : eS.symm (algebraMap R' S' r') = algebraMap R S (eR.symm r') := by
        apply eS.injective
        rw [eS.apply_symm_apply, hcomm, eR.apply_symm_apply]
      rw [Algebra.smul_def r' z, map_mul, hcomm_symm, ← Algebra.smul_def (eR.symm r') (eS.symm z)]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr') trivial
    simpa only [map_one] using hmap
  have hIT : I • (⊤ : Submodule R S) = ⊤ := by
    rw [eq_top_iff]
    intro s _
    have hmul : ∀ w ∈ I • (⊤ : Submodule R S), s * w ∈ I • (⊤ : Submodule R S) := by
      intro w hw
      refine Submodule.smul_induction_on hw (fun r hr u _ ↦ ?_)
        (fun w₁ w₂ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      rw [Algebra.smul_def r u, mul_left_comm, ← Algebra.smul_def r (s * u)]
      exact Submodule.smul_mem_smul hr trivial
    simpa only [mul_one] using hmul 1 h1S
  exact ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R S).mp hff).2 I hI_ne hIT

lemma faithfullyFlat_of_free_nonempty {R S : Type u} {ι : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Nonempty ι] (e : (ι →₀ R) ≃ₗ[R] S) :
    Module.FaithfullyFlat R S := by
  have hfree : Module.Free R S := Module.Free.of_equiv e
  have hflat : Module.Flat R S := inferInstance
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal R S).mpr ⟨hflat, fun I hI hIT ↦ ?_⟩
  have hcoord : ∀ c ∈ I • (⊤ : Submodule R (ι →₀ R)), ∀ i : ι, c i ∈ I := by
    intro c hc
    refine Submodule.smul_induction_on hc (fun r hr z _ i ↦ ?_)
      (fun c₁ c₂ h₁ h₂ i ↦ I.add_mem (h₁ i) (h₂ i))
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact I.mul_mem_right _ hr
  have hfree_top : I • (⊤ : Submodule R (ι →₀ R)) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    have hec : e c ∈ I • (⊤ : Submodule R S) := by rw [hIT]; trivial
    have hmap : e.symm (e c) ∈ I • (⊤ : Submodule R (ι →₀ R)) :=
      Submodule.smul_induction_on
        (p := fun y ↦ e.symm y ∈ I • (⊤ : Submodule R (ι →₀ R))) hec
        (fun r hr z _ ↦ by rw [map_smul]; exact Submodule.smul_mem_smul hr trivial)
        (fun z₁ z₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
    simpa only [LinearEquiv.symm_apply_apply] using hmap
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have h1I : (1 : R) ∈ I := by
    have hs : Finsupp.single i0 (1 : R) ∈ I • (⊤ : Submodule R (ι →₀ R)) := by
      rw [hfree_top]; trivial
    simpa only [Finsupp.single_eq_same] using hcoord _ hs i0
  exact hI ((Ideal.eq_top_iff_one I).mpr h1I)
private lemma monic_prism_quotient_props {S₀ B_T P1 : Type u} [CommRing S₀] [CharP S₀ p]
    [CommRing B_T] [CommRing P1] {ξ₀ : S₀}
    (hR₀_nt : Nontrivial (S₀ ⧸ Ideal.span {ξ₀}))
    (ι_0 : S₀ →+* B_T) (π1 : B_T →+* P1)
    (hsurj : Function.Surjective π1) (hker : RingHom.ker π1 = Ideal.span {ι_0 ξ₀})
    (hBT_reg : IsSMulRegular B_T (ι_0 ξ₀)) (h_BT : B_T) (c1 : P1)
    (hproj1_h : π1 h_BT = c1) (hc1_reg : IsSMulRegular P1 c1)
    [Algebra (S₀ ⧸ Ideal.span {ξ₀}) (P1 ⧸ Ideal.span {c1})]
    (hcomm : ∀ s : S₀,
      Ideal.Quotient.mk (Ideal.span {c1}) (π1 (ι_0 s)) =
        algebraMap (S₀ ⧸ Ideal.span {ξ₀}) (P1 ⧸ Ideal.span {c1})
          (Ideal.Quotient.mk (Ideal.span {ξ₀}) s))
    (hff_P1c1 : Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀}) (P1 ⧸ Ideal.span {c1})) :
    let B := B_T ⧸ Ideal.span {h_BT}
    let _ : Algebra S₀ B := ((Ideal.Quotient.mk (Ideal.span {h_BT})).comp ι_0).toAlgebra
    Nontrivial B ∧ CharP B p ∧ IsSMulRegular B (algebraMap S₀ B ξ₀) ∧
      Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀})
        (B ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ B)) := by
  dsimp only
  let B := B_T ⧸ Ideal.span {h_BT}
  let mkB : B_T →+* B := Ideal.Quotient.mk (Ideal.span {h_BT})
  let ι_B : S₀ →+* B := mkB.comp ι_0
  let _ : Algebra S₀ B := ι_B.toAlgebra
  have hB_reg : IsSMulRegular B (algebraMap S₀ B ξ₀) := by
    intro x₁ x₂ hx
    obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
    obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    have hdiff : ι_0 ξ₀ * (b₁ - b₂) ∈ Ideal.span {h_BT} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_sub, sub_eq_zero]
      exact hx
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hdiff
    have hpc : π1 c = 0 := by
      apply hc1_reg
      change c1 * π1 c = c1 * 0
      rw [mul_zero, ← hproj1_h, ← map_mul, ← hc, map_mul]
      have h0 : π1 (ι_0 ξ₀) = 0 :=
        RingHom.mem_ker.mp (hker ▸ Ideal.subset_span rfl)
      rw [h0, zero_mul]
    have hc_mem : c ∈ Ideal.span {ι_0 ξ₀} := hker ▸ (RingHom.mem_ker.mpr hpc)
    obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton.mp hc_mem
    have hb_eq : b₁ - b₂ = h_BT * c' := by
      apply hBT_reg
      change ι_0 ξ₀ * (b₁ - b₂) = ι_0 ξ₀ * (h_BT * c')
      rw [hc]; ring
    apply Ideal.Quotient.eq.mpr
    rw [hb_eq]
    exact Ideal.mul_mem_right c' _ (Ideal.subset_span rfl)
  let IξB : Ideal B := (Ideal.span {ξ₀}).map (algebraMap S₀ B)
  have hIξB_eq : IξB = Ideal.span {ι_B ξ₀} := by
    change (Ideal.span {ξ₀}).map ι_B = Ideal.span {ι_B ξ₀}
    rw [Ideal.map_span, Set.image_singleton]
  let qBP : B ⧸ IξB →+* P1 ⧸ Ideal.span {c1} :=
    Ideal.Quotient.lift IξB
      (Ideal.Quotient.lift (Ideal.span {h_BT})
        ((Ideal.Quotient.mk (Ideal.span {c1})).comp π1)
        fun b hb ↦ by
          obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.mp hb
          rw [RingHom.comp_apply, map_mul, hproj1_h, map_mul,
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl : c1 ∈ Ideal.span {c1}),
            zero_mul])
      fun y hy ↦ by
        rw [hIξB_eq] at hy
        obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hy
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        change Ideal.Quotient.mk (Ideal.span {c1}) (π1 (ι_0 ξ₀ * b)) = 0
        have hπ0 : π1 (ι_0 ξ₀) = 0 := RingHom.mem_ker.mp (hker.symm ▸ Ideal.subset_span rfl)
        rw [map_mul, hπ0, zero_mul, map_zero]
  let eBT1 : (B_T ⧸ Ideal.span {ι_0 ξ₀}) ≃+* P1 :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  let toBmod : B_T ⧸ Ideal.span {ι_0 ξ₀} →+* B ⧸ IξB :=
    Ideal.Quotient.lift (Ideal.span {ι_0 ξ₀}) ((Ideal.Quotient.mk IξB).comp mkB)
      fun b hb ↦ by
        obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.mp hb
        rw [RingHom.comp_apply, map_mul, map_mul]
        change Ideal.Quotient.mk IξB (ι_B ξ₀) * _ = 0
        have hmem : ι_B ξ₀ ∈ IξB := hIξB_eq ▸ Ideal.subset_span rfl
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, zero_mul]
  let qPB : P1 ⧸ Ideal.span {c1} →+* B ⧸ IξB :=
    Ideal.Quotient.lift (Ideal.span {c1}) (toBmod.comp eBT1.symm.toRingHom) fun y hy ↦ by
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hy
      rw [RingHom.comp_apply, map_mul, map_mul]
      have hc1_pre : eBT1.symm c1 = Ideal.Quotient.mk (Ideal.span {ι_0 ξ₀}) h_BT := by
        apply eBT1.injective
        rw [eBT1.apply_symm_apply]
        simp only [eBT1, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
          RingHom.quotientKerEquivOfSurjective_apply_mk, hproj1_h]
      change toBmod (eBT1.symm c1) * _ = 0
      rw [hc1_pre]
      change Ideal.Quotient.mk IξB (mkB h_BT) * _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl :
        h_BT ∈ Ideal.span {h_BT}), map_zero, zero_mul]
  let eBP : (B ⧸ IξB) ≃+* (P1 ⧸ Ideal.span {c1}) :=
    RingEquiv.ofRingHom qBP qPB
      (Ideal.Quotient.ringHom_ext (RingHom.ext fun y ↦ by
        obtain ⟨b, rfl⟩ := hsurj y
        have hpre : eBT1.symm (π1 b) = Ideal.Quotient.mk (Ideal.span {ι_0 ξ₀}) b := by
          apply eBT1.injective
          rw [eBT1.apply_symm_apply]
          simp only [eBT1, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
            RingHom.quotientKerEquivOfSurjective_apply_mk]
        change qBP (toBmod (eBT1.symm (π1 b))) = _
        rw [hpre]; rfl))
      (Ideal.Quotient.ringHom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun b ↦ by
        change toBmod (eBT1.symm (π1 b)) = _
        have hpre : eBT1.symm (π1 b) = Ideal.Quotient.mk (Ideal.span {ι_0 ξ₀}) b := by
          apply eBT1.injective
          rw [eBT1.apply_symm_apply]
          simp only [eBT1, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
            RingHom.quotientKerEquivOfSurjective_apply_mk]
        rw [hpre]; rfl)))
  have hB_ff1 : Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀}) (B ⧸ IξB) := by
    refine faithfullyFlat_of_ringEquiv (RingEquiv.refl (S₀ ⧸ Ideal.span {ξ₀})) eBP.symm
      (fun r ↦ ?_) hff_P1c1
    apply eBP.injective
    rw [eBP.apply_symm_apply]
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    have h2 : algebraMap (S₀ ⧸ Ideal.span {ξ₀}) (B ⧸ IξB)
        (Ideal.Quotient.mk (Ideal.span {ξ₀}) s) = Ideal.Quotient.mk IξB (ι_B s) := by
      rw [← Ideal.Quotient.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply S₀ (S₀ ⧸ Ideal.span {ξ₀}),
        IsScalarTower.algebraMap_apply S₀ B, Ideal.Quotient.algebraMap_eq]
      rfl
    rw [RingEquiv.refl_apply, h2]
    exact (hcomm s).symm
  have hB_nt : Nontrivial B := by
    have hq_nt : Nontrivial (B ⧸ IξB) := by
      rcases subsingleton_or_nontrivial (B ⧸ IξB) with hs | hnt
      · exfalso
        have hne := ((Module.FaithfullyFlat.iff_flat_and_proper_ideal
          (S₀ ⧸ Ideal.span {ξ₀}) (B ⧸ IξB)).mp hB_ff1).2 ⊥ bot_ne_top
        exact hne (Subsingleton.elim _ _)
      · exact hnt
    obtain ⟨a, b, hab⟩ := exists_pair_ne (B ⧸ IξB)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨⟨x, y, fun hxy ↦ hab (by rw [hxy])⟩⟩
  have hB_charP : CharP B p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
      (by rw [← map_natCast ι_B, CharP.cast_eq_zero S₀ p, map_zero])
  exact ⟨hB_nt, hB_charP, hB_reg, hB_ff1⟩

private lemma faithfullyFlat_free_quot_monic {R₀ R1 P1 : Type u} {ι : Type*} [Nonempty ι]
    [CommRing R₀] [CommRing R1] [CommRing P1] [Algebra R1 P1]
    (eST1 : R1 ≃+* Polynomial R₀) (φ1 : (ι →₀ R1) ≃ₗ[R1] P1)
    {f1 : R1} {F₀ : Polynomial R₀} (heST1_f1 : eST1 f1 = F₀)
    (hF₀_monic : F₀.Monic) (hd : 1 ≤ F₀.natDegree) :
    let c1 : P1 := algebraMap R1 P1 f1
    let _ : Algebra R₀ (P1 ⧸ Ideal.span {c1}) :=
      (((Ideal.Quotient.mk (Ideal.span {c1})).comp (algebraMap R1 P1)).comp
        (eST1.symm.toRingHom.comp Polynomial.C)).toAlgebra
    IsSMulRegular P1 c1 ∧ Module.FaithfullyFlat R₀ (P1 ⧸ Ideal.span {c1}) := by
  dsimp only
  let c1 : P1 := algebraMap R1 P1 f1
  let _ : Algebra R₀ (P1 ⧸ Ideal.span {c1}) :=
    (((Ideal.Quotient.mk (Ideal.span {c1})).comp (algebraMap R1 P1)).comp
      (eST1.symm.toRingHom.comp Polynomial.C)).toAlgebra
  have hf1_reg : IsSMulRegular R1 f1 := by
    have hF₀_reg : IsSMulRegular (Polynomial R₀) F₀ := hF₀_monic.isRegular.left
    intro r₁ r₂ hr
    apply eST1.injective
    apply hF₀_reg
    have h1 := congrArg eST1 hr
    simpa only [smul_eq_mul, map_mul, heST1_f1] using h1
  have hc1_reg : IsSMulRegular P1 c1 := by
    intro y₁ y₂ hy
    have hsmul : ∀ y : P1, c1 * y = f1 • y := fun y ↦ by rw [Algebra.smul_def]
    have hy' : f1 • y₁ = f1 • y₂ := by
      simpa only [smul_eq_mul, hsmul] using hy
    apply φ1.symm.injective
    ext e
    apply hf1_reg
    have he := congrArg (fun z : ι →₀ R1 ↦ z e) (by
      rw [← map_smul φ1.symm, ← map_smul φ1.symm, hy'] :
      f1 • φ1.symm y₁ = f1 • φ1.symm y₂)
    simpa only [Finsupp.smul_apply] using he
  let qAd : R1 →+* AdjoinRoot F₀ := (AdjoinRoot.mk F₀).comp eST1.toRingHom
  have hqAd_f1 : qAd f1 = 0 := by
    change AdjoinRoot.mk F₀ (eST1 f1) = 0
    rw [heST1_f1, AdjoinRoot.mk_self]
  have hqAd_C : ∀ r₀ : R₀,
      qAd (eST1.symm (Polynomial.C r₀)) = algebraMap R₀ (AdjoinRoot F₀) r₀ := fun r₀ ↦ by
    change AdjoinRoot.mk F₀ (eST1 (eST1.symm (Polynomial.C r₀))) = _
    rw [eST1.apply_symm_apply]; rfl
  let toFree : (P1 ⧸ Ideal.span {c1}) →ₗ[R₀] (ι →₀ AdjoinRoot F₀) :=
    { toFun := Quotient.lift (fun y : P1 ↦ (φ1.symm y).mapRange qAd (map_zero qAd))
        fun y₁ y₂ hrel ↦ by
          have hmem : y₁ - y₂ ∈ Ideal.span {c1} :=
            (Submodule.quotientRel_def (Ideal.span {c1})).mp hrel
          obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hmem
          have hdiff : y₁ - y₂ = f1 • z := by rw [hz, Algebra.smul_def]
          ext e
          rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply, ← sub_eq_zero, ← map_sub,
            ← Finsupp.sub_apply, ← map_sub φ1.symm, hdiff, map_smul, Finsupp.smul_apply,
            smul_eq_mul, map_mul, hqAd_f1, zero_mul]
      map_add' := fun x₁ x₂ ↦ by
        obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
        obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
        change (φ1.symm (y₁ + y₂)).mapRange qAd (map_zero qAd) =
          (φ1.symm y₁).mapRange qAd (map_zero qAd) + (φ1.symm y₂).mapRange qAd (map_zero qAd)
        rw [map_add, Finsupp.mapRange_add (map_add qAd)]
      map_smul' := fun r₀ x ↦ by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hsmul : r₀ • Ideal.Quotient.mk (Ideal.span {c1}) y =
            Ideal.Quotient.mk (Ideal.span {c1}) (eST1.symm (Polynomial.C r₀) • y) := by
          rw [Algebra.smul_def, Algebra.smul_def]
          exact (map_mul (Ideal.Quotient.mk (Ideal.span {c1})) _ _).symm
        rw [hsmul]
        change (φ1.symm (eST1.symm (Polynomial.C r₀) • y)).mapRange qAd (map_zero qAd) =
          r₀ • (φ1.symm y).mapRange qAd (map_zero qAd)
        rw [map_smul]
        ext e
        rw [Finsupp.mapRange_apply, Finsupp.smul_apply, Finsupp.smul_apply,
          Finsupp.mapRange_apply, smul_eq_mul, map_mul, hqAd_C, Algebra.smul_def] }
  let singleMap (e : ι) : AdjoinRoot F₀ →ₗ[R₀] (P1 ⧸ Ideal.span {c1}) :=
    { toFun := Quotient.lift
        (fun g : Polynomial R₀ ↦ Ideal.Quotient.mk (Ideal.span {c1})
          (φ1 (Finsupp.single e (eST1.symm g))))
        fun g₁ g₂ hrel ↦ by
          have hmem : g₁ - g₂ ∈ Ideal.span {F₀} :=
            (Submodule.quotientRel_def (Ideal.span {F₀})).mp hrel
          obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
          apply Ideal.Quotient.eq.mpr
          rw [← map_sub, ← Finsupp.single_sub, ← map_sub, hq, map_mul]
          have hF₀_pre : eST1.symm F₀ = f1 := by
            apply eST1.injective; rw [eST1.apply_symm_apply, heST1_f1]
          rw [hF₀_pre, show Finsupp.single e (f1 * eST1.symm q) =
            f1 • Finsupp.single e (eST1.symm q) by ext i; simp [smul_eq_mul], map_smul,
            Algebra.smul_def]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      map_add' := fun a₁ a₂ ↦ by
        obtain ⟨g₁, rfl⟩ := (show Function.Surjective (AdjoinRoot.mk F₀) from
          Ideal.Quotient.mk_surjective) a₁
        obtain ⟨g₂, rfl⟩ := (show Function.Surjective (AdjoinRoot.mk F₀) from
          Ideal.Quotient.mk_surjective) a₂
        change Ideal.Quotient.mk (Ideal.span {c1})
          (φ1 (Finsupp.single e (eST1.symm (g₁ + g₂)))) =
          Ideal.Quotient.mk (Ideal.span {c1}) (φ1 (Finsupp.single e (eST1.symm g₁))) +
            Ideal.Quotient.mk (Ideal.span {c1}) (φ1 (Finsupp.single e (eST1.symm g₂)))
        rw [map_add, Finsupp.single_add, map_add, map_add]
      map_smul' := fun r₀ a ↦ by
        obtain ⟨g, rfl⟩ := (show Function.Surjective (AdjoinRoot.mk F₀) from
          Ideal.Quotient.mk_surjective) a
        have hsmul : r₀ • AdjoinRoot.mk F₀ g = AdjoinRoot.mk F₀ (Polynomial.C r₀ * g) := by
          rw [Algebra.smul_def, map_mul]; rfl
        rw [hsmul]
        change Ideal.Quotient.mk (Ideal.span {c1})
          (φ1 (Finsupp.single e (eST1.symm (Polynomial.C r₀ * g)))) =
          r₀ • Ideal.Quotient.mk (Ideal.span {c1}) (φ1 (Finsupp.single e (eST1.symm g)))
        rw [map_mul, show Finsupp.single e (eST1.symm (Polynomial.C r₀) * eST1.symm g) =
          eST1.symm (Polynomial.C r₀) • Finsupp.single e (eST1.symm g) by
            ext i; simp [smul_eq_mul],
          map_smul, Algebra.smul_def, map_mul, Algebra.smul_def]
        rfl }
  let fromFree : (ι →₀ AdjoinRoot F₀) →ₗ[R₀] (P1 ⧸ Ideal.span {c1}) :=
    Finsupp.lsum R₀ singleMap
  let eP1Free : (P1 ⧸ Ideal.span {c1}) ≃ₗ[R₀] (ι →₀ AdjoinRoot F₀) :=
    { toFun := toFree
      invFun := fromFree
      map_add' := toFree.map_add'
      map_smul' := toFree.map_smul'
      left_inv := fun x ↦ by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        set c : ι →₀ R1 := φ1.symm y
        have hy : y = φ1 c := (φ1.apply_symm_apply y).symm
        rw [hy]
        change fromFree ((φ1.symm (φ1 c)).mapRange qAd (map_zero qAd)) =
          Ideal.Quotient.mk (Ideal.span {c1}) (φ1 c)
        rw [LinearEquiv.symm_apply_apply]
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add c₁ c₂ h₁ h₂ =>
          rw [Finsupp.mapRange_add (map_add qAd), map_add, map_add, map_add, h₁, h₂]
        | single e r =>
          rw [Finsupp.mapRange_single, Finsupp.lsum_single]
          change Ideal.Quotient.mk (Ideal.span {c1})
            (φ1 (Finsupp.single e (eST1.symm (eST1 r)))) = _
          rw [eST1.symm_apply_apply]
      right_inv := fun c ↦ by
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add c₁ c₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
        | single e a =>
          obtain ⟨g, rfl⟩ := (show Function.Surjective (AdjoinRoot.mk F₀) from
            Ideal.Quotient.mk_surjective) a
          rw [Finsupp.lsum_single]
          change (φ1.symm (φ1 (Finsupp.single e (eST1.symm g)))).mapRange qAd (map_zero qAd) = _
          rw [LinearEquiv.symm_apply_apply, Finsupp.mapRange_single]
          congr 1
          change AdjoinRoot.mk F₀ (eST1 (eST1.symm g)) = AdjoinRoot.mk F₀ g
          rw [eST1.apply_symm_apply] }
  let pb := AdjoinRoot.powerBasis' hF₀_monic
  let eP1Total : (ι × Fin F₀.natDegree →₀ R₀) ≃ₗ[R₀] (P1 ⧸ Ideal.span {c1}) :=
    (Finsupp.curryLinearEquiv R₀).trans
      ((Finsupp.mapRange.linearEquiv pb.basis.repr.symm).trans eP1Free.symm)
  have : Nonempty (ι × Fin F₀.natDegree) :=
    ⟨⟨Classical.arbitrary ι, ⟨0, hd⟩⟩⟩
  exact ⟨hc1_reg, faithfullyFlat_of_free_nonempty eP1Total⟩

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 320000 in
set_option synthInstance.maxSize 1024 in
private lemma monic_prism_base {S₀ : Type u} [CommRing S₀] [CharP S₀ p]
    {ξ : WittVector p S₀} (hξ_dist : ξ.IsDistinguished)
    (hξ₀_reg : IsSMulRegular S₀ (ξ.coeff 0))
    (hR₀_nt : Nontrivial (S₀ ⧸ Ideal.span {ξ.coeff 0}))
    {Ftilde : Polynomial (WittVector p S₀)} (hFtilde_monic : Ftilde.Monic)
    (hd : 1 ≤ Ftilde.natDegree) :
    let S_T := Polynomial S₀
    let ξ_T : WittVector p S_T := WittVector.map Polynomial.C ξ
    let g_T : WittVector p S_T :=
      Polynomial.eval₂ (WittVector.map Polynomial.C)
        (WittVector.teichmuller p Polynomial.X) Ftilde
    let Fbar : S_T := Ftilde.map (WittVector.constantCoeff (p := p) (R := S₀))
    ∃ (B : Type u) (_ : CommRing B) (_ : Nontrivial B) (_ : CharP B p) (_ : Algebra S₀ B)
      (ι_ST_B : S_T →+* B) (π_B : MvPolynomial ℕ S_T →+* B),
      IsSMulRegular B (algebraMap S₀ B (ξ.coeff 0)) ∧
      Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ.coeff 0})
        (B ⧸ (Ideal.span {ξ.coeff 0}).map (algebraMap S₀ B)) ∧
      ι_ST_B.comp Polynomial.C = algebraMap S₀ B ∧
      (∀ f : S_T, π_B (MvPolynomial.C f) = ι_ST_B f) ∧
      π_B (MvPolynomial.C Fbar + MvPolynomial.C (ξ_T.coeff 0) * MvPolynomial.X 0) = 0 ∧
      (∀ k : ℕ, π_B (prismEqModP (p := p) ξ_T g_T k) = 0) := by
  intro S_T ξ_T g_T Fbar
  let ξ₀ : S₀ := ξ.coeff 0
  let R₀ := S₀ ⧸ Ideal.span {ξ₀}
  have hS₀_nt : Nontrivial S₀ := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne R₀
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨⟨x, y, fun hxy ↦ hab (by rw [hxy])⟩⟩
  let d : ℕ := Ftilde.natDegree
  have hξ_T_coeff0 : ξ_T.coeff 0 = Polynomial.C ξ₀ := WittVector.map_coeff Polynomial.C ξ 0
  have hξ_T_dist : ξ_T.IsDistinguished := by
    rw [WittVector.isDistinguished_iff, WittVector.map_coeff]
    exact (WittVector.isDistinguished_iff.mp hξ_dist).map Polynomial.C
  have hξ_T_reg : IsSMulRegular S_T (ξ_T.coeff 0) := by
    intro q₁ q₂ hq
    dsimp only at hq
    rw [smul_eq_mul, smul_eq_mul, hξ_T_coeff0] at hq
    ext i
    apply hξ₀_reg
    have hi := congrArg (fun q : Polynomial S₀ ↦ q.coeff i) hq
    change (Polynomial.C ξ₀ * q₁).coeff i = (Polynomial.C ξ₀ * q₂).coeff i at hi
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hi
    exact hi
  let F₀ : Polynomial R₀ := Fbar.map (Ideal.Quotient.mk (Ideal.span {ξ₀}))
  have hFbar_monic : Fbar.Monic := hFtilde_monic.map _
  have hF₀_monic : F₀.Monic := hFbar_monic.map _
  have hF₀_deg : F₀.natDegree = d := by
    rw [hFbar_monic.natDegree_map, hFtilde_monic.natDegree_map]
  let B_T := prismLimitSubring (p := p) ξ_T g_T
  let ι_BT : S_T →+* B_T := baseToPrismLimit (p := p) ξ_T g_T
  let ι_0 : S₀ →+* B_T := ι_BT.comp Polynomial.C
  have hBT_props := prismLimit_regular_and_quotient (p := p) hξ_T_dist hξ_T_reg g_T
  have hι_0_ξ₀ : ι_0 ξ₀ = ι_BT (ξ_T.coeff 0) := congrArg ι_BT hξ_T_coeff0.symm
  have hBT_reg : IsSMulRegular B_T (ι_0 ξ₀) := hι_0_ξ₀ ▸ hBT_props.1
  let h_BT : B_T :=
    mvPolyToPrismLimit (p := p) ξ_T g_T
      (MvPolynomial.C Fbar + MvPolynomial.C (ξ_T.coeff 0) * MvPolynomial.X 0)
  let R1 := S_T ⧸ Ideal.span {ξ_T.coeff 0 ^ 1}
  let mkR1 : S_T →+* R1 := Ideal.Quotient.mk (Ideal.span {ξ_T.coeff 0 ^ 1})
  let eST1_fwd : R1 →+* Polynomial R₀ :=
    Ideal.Quotient.lift (Ideal.span {ξ_T.coeff 0 ^ 1})
      (Polynomial.mapRingHom (Ideal.Quotient.mk (Ideal.span {ξ₀})))
      fun q hq ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hq
        rw [pow_one, hξ_T_coeff0, map_mul, Polynomial.coe_mapRingHom, Polynomial.map_C,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl : ξ₀ ∈ Ideal.span {ξ₀}),
          map_zero, zero_mul]
  let eST1_bwd_C : R₀ →+* R1 :=
    Ideal.Quotient.lift (Ideal.span {ξ₀}) (mkR1.comp Polynomial.C) fun s hs ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hs
      rw [RingHom.comp_apply, map_mul, map_mul]
      have h0 : mkR1 (Polynomial.C ξ₀) = 0 := by
        rw [← hξ_T_coeff0]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span rfl)
      rw [h0, zero_mul]
  let eST1_bwd : Polynomial R₀ →+* R1 :=
    Polynomial.eval₂RingHom eST1_bwd_C (mkR1 Polynomial.X)
  let eST1 : R1 ≃+* Polynomial R₀ :=
    RingEquiv.ofRingHom eST1_fwd eST1_bwd
      (Polynomial.ringHom_ext (fun r₀ ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r₀
        change eST1_fwd (eST1_bwd (Polynomial.C (Ideal.Quotient.mk (Ideal.span {ξ₀}) s))) =
          Polynomial.C (Ideal.Quotient.mk (Ideal.span {ξ₀}) s)
        rw [show eST1_bwd (Polynomial.C (Ideal.Quotient.mk (Ideal.span {ξ₀}) s)) =
          eST1_bwd_C (Ideal.Quotient.mk (Ideal.span {ξ₀}) s) from Polynomial.eval₂_C _ _]
        change Polynomial.map (Ideal.Quotient.mk (Ideal.span {ξ₀})) (Polynomial.C s) = _
        exact Polynomial.map_C _)
        (by
          change eST1_fwd (eST1_bwd Polynomial.X) = Polynomial.X
          rw [show eST1_bwd Polynomial.X = mkR1 Polynomial.X from Polynomial.eval₂_X _ _]
          change Polynomial.map (Ideal.Quotient.mk (Ideal.span {ξ₀})) Polynomial.X = Polynomial.X
          exact Polynomial.map_X _))
      (Ideal.Quotient.ringHom_ext (Polynomial.ringHom_ext (fun s ↦ by
        change eST1_bwd (Polynomial.map (Ideal.Quotient.mk (Ideal.span {ξ₀})) (Polynomial.C s)) =
          mkR1 (Polynomial.C s)
        rw [Polynomial.map_C]
        exact Polynomial.eval₂_C _ _)
        (by
          change eST1_bwd (Polynomial.map (Ideal.Quotient.mk (Ideal.span {ξ₀})) Polynomial.X) =
            mkR1 Polynomial.X
          rw [Polynomial.map_X]
          exact Polynomial.eval₂_X _ _)))
  let P1 := PrismStage (p := p) ξ_T g_T 1
  letI : CommRing P1 := inferInstance
  let f1 : R1 := mkR1 Fbar
  have heST1_f1 : eST1 f1 = F₀ := rfl
  let c1 : P1 := algebraMap R1 P1 f1
  have hproj1_h : prismLimitProj (p := p) ξ_T g_T 1 h_BT = c1 := by
    change Ideal.Quotient.mk _ (MvPolynomial.map mkR1
      (MvPolynomial.C Fbar + MvPolynomial.C (ξ_T.coeff 0) * MvPolynomial.X 0)) = c1
    have hξ0 : mkR1 (ξ_T.coeff 0) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [pow_one]; exact Ideal.subset_span rfl)
    rw [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, hξ0, map_zero, zero_mul,
      add_zero]
    rfl
  let φ1 := LinearEquiv.ofBijective (prismStageBasisMap (p := p) ξ_T g_T 1)
    (prismStageBasisMap_bijective (p := p) hξ_T_dist hξ_T_reg g_T 1)
  have : Nonempty (InfExp p) := ⟨⟨0, fun _ ↦ (Fact.out : p.Prime).pos⟩⟩
  let _ : Algebra R₀ (P1 ⧸ Ideal.span {c1}) :=
    (((Ideal.Quotient.mk (Ideal.span {c1})).comp (algebraMap R1 P1)).comp
      (eST1.symm.toRingHom.comp Polynomial.C)).toAlgebra
  obtain ⟨hc1_reg, hff_P1c1⟩ :=
    faithfullyFlat_free_quot_monic (P1 := P1) (ι := InfExp p) eST1 φ1 heST1_f1 hF₀_monic (hF₀_deg ▸ hd)
  let B := B_T ⧸ Ideal.span {h_BT}
  let mkB : B_T →+* B := Ideal.Quotient.mk (Ideal.span {h_BT})
  let ι_B : S₀ →+* B := mkB.comp ι_0
  let _ : Algebra S₀ B := ι_B.toAlgebra
  have hker1 : RingHom.ker (prismLimitProj (p := p) ξ_T g_T 1) = Ideal.span {ι_0 ξ₀} := by
    rw [(hBT_props.2 1).2, pow_one, hι_0_ξ₀]
  have hcomm1 : ∀ s : S₀,
      Ideal.Quotient.mk (Ideal.span {c1}) (prismLimitProj (p := p) ξ_T g_T 1 (ι_0 s)) =
        algebraMap R₀ (P1 ⧸ Ideal.span {c1})
          (Ideal.Quotient.mk (Ideal.span {ξ₀}) s) := fun s ↦ by
    have heST1_s : eST1.symm (Polynomial.C (Ideal.Quotient.mk (Ideal.span {ξ₀}) s)) =
        mkR1 (Polynomial.C s) := by
      apply eST1.injective
      rw [eST1.apply_symm_apply]
      exact (Polynomial.map_C _).symm
    change Ideal.Quotient.mk (Ideal.span {c1})
      (Ideal.Quotient.mk _ (MvPolynomial.map mkR1 (MvPolynomial.C (Polynomial.C s)))) =
      Ideal.Quotient.mk (Ideal.span {c1})
        (Ideal.Quotient.mk _ (MvPolynomial.C (eST1.symm (Polynomial.C
          (Ideal.Quotient.mk (Ideal.span {ξ₀}) s)))))
    rw [heST1_s, MvPolynomial.map_C]
  obtain ⟨hB_nt, hB_charP, hB_reg, hB_ff1⟩ :=
    monic_prism_quotient_props hR₀_nt ι_0 (prismLimitProj (p := p) ξ_T g_T 1)
      (hBT_props.2 1).1 hker1 hBT_reg h_BT c1 hproj1_h hc1_reg hcomm1 hff_P1c1
  refine ⟨B, inferInstance, hB_nt, hB_charP, inferInstance, mkB.comp ι_BT,
    mkB.comp (mvPolyToPrismLimit (p := p) ξ_T g_T), hB_reg, hB_ff1, rfl, ?_, ?_, ?_⟩
  · intro f
    rfl
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  · intro k
    rw [RingHom.comp_apply, mvPolyToPrismLimit_prismEqModP, map_zero]

theorem produce : ∀ (p : ℕ) [Fact p.Prime] (S₀ : Type) [CommRing S₀] [CharP S₀ p]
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
      Ideal.span {WittVector.map ι ξ} := by
  intro p _ S₀ _ _ ξ hξ_dist hξ₀_reg hR₀_nt Ftilde hFtilde_monic hd
  let S_T := Polynomial S₀
  let ξ_T : WittVector p S_T := WittVector.map Polynomial.C ξ
  let g_T : WittVector p S_T :=
    Polynomial.eval₂ (WittVector.map Polynomial.C) (WittVector.teichmuller p Polynomial.X) Ftilde
  let Fbar : S_T := Ftilde.map (WittVector.constantCoeff (p := p) (R := S₀))
  have hg_T_coeff0 : g_T.coeff 0 = Fbar := by
    change WittVector.constantCoeff (p := p) (R := S_T) g_T = Fbar
    dsimp only [g_T]
    rw [Polynomial.hom_eval₂]
    have h1 : (WittVector.constantCoeff (p := p) (R := S_T)).comp (WittVector.map Polynomial.C) =
        Polynomial.C.comp (WittVector.constantCoeff (p := p) (R := S₀)) :=
      RingHom.ext fun w ↦ WittVector.map_coeff Polynomial.C w 0
    have h2 : WittVector.constantCoeff (p := p) (R := S_T)
        (WittVector.teichmuller p Polynomial.X) = Polynomial.X :=
      WittVector.teichmuller_coeff_zero p Polynomial.X
    rw [h1, h2]
    rfl
  obtain ⟨B, _, hB_nt, hB_charP, _, ι_ST_B, π_B, hB_reg, hB_ff1, hι_ST_C_B, hπ_C, hπ_h,
    hπ_prismEq⟩ :=
    monic_prism_base hξ_dist hξ₀_reg hR₀_nt hFtilde_monic hd
  refine ⟨B,inferInstance,hB_nt,hB_charP,inferInstance,hB_reg,hB_ff1,?_⟩
  intro S _ _ _ toS ι_S

  let _ : DeltaRing p (MvPolynomial ℕ (WittVector p S_T)) := mvPolyDeltaRing (p := p)
  let ι_ST : S_T →+* S := toS.comp ι_ST_B
  have hι_ST_C : ι_ST.comp Polynomial.C = ι_S := by
    rw [RingHom.comp_assoc, hι_ST_C_B]
  have hmap_comp : ∀ w : WittVector p S₀,
      WittVector.map ι_ST (WittVector.map Polynomial.C w) = WittVector.map ι_S w := fun w ↦ by
    ext n
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
    exact DFunLike.congr_fun hι_ST_C (w.coeff n)
  let π_T : MvPolynomial ℕ (WittVector p S_T) →+* S :=
    (toS.comp π_B).comp (MvPolynomial.map (WittVector.constantCoeff (p := p) (R := S_T)))
  let ψ_T : DeltaRingHom p (MvPolynomial ℕ (WittVector p S_T)) (WittVector p S) :=
    WittVector.deltaLift p π_T
  let C_delta : DeltaRingHom p (WittVector p S_T) (MvPolynomial ℕ (WittVector p S_T)) :=
    ⟨MvPolynomial.C, fun w ↦ (mvPolyDelta_C (p := p) w).symm⟩
  have hψ_C : ψ_T.comp C_delta = WittVector.mapDeltaRingHom p ι_ST := by
    refine (WittVector.eq_deltaLift (p := p) (g := ψ_T.comp C_delta)
        (f := ι_ST.comp (WittVector.constantCoeff (p := p) (R := S_T))) fun w ↦ ?_).trans
      (WittVector.eq_deltaLift (p := p) (g := WittVector.mapDeltaRingHom p ι_ST)
        (f := ι_ST.comp (WittVector.constantCoeff (p := p) (R := S_T))) fun w ↦ ?_).symm
    · change (ψ_T (MvPolynomial.C w)).coeff 0 = ι_ST (w.coeff 0)
      rw [WittVector.coeff_zero_deltaLift]
      simp only [π_T, RingHom.comp_apply, MvPolynomial.map_C,
        WittVector.constantCoeff_apply, hπ_C]
      rfl
    · exact WittVector.map_coeff ι_ST w 0
  let zW : WittVector p S := ψ_T (MvPolynomial.C g_T + MvPolynomial.C ξ_T * MvPolynomial.X 0)
  have hzW_zero : zW = 0 := by
    refine wittVector_eq_zero_of_iterate_delta_coeff_zero (p := p) fun k ↦ ?_
    cases k with
    | zero =>
      rw [Function.iterate_zero_apply, WittVector.coeff_zero_deltaLift]
      simp only [π_T, RingHom.comp_apply, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
        WittVector.constantCoeff_apply, hg_T_coeff0]
      rw [← map_mul toS, ← map_add toS, ← map_mul π_B, ← map_add π_B, hπ_h, map_zero]
    | succ k =>
      have hcomm : (DeltaRing.delta p)^[k + 1] zW =
          ψ_T ((DeltaRing.delta p)^[k] (prismEq (p := p) ξ_T g_T 0)) := by
        rw [Function.iterate_succ_apply, ← ψ_T.map_delta]
        have hstep : ∀ n : ℕ, (DeltaRing.delta p)^[n] (ψ_T (prismEq (p := p) ξ_T g_T 0)) =
            ψ_T ((DeltaRing.delta p)^[n] (prismEq (p := p) ξ_T g_T 0)) := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ψ_T.map_delta]
        exact hstep k
      rw [hcomm, ← prismEq_eq_iterate_delta (p := p) ξ_T g_T k, WittVector.coeff_zero_deltaLift]
      change toS (π_B (prismEqModP (p := p) ξ_T g_T k)) = 0
      rw [hπ_prismEq k, map_zero]
  have hzW_expand :
      zW = WittVector.map ι_ST g_T + WittVector.map ι_S ξ * ψ_T (MvPolynomial.X 0) := by
    change ψ_T (C_delta g_T + C_delta ξ_T * MvPolynomial.X 0) = _
    rw [map_add, map_mul]
    have hg_eq : ψ_T (C_delta g_T) = WittVector.map ι_ST g_T := DFunLike.congr_fun hψ_C g_T
    have hξ_eq : ψ_T (C_delta ξ_T) = WittVector.map ι_S ξ := by
      change (ψ_T.comp C_delta) ξ_T = WittVector.map ι_S ξ
      rw [hψ_C]
      exact hmap_comp ξ
    rw [hg_eq, hξ_eq]
  refine ⟨ι_ST Polynomial.X, ?_⟩
  have hzero := hzW_zero
  rw [hzW_expand, ← eq_neg_iff_add_eq_zero] at hzero
  have hmap : WittVector.map ι_ST g_T =
      Polynomial.eval₂ (WittVector.map ι_S) (WittVector.teichmuller p (ι_ST Polynomial.X)) Ftilde := by
    dsimp only [g_T]
    rw [Polynomial.hom_eval₂, WittVector.map_teichmuller]
    exact congrArg (fun e ↦ Polynomial.eval₂ e _ Ftilde) (RingHom.ext hmap_comp)
  rw [← hmap,hzero]
  exact Ideal.mem_span_singleton.mpr ⟨-ψ_T (MvPolynomial.X 0), (mul_neg _ _).symm⟩
end MonicSplitting
end DirectSummand
end

private theorem monomialPerfectoid_H1 : MonomialPerfectoid.H1 := DirectSummand.produce


/- ### Adapted from proofs/SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R2.H3.R1.H2.R1.H2.R1.H2.lean (import lines dropped; byte-identical duplicates of earlier declarations removed). -/
/-!
部分引理移植自 Google DeepMind Formal Papers 的 PaperLib 和 Tau Ceti，已按当前 Mathlib 版本改写。
Copyright (c) 2026 The PaperLib contributors and the Tau Ceti contributors.
Apache License 2.0. Sources
https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94/PaperLib
https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti
-/

section
-- direct limit
open IsLocalRing Polynomial MvPolynomial

universe u v w

namespace DirectSummand

section DirectLimitFlat

variable {R : Type u} [CommRing R]
variable {ι : Type w} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
variable (G : ι → Type v) [∀ i, CommRing (G i)] [∀ i, Algebra R (G i)]
variable (f : ∀ i j, i ≤ j → G i →ₐ[R] G j) [DirectedSystem G (fun i j h ↦ f i j h)]

noncomputable abbrev ringDirectLimitAlgebra :
    Algebra R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) :=
  ((Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) (Classical.arbitrary ι)).comp
    (algebraMap R (G (Classical.arbitrary ι)))).toAlgebra

omit [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in
lemma ringDirectLimit_of_algebraMap (i : ι) (r : R) :
    let _ := ringDirectLimitAlgebra G f
    Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (algebraMap R (G i) r) =
      algebraMap R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) r := by
  let _ := ringDirectLimitAlgebra G f
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨k, hik, hi₀k⟩ := directed_of (· ≤ ·) i i₀
  calc Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (algebraMap R (G i) r)
      = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) k
          ((f i k hik) (algebraMap R (G i) r)) :=
        (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) hik _).symm
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) k (algebraMap R (G k) r) := by
        rw [(f i k hik).commutes]
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) k
          ((f i₀ k hi₀k) (algebraMap R (G i₀) r)) := by
        rw [(f i₀ k hi₀k).commutes]
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i₀ (algebraMap R (G i₀) r) :=
        Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) hi₀k _
    _ = algebraMap R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) r := rfl

omit [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in
lemma ringDirectLimit_of_smul (i : ι) (r : R) (x : G i) :
    let _ := ringDirectLimitAlgebra G f
    Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (r • x) =
      r • Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i x := by
  let _ := ringDirectLimitAlgebra G f
  dsimp only
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ringDirectLimit_of_algebraMap G f i r]

omit [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in

lemma ringDirectLimit_exists_common_stage :
    ∀ {l : ℕ} (x : Fin l → Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)),
      ∃ (i : ι) (y : Fin l → G i),
        ∀ a : Fin l, Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (y a) = x a
  | 0, _ => ⟨Classical.arbitrary ι, Fin.elim0, fun a ↦ Fin.elim0 a⟩
  | l + 1, x => by
    obtain ⟨i₁, y₁, hy₁⟩ :=
      ringDirectLimit_exists_common_stage (fun a : Fin l ↦ x a.castSucc)
    obtain ⟨i₂, y₂, hy₂⟩ := Ring.DirectLimit.exists_of (x (Fin.last l))
    obtain ⟨k, h₁k, h₂k⟩ := directed_of (· ≤ ·) i₁ i₂
    refine ⟨k, Fin.snoc (fun a ↦ f i₁ k h₁k (y₁ a)) (f i₂ k h₂k y₂), fun a ↦ ?_⟩
    refine Fin.lastCases ?_ (fun b ↦ ?_) a
    · simp only [Fin.snoc_last]
      exact (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom)
        h₂k y₂).trans hy₂
    · simp only [Fin.snoc_castSucc]
      exact (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) h₁k
        (y₁ b)).trans (hy₁ b)

theorem flat_ringDirectLimit [∀ i, Module.Flat R (G i)] :
    let _ := ringDirectLimitAlgebra G f
    Module.Flat R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) := by
  let _ := ringDirectLimitAlgebra G f
  refine Module.Flat.of_forall_isTrivialRelation fun {l} r x hrx ↦ ?_
  obtain ⟨i, y, hy⟩ := ringDirectLimit_exists_common_stage G f x
  have hzero : Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i
      (∑ a : Fin l, r a • y a) = 0 := by
    rw [map_sum]
    simpa only [ringDirectLimit_of_smul G f i, hy] using hrx
  obtain ⟨j, hij, hj⟩ := Ring.DirectLimit.of.zero_exact hzero
  have hj' : ∑ a : Fin l, r a • (f i j hij (y a)) = 0 := by
    have hj1 : f i j hij (∑ a : Fin l, r a • y a) = 0 := hj
    simpa only [map_sum, map_smul] using hj1
  obtain ⟨m, c, z, hz, hrc⟩ :=
    Module.Flat.iff_forall_isTrivialRelation.mp (inferInstance : Module.Flat R (G j)) hj'
  refine ⟨m, c, fun b ↦ Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (z b),
    fun a ↦ ?_, hrc⟩
  calc x a = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (y a) := (hy a).symm
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (f i j hij (y a)) :=
        (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) hij _).symm
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (∑ b, c a b • z b) := by
        rw [show f i j hij (y a) = ∑ b, c a b • z b from hz a]
    _ = ∑ b, c a b • Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (z b) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ringDirectLimit_of_smul G f j (c a b) (z b)

end DirectLimitFlat

end DirectSummand
end

section
-- PrismLimit
open Ideal MvPolynomial
open scoped TensorProduct

universe u

namespace DirectSummand

section PrismLimitAndPerfection

variable {p : ℕ} [Fact p.Prime] {S₀ : Type u} [CommRing S₀]
noncomputable def frobTrans {B : Type u} [CommRing B] [CharP B p] (i j : ℕ) (_ : i ≤ j) :
    B →+* B :=
  (frobenius B p).comp^[j - i] (RingHom.id B)

lemma frobTrans_apply {B : Type u} [CommRing B] [CharP B p] {i j : ℕ} (h : i ≤ j) (b : B) :
    frobTrans (p := p) i j h b = b ^ (p ^ (j - i)) := by
  have hgen : ∀ (k : ℕ) (x : B), ((frobenius B p).comp^[k] (RingHom.id B)) x = x ^ (p ^ k) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', RingHom.comp_apply, ih, frobenius_def, pow_succ, pow_mul]
  exact hgen (j - i) b

instance instDirectedSystemFrobTrans {B : Type u} [CommRing B] [CharP B p] :
    DirectedSystem (fun _ : ℕ ↦ B) (fun i j h ↦ frobTrans (p := p) i j h) where
  map_self i x := by rw [frobTrans_apply, Nat.sub_self, pow_zero, pow_one]
  map_map i j k hij hjk x := by
    rw [frobTrans_apply, frobTrans_apply, frobTrans_apply, ← pow_mul, ← pow_add, add_comm,
      Nat.sub_add_sub_cancel hjk hij]

section
variable (p)

abbrev ColimPerf (B : Type u) [CommRing B] [CharP B p] : Type u :=
  Ring.DirectLimit (fun _ : ℕ ↦ B) (fun i j h ↦ frobTrans (p := p) i j h)

end

noncomputable def colimPerfOf {B : Type u} [CommRing B] [CharP B p] (n : ℕ) :
    B →+* ColimPerf p B :=
  Ring.DirectLimit.of (fun _ : ℕ ↦ B) (fun i j h ↦ frobTrans (p := p) i j h) n

lemma colimPerf_perfectRing {B : Type u} [CommRing B] [CharP B p] [Nontrivial (ColimPerf p B)] :
    CharP (ColimPerf p B) p ∧ PerfectRing (ColimPerf p B) p := by
  have hchar : CharP (ColimPerf p B) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
      (by rw [← map_natCast (colimPerfOf (p := p) (B := B) 0), CharP.cast_eq_zero B p, map_zero])
  refine ⟨hchar, ?_⟩
  have hbi : Function.Bijective (frobenius (ColimPerf p B) p) := by
    constructor
    · intro x y hxy
      obtain ⟨n, a, rfl⟩ := Ring.DirectLimit.exists_of x
      obtain ⟨m, b, rfl⟩ := Ring.DirectLimit.exists_of y
      let k := max n m
      have ha : colimPerfOf (p := p) n a =
          colimPerfOf (p := p) k (frobTrans (p := p) n k (le_max_left _ _) a) :=
        (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
          (f := fun i j h ↦ frobTrans (p := p) i j h) (le_max_left n m) a).symm
      have hb : colimPerfOf (p := p) m b =
          colimPerfOf (p := p) k (frobTrans (p := p) m k (le_max_right _ _) b) :=
        (Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
          (f := fun i j h ↦ frobTrans (p := p) i j h) (le_max_right n m) b).symm
      change colimPerfOf (p := p) n a = colimPerfOf (p := p) m b
      rw [ha, hb]
      have hxy' : frobenius (ColimPerf p B) p
            (colimPerfOf (p := p) k (frobTrans (p := p) n k (le_max_left n m) a)) =
          frobenius (ColimPerf p B) p
            (colimPerfOf (p := p) k (frobTrans (p := p) m k (le_max_right n m) b)) := by
        rw [← ha, ← hb]; exact hxy
      set a' := frobTrans (p := p) n k (le_max_left n m) a
      set b' := frobTrans (p := p) m k (le_max_right n m) b
      have h0 : colimPerfOf (p := p) k ((a' - b') ^ p) = 0 := by
        rw [sub_pow_char, map_sub, map_pow, map_pow]
        exact sub_eq_zero.mpr hxy'
      obtain ⟨l, hkl, hl⟩ := Ring.DirectLimit.of.zero_exact h0
      rw [frobTrans_apply] at hl
      have hl' : frobTrans (p := p) k (l + 1) (by omega) (a' - b') = 0 := by
        rw [frobTrans_apply, show l + 1 - k = 1 + (l - k) by omega, pow_add, pow_one, pow_mul]
        exact hl
      have hsub : colimPerfOf (p := p) k (a' - b') = 0 := by
        change Ring.DirectLimit.of (fun _ : ℕ ↦ B)
          (fun i j h ↦ frobTrans (p := p) i j h) k (a' - b') = 0
        rw [← Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
          (f := fun i j h ↦ frobTrans (p := p) i j h) (show k ≤ l + 1 by omega) (a' - b'),
          hl', map_zero]
      rw [map_sub, sub_eq_zero] at hsub
      exact hsub
    · intro x
      obtain ⟨n, a, rfl⟩ := Ring.DirectLimit.exists_of x
      refine ⟨colimPerfOf (p := p) (n + 1) a, ?_⟩
      rw [frobenius_def, ← map_pow]
      have hstep : a ^ p = frobTrans (p := p) n (n + 1) (Nat.le_succ n) a := by
        rw [frobTrans_apply, Nat.add_sub_cancel_left, pow_one]
      rw [hstep]
      exact Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
        (f := fun i j h ↦ frobTrans (p := p) i j h) (Nat.le_succ n) a
  exact ⟨hbi⟩

lemma colimPerf_regular {B : Type u} [CommRing B] [CharP B p] {t : B} (ht : IsSMulRegular B t) :
    IsSMulRegular (ColimPerf p B) (colimPerfOf (p := p) 0 t) := by
  intro x y hxy
  have h0 : colimPerfOf (p := p) 0 t * (x - y) = 0 := by
    rw [mul_sub, sub_eq_zero]
    simpa only [smul_eq_mul] using hxy
  suffices x - y = 0 from sub_eq_zero.mp this
  obtain ⟨n, b, hb⟩ := Ring.DirectLimit.exists_of (x - y)
  rw [← hb] at h0 ⊢
  have ht_n : colimPerfOf (p := p) 0 t = colimPerfOf (p := p) n (t ^ (p ^ n)) := by
    have := Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
      (f := fun i j h ↦ frobTrans (p := p) i j h) (Nat.zero_le n) t
    rw [frobTrans_apply, Nat.sub_zero] at this
    exact this.symm
  rw [ht_n] at h0
  change colimPerfOf (p := p) n (t ^ (p ^ n)) * colimPerfOf (p := p) n b = 0 at h0
  rw [← map_mul] at h0
  obtain ⟨m, hnm, hm⟩ := Ring.DirectLimit.of.zero_exact h0
  rw [frobTrans_apply, mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hnm] at hm
  have hbm : b ^ (p ^ (m - n)) = 0 :=
    (ht.pow (p ^ m)) (by simpa only [smul_eq_mul, mul_zero] using hm)
  rw [← Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
    (f := fun i j h ↦ frobTrans (p := p) i j h) hnm b, frobTrans_apply, hbm, map_zero]

noncomputable def principalCompletion {S₁ : Type u} [CommRing S₁] (t : S₁) :
    Subring (∀ k : ℕ, S₁ ⧸ Ideal.span {t ^ k}) where
  carrier := { x | ∀ k : ℕ, Ideal.Quotient.factor
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t (Nat.le_succ k))) (x (k + 1)) = x k }
  zero_mem' := fun _ ↦ by simp
  one_mem' := fun _ ↦ by simp
  add_mem' := fun hx hy k ↦ by simp [hx k, hy k]
  neg_mem' := fun hx k ↦ by simp [hx k]
  mul_mem' := fun hx hy k ↦ by simp [hx k, hy k]

noncomputable def toPrincipalCompletion {S₁ : Type u} [CommRing S₁] (t : S₁) :
    S₁ →+* principalCompletion t where
  toFun s := ⟨fun k ↦ Ideal.Quotient.mk (Ideal.span {t ^ k}) s, fun _ ↦ rfl⟩
  map_one' := Subtype.ext (funext fun _ ↦ by simp)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ by simp)
  map_zero' := Subtype.ext (funext fun _ ↦ by simp)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ by simp)

noncomputable def principalCompletionProj {S₁ : Type u} [CommRing S₁] (t : S₁) (k : ℕ) :
    principalCompletion t →+* S₁ ⧸ Ideal.span {t ^ k} :=
  (Pi.evalRingHom (fun k ↦ S₁ ⧸ Ideal.span {t ^ k}) k).comp (principalCompletion t).subtype

lemma principalCompletion_properties {S₁ : Type u} [CommRing S₁] [CharP S₁ p] [PerfectRing S₁ p]
    {t : S₁} (ht : IsSMulRegular S₁ t) [Nontrivial (S₁ ⧸ Ideal.span {t})] :
    let S := principalCompletion t
    let tS : S := toPrincipalCompletion t t
    Nontrivial S ∧ CharP S p ∧ PerfectRing S p ∧ IsSMulRegular S tS ∧
    IsAdicComplete (Ideal.span {tS}) S ∧
    (∀ k : ℕ, Function.Surjective (principalCompletionProj t k) ∧
      RingHom.ker (principalCompletionProj t k) = Ideal.span {tS ^ k}) := by
  dsimp only
  let S := principalCompletion t
  let tS : S := toPrincipalCompletion t t
  let fac {m n : ℕ} (h : m ≤ n) : (S₁ ⧸ Ideal.span {t ^ n}) →+* (S₁ ⧸ Ideal.span {t ^ m}) :=
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t h))
  have hcompat_le : ∀ {m n : ℕ} (h : m ≤ n) (x : S), fac h (x.1 n) = x.1 m := by
    intro m n h x
    induction h with
    | refl =>
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x.1 m)
      rw [← hs]; rfl
    | @step n hmn ih =>
      rw [← ih, ← x.2 n]
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x.1 (n + 1))
      rw [← hs]; rfl

  have hproj : ∀ k : ℕ, Function.Surjective (principalCompletionProj t k) ∧
      RingHom.ker (principalCompletionProj t k) = Ideal.span {tS ^ k} := by
    intro k
    constructor
    · intro y
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨toPrincipalCompletion t s, rfl⟩
    · apply le_antisymm
      · intro x hx
        rw [RingHom.mem_ker] at hx
        have hdiv : ∀ n : ℕ, ∃ s : S₁,
            Ideal.Quotient.mk (Ideal.span {t ^ (n + k)}) (t ^ k * s) = x.1 (n + k) := by
          intro n
          obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.1 (n + k))
          have h0 : fac (Nat.le_add_left k n) (x.1 (n + k)) = 0 := by
            rw [hcompat_le (Nat.le_add_left k n) x]; exact hx
          rw [← ha] at h0
          change Ideal.Quotient.mk (Ideal.span {t ^ k}) a = 0 at h0
          obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
          exact ⟨s, by rw [← hs, ha]⟩
        let y : S := ⟨fun n ↦ Ideal.Quotient.mk (Ideal.span {t ^ n}) (Classical.choose (hdiv n)),
          fun n ↦ by
            change Ideal.Quotient.mk (Ideal.span {t ^ n}) (Classical.choose (hdiv (n + 1))) =
              Ideal.Quotient.mk (Ideal.span {t ^ n}) (Classical.choose (hdiv n))
            have hstep := hcompat_le (show n + k ≤ (n + 1) + k by omega) x
            rw [← Classical.choose_spec (hdiv (n + 1)), ← Classical.choose_spec (hdiv n)] at hstep
            change Ideal.Quotient.mk (Ideal.span {t ^ (n + k)})
                (t ^ k * Classical.choose (hdiv (n + 1))) =
              Ideal.Quotient.mk (Ideal.span {t ^ (n + k)})
                (t ^ k * Classical.choose (hdiv n)) at hstep
            rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
              Ideal.mem_span_singleton] at hstep ⊢
            obtain ⟨c, hc⟩ := hstep
            refine ⟨c, ?_⟩
            have hc' : t ^ k * (Classical.choose (hdiv (n + 1)) - Classical.choose (hdiv n)) =
                t ^ k * (t ^ n * c) := by
              rw [mul_sub, hc, ← mul_assoc, ← pow_add, add_comm]
            exact ht.pow k (by simpa only [smul_eq_mul] using hc')⟩
        rw [Ideal.mem_span_singleton]
        refine ⟨y, Subtype.ext (funext fun n ↦ ?_)⟩
        rw [Subring.coe_mul, Subring.coe_pow, Pi.mul_apply, Pi.pow_apply]
        change x.1 n = Ideal.Quotient.mk (Ideal.span {t ^ n}) t ^ k *
            Ideal.Quotient.mk (Ideal.span {t ^ n}) (Classical.choose (hdiv n))
        rw [← map_pow, ← map_mul]
        have hstep := hcompat_le (Nat.le_add_right n k) x
        rw [← Classical.choose_spec (hdiv n)] at hstep
        exact hstep.symm
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow]
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) t ^ k = 0
        rw [← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

  have hnt : Nontrivial S := by
    have hsurj1 := (hproj 1).1
    obtain ⟨a, b, hab⟩ := exists_pair_ne (S₁ ⧸ Ideal.span {t})
    have heq1 : Ideal.span {t ^ 1} = Ideal.span {t} := by rw [pow_one]
    obtain ⟨x, hx⟩ := hsurj1 (Ideal.quotEquivOfEq heq1.symm a)
    obtain ⟨y, hy⟩ := hsurj1 (Ideal.quotEquivOfEq heq1.symm b)
    exact ⟨⟨x, y, fun hxy ↦
      hab ((Ideal.quotEquivOfEq heq1.symm).injective (by rw [← hx, ← hy, hxy]))⟩⟩
  have hchar : CharP S p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
      (by rw [← map_natCast (toPrincipalCompletion t), CharP.cast_eq_zero S₁ p, map_zero])

  have hreg : IsSMulRegular S tS := by
    intro x y hxy
    have h0 : tS * (x - y) = 0 := by
      rw [mul_sub, sub_eq_zero]
      simpa only [smul_eq_mul] using hxy
    suffices x - y = 0 from sub_eq_zero.mp this
    refine Subtype.ext (funext fun k ↦ ?_)
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((x - y).1 (k + 1))
    have h1 : Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t * a) = 0 := by
      rw [map_mul, ha]
      exact congrArg (fun z : S ↦ z.1 (k + 1)) h0
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    have ha_dvd : t ^ k ∣ a := ⟨c, ht (by simpa only [smul_eq_mul, pow_succ', mul_assoc] using hc)⟩
    rw [← (x - y).2 k, ← ha]
    change Ideal.Quotient.mk (Ideal.span {t ^ k}) a = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ha_dvd)

  have hperf : PerfectRing S p := by
    have hdvd_pow_p : ∀ (k : ℕ) (a : S₁), t ^ (p * k) ∣ a ^ p → t ^ k ∣ a := by
      intro k a ha
      obtain ⟨b, hb⟩ := ha
      obtain ⟨c, hc⟩ := surjective_frobenius S₁ p b
      rw [frobenius_def] at hc
      refine ⟨c, injective_frobenius S₁ p ?_⟩
      rw [frobenius_def, frobenius_def, mul_pow, ← pow_mul, mul_comm k p, hc, hb]
    have hbi : Function.Bijective (frobenius S p) := by
      constructor
      · intro x y hxy
        have h0 : (x - y) ^ p = 0 := by rw [sub_pow_char]; exact sub_eq_zero.mpr hxy
        suffices x - y = 0 from sub_eq_zero.mp this
        refine Subtype.ext (funext fun k ↦ ?_)
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((x - y).1 (p * k))
        have hap : Ideal.Quotient.mk (Ideal.span {t ^ (p * k)}) (a ^ p) = 0 := by
          rw [map_pow, ha]
          exact congrArg (fun z : S ↦ z.1 (p * k)) h0
        have ha_dvd : t ^ k ∣ a :=
          hdvd_pow_p k a (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hap))
        rw [← hcompat_le (Nat.le_mul_of_pos_left k (Fact.out : p.Prime).pos) (x - y), ← ha]
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) a = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ha_dvd)
      · intro x
        let yk (k : ℕ) : S₁ := Classical.choose (Ideal.Quotient.mk_surjective (x.1 (p * k)))
        have hyk (k : ℕ) : Ideal.Quotient.mk (Ideal.span {t ^ (p * k)}) (yk k) = x.1 (p * k) :=
          Classical.choose_spec (Ideal.Quotient.mk_surjective (x.1 (p * k)))
        let zk (k : ℕ) : S₁ := (_root_.frobeniusEquiv S₁ p).symm (yk k)
        have hzk_p (k : ℕ) : (zk k) ^ p = yk k := frobeniusEquiv_symm_pow_p S₁ p (yk k)
        let z : S := ⟨fun k ↦ Ideal.Quotient.mk (Ideal.span {t ^ k}) (zk k), fun k ↦ by
          change Ideal.Quotient.mk (Ideal.span {t ^ k}) (zk (k + 1)) =
            Ideal.Quotient.mk (Ideal.span {t ^ k}) (zk k)
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          refine hdvd_pow_p k (zk (k + 1) - zk k) ?_
          rw [sub_pow_char, hzk_p, hzk_p]
          have hstep := hcompat_le (Nat.mul_le_mul_left p (Nat.le_succ k)) x
          rw [← hyk (k + 1), ← hyk k] at hstep
          change Ideal.Quotient.mk (Ideal.span {t ^ (p * k)}) (yk (k + 1)) =
            Ideal.Quotient.mk (Ideal.span {t ^ (p * k)}) (yk k) at hstep
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
            Ideal.mem_span_singleton] at hstep
          exact hstep⟩
        refine ⟨z, Subtype.ext (funext fun k ↦ ?_)⟩
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) (zk k) ^ p = x.1 k
        rw [← map_pow, hzk_p]
        have hstep := hcompat_le (Nat.le_mul_of_pos_left k (Fact.out : p.Prime).pos) x
        rw [← hyk k] at hstep
        exact hstep
    exact ⟨hbi⟩

  have hcomp : IsAdicComplete (Ideal.span {tS}) S := by
    have : IsHausdorff (Ideal.span {tS}) S := ⟨fun x hx ↦ by
      refine Subtype.ext (funext fun k ↦ ?_)
      have hk := hx k
      rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow] at hk
      rw [← (hproj k).2] at hk
      exact hk⟩
    have : IsPrecomplete (Ideal.span {tS}) S := ⟨fun f hf ↦ by
      let L : S := ⟨fun k ↦ (f k).1 k, fun k ↦ by
        have hfk := hf (Nat.le_succ k)
        rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
          ← (hproj k).2, RingHom.mem_ker, map_sub, sub_eq_zero] at hfk
        rw [(f (k + 1)).2 k]
        exact hfk.symm⟩
      refine ⟨L, fun k ↦ ?_⟩
      rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
        ← (hproj k).2, RingHom.mem_ker, map_sub, sub_eq_zero]
      rfl⟩
    exact {}
  exact ⟨hnt, hchar, hperf, hreg, hcomp, hproj⟩

end PrismLimitAndPerfection

section LiftFaithfullyFlat

variable {p : ℕ} [Fact p.Prime]

private lemma tensorQuotMod_bijective {R R' T T' : Type u}
    [CommRing R] [CommRing R'] [CommRing T] [CommRing T']
    [Algebra R R'] [Algebra R T] [Algebra T T'] [Algebra R' T'] [Algebra R T']
    [IsScalarTower R R' T'] [IsScalarTower R T T']
    (hqR : Function.Surjective (algebraMap R R'))
    (hqT : Function.Surjective (algebraMap T T'))
    (hkerT : RingHom.ker (algebraMap T T') = (RingHom.ker (algebraMap R R')).map (algebraMap R T))
    (M : Type u) [AddCommGroup M] [Module R M] [Module R' M] [IsScalarTower R R' M] :
    let fwd : M ⊗[R] T →ₗ[R] M ⊗[R'] T' :=
      TensorProduct.lift
        { toFun := fun m ↦
            { toFun := fun t ↦ m ⊗ₜ[R'] algebraMap T T' t
              map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
              map_smul' := fun r t ↦ by
                dsimp only [RingHom.id_apply]
                rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R T T',
                  IsScalarTower.algebraMap_apply R R' T', ← Algebra.smul_def,
                  TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                  IsScalarTower.algebraMap_smul, ← TensorProduct.smul_tmul'] }
          map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul m₁ m₂ _
          map_smul' := fun r m ↦ LinearMap.ext fun t ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              TensorProduct.smul_tmul'] }
    Function.Bijective fwd := by
  dsimp only
  let fwd : M ⊗[R] T →ₗ[R] M ⊗[R'] T' :=
    TensorProduct.lift
      { toFun := fun m ↦
          { toFun := fun t ↦ m ⊗ₜ[R'] algebraMap T T' t
            map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
            map_smul' := fun r t ↦ by
              dsimp only [RingHom.id_apply]
              rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R T T',
                IsScalarTower.algebraMap_apply R R' T', ← Algebra.smul_def,
                TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                IsScalarTower.algebraMap_smul, ← TensorProduct.smul_tmul'] }
        map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul m₁ m₂ _
        map_smul' := fun r m ↦ LinearMap.ext fun t ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            TensorProduct.smul_tmul'] }

  let instModR' : Module R' (M ⊗[R] T) := TensorProduct.leftModule
  have hkill : ∀ (m : M) (x : T), x ∈ RingHom.ker (algebraMap T T') →
      ∀ y : T, m ⊗ₜ[R] (y * x) = 0 := by
    intro m x hx
    rw [hkerT] at hx
    refine Submodule.span_induction (p := fun z _ ↦ ∀ y : T, m ⊗ₜ[R] (y * z) = 0)
      ?_ (fun y ↦ by rw [mul_zero, TensorProduct.tmul_zero])
      (fun a b _ _ ha hb y ↦ by rw [mul_add, TensorProduct.tmul_add, ha y, hb y, add_zero])
      (fun a b _ hb y ↦ by rw [smul_eq_mul, ← mul_assoc]; exact hb (y * a)) hx
    rintro _ ⟨r, hr, rfl⟩ y
    change algebraMap R R' r = 0 at hr
    rw [mul_comm y (algebraMap R T r), ← Algebra.smul_def, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', ← IsScalarTower.algebraMap_smul R' r m, hr, zero_smul,
      TensorProduct.zero_tmul]
  have hwell : ∀ (m : M) (t₁ t₂ : T), algebraMap T T' t₁ = algebraMap T T' t₂ →
      m ⊗ₜ[R] t₁ = m ⊗ₜ[R] t₂ := by
    intro m t₁ t₂ h12
    have hdiff : t₁ - t₂ ∈ RingHom.ker (algebraMap T T') := by
      rw [RingHom.mem_ker, map_sub, h12, sub_self]
    have h0 := hkill m (t₁ - t₂) hdiff 1
    rw [one_mul, TensorProduct.tmul_sub, sub_eq_zero] at h0
    exact h0
  let liftT (t' : T') : T := Classical.choose (hqT t')
  have hliftT (t' : T') : algebraMap T T' (liftT t') = t' := Classical.choose_spec (hqT t')
  let bwd : M ⊗[R'] T' →ₗ[R'] M ⊗[R] T :=
    TensorProduct.lift
      { toFun := fun m ↦
          { toFun := fun t' ↦ m ⊗ₜ[R] liftT t'
            map_add' := fun t₁' t₂' ↦ by
              rw [← TensorProduct.tmul_add]
              exact hwell m _ _ (by rw [map_add, hliftT, hliftT, hliftT])
            map_smul' := fun r' t' ↦ by
              obtain ⟨r, rfl⟩ := hqR r'
              have h1 : m ⊗ₜ[R] liftT (algebraMap R R' r • t') = m ⊗ₜ[R] (r • liftT t') :=
                hwell m _ _ (by
                  rw [hliftT, Algebra.smul_def, Algebra.smul_def, map_mul,
                    ← IsScalarTower.algebraMap_apply R T T',
                    IsScalarTower.algebraMap_apply R R' T', hliftT])
              rw [h1, TensorProduct.tmul_smul]
              change (r • m) ⊗ₜ[R] liftT t' = (algebraMap R R' r • m) ⊗ₜ[R] liftT t'
              rw [IsScalarTower.algebraMap_smul] }
        map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t' ↦ TensorProduct.add_tmul m₁ m₂ _
        map_smul' := fun r' m ↦ LinearMap.ext fun t' ↦ by
          change (r' • m) ⊗ₜ[R] liftT t' = r' • (m ⊗ₜ[R] liftT t')
          rfl }
  refine Function.bijective_iff_has_inverse.mpr ⟨bwd, fun x ↦ ?_, fun y ↦ ?_⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul m t =>
      change m ⊗ₜ[R] liftT (algebraMap T T' t) = m ⊗ₜ[R] t
      exact hwell m _ _ (hliftT _)
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  · induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul m t' =>
      change m ⊗ₜ[R'] algebraMap T T' (liftT t') = m ⊗ₜ[R'] t'
      rw [hliftT]
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

lemma flat_mod_pow_of_flat_mod_one {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A']
    {t : A} (hAt : IsSMulRegular A t) (hA't : IsSMulRegular A' (algebraMap A A' t))
    (hflat1 : Module.Flat (A ⧸ Ideal.span {t})
      (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) :
    ∀ N : ℕ, Module.Flat (A ⧸ Ideal.span {t ^ N})
      (A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) := by
  intro N
  induction N with
  | zero =>
    have h1 : Ideal.span {t ^ 0} = (⊤ : Ideal A) := by
      rw [pow_zero, Ideal.span_singleton_one]
    have : Subsingleton (A ⧸ Ideal.span {t ^ 0}) := Ideal.Quotient.subsingleton_iff.mpr h1
    exact Module.Flat.iff_rTensor_injective'.mpr fun I ↦
      have : Subsingleton (I ⊗[A ⧸ Ideal.span {t ^ 0}]
          (A' ⧸ (Ideal.span {t ^ 0}).map (algebraMap A A'))) :=
        Module.subsingleton (A ⧸ Ideal.span {t ^ 0}) _
      Function.injective_of_subsingleton _
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [show (0 : ℕ) + 1 = 1 from rfl, pow_one]
      exact hflat1

    let R := A ⧸ Ideal.span {t ^ (k + 1)}
    let R' := A ⧸ Ideal.span {t ^ k}
    let R₀ := A ⧸ Ideal.span {t}
    let T := A' ⧸ (Ideal.span {t ^ (k + 1)}).map (algebraMap A A')
    let T' := A' ⧸ (Ideal.span {t ^ k}).map (algebraMap A A')
    let T₀ := A' ⧸ (Ideal.span {t}).map (algebraMap A A')
    have hmap_span (m : ℕ) : (Ideal.span {t ^ m}).map (algebraMap A A') =
        Ideal.span {algebraMap A A' t ^ m} := by
      rw [Ideal.map_span, Set.image_singleton, map_pow]
    have hmap_span1 : (Ideal.span {t}).map (algebraMap A A') = Ideal.span {algebraMap A A' t} := by
      rw [Ideal.map_span, Set.image_singleton]
    let qR : R →+* R' := Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t (Nat.le_succ k)))
    let qR₀ : R →+* R₀ := Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self t (Nat.succ_ne_zero k)))
    let qT : T →+* T' := Ideal.Quotient.factor
      (Ideal.map_mono (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t (Nat.le_succ k))))
    let qT₀ : T →+* T₀ := Ideal.Quotient.factor
      (Ideal.map_mono
        (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self t (Nat.succ_ne_zero k))))
    let _ : Algebra R R' := qR.toAlgebra
    let _ : Algebra R R₀ := qR₀.toAlgebra
    let _ : Algebra T T' := qT.toAlgebra
    let _ : Algebra T T₀ := qT₀.toAlgebra
    let _ : Algebra R T' := (qT.comp (algebraMap R T)).toAlgebra
    let _ : Algebra R T₀ := (qT₀.comp (algebraMap R T)).toAlgebra
    have _ : IsScalarTower R R' T' := IsScalarTower.of_algebraMap_eq fun r ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r; rfl
    have _ : IsScalarTower R R₀ T₀ := IsScalarTower.of_algebraMap_eq fun r ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r; rfl
    have _ : IsScalarTower R T T' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have _ : IsScalarTower R T T₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

    let mR : R₀ →ₗ[R] R :=
      { toFun := Quotient.lift
          (fun a : A ↦ Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k * a))
          fun a b hab ↦ by
            have hsub : a - b ∈ Ideal.span {t} := (Ideal.span {t}).quotientRel_def.mp hab
            obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hsub
            apply Ideal.Quotient.eq.mpr
            rw [← mul_sub, hc, ← mul_assoc, ← pow_succ]
            exact Ideal.mul_mem_right c _ (Ideal.subset_span rfl)
        map_add' := fun x y ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk _ (t ^ k * (a + b)) =
            Ideal.Quotient.mk _ (t ^ k * a) + Ideal.Quotient.mk _ (t ^ k * b)
          rw [mul_add, map_add]
        map_smul' := fun r x ↦ by
          obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk _ (t ^ k * (c * a)) =
            Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ (t ^ k * a)
          rw [← map_mul]; congr 1; ring }
    have hmR_inj : Function.Injective mR := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k * a) =
        Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k * b) at hxy
      rw [← sub_eq_zero, ← map_sub, ← mul_sub, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton] at hxy
      obtain ⟨c, hc⟩ := hxy
      rw [pow_succ, mul_assoc] at hc
      have hab : a - b = t * c := hAt.pow k (by simpa only [smul_eq_mul] using hc)
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, hab⟩)
    let mT : T₀ →ₗ[R] T :=
      { toFun := Quotient.lift (fun a : A' ↦ Ideal.Quotient.mk _ (algebraMap A A' t ^ k * a))
          fun a b hab ↦ by
            have hsub : a - b ∈ Ideal.span {algebraMap A A' t} := by
              rw [← hmap_span1]
              exact ((Ideal.span {t}).map (algebraMap A A')).quotientRel_def.mp hab
            obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hsub
            apply Ideal.Quotient.eq.mpr
            rw [hmap_span, ← mul_sub, hc, ← mul_assoc, ← pow_succ]
            exact Ideal.mul_mem_right c _ (Ideal.subset_span rfl)
        map_add' := fun x y ↦ by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * (a + b)) =
            Ideal.Quotient.mk _ (algebraMap A A' t ^ k * a) +
            Ideal.Quotient.mk _ (algebraMap A A' t ^ k * b)
          rw [mul_add, map_add]
        map_smul' := fun r x ↦ by
          obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          dsimp only [RingHom.id_apply]
          rw [Algebra.smul_def, Algebra.smul_def]
          change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * (algebraMap A A' c * a)) =
            Ideal.Quotient.mk _ (algebraMap A A' c) *
              Ideal.Quotient.mk _ (algebraMap A A' t ^ k * a)
          rw [← map_mul]; congr 1; ring }
    have hmT_inj : Function.Injective mT := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * a) =
        Ideal.Quotient.mk _ (algebraMap A A' t ^ k * b) at hxy
      rw [← sub_eq_zero, ← map_sub, ← mul_sub, Ideal.Quotient.eq_zero_iff_mem, hmap_span,
        Ideal.mem_span_singleton] at hxy
      obtain ⟨c, hc⟩ := hxy
      rw [pow_succ, mul_assoc] at hc
      have hab : a - b = algebraMap A A' t * c := hA't.pow k (by simpa only [smul_eq_mul] using hc)
      exact Ideal.Quotient.eq.mpr (by rw [hmap_span1]; exact Ideal.mem_span_singleton.mpr ⟨c, hab⟩)

    have hker_qT : RingHom.ker (algebraMap T T') =
        (RingHom.ker (algebraMap R R')).map (algebraMap R T) := by
      apply le_antisymm
      · intro x hx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [RingHom.mem_ker] at hx
        change Ideal.Quotient.mk _ a = 0 at hx
        rw [Ideal.Quotient.eq_zero_iff_mem, hmap_span, Ideal.mem_span_singleton] at hx
        obtain ⟨c, rfl⟩ := hx
        have htk : Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k) ∈
            RingHom.ker (algebraMap R R') := by
          rw [RingHom.mem_ker]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        have hmem := Ideal.mem_map_of_mem (algebraMap R T) htk
        have heq : Ideal.Quotient.mk _ (algebraMap A A' t ^ k * c) =
            Ideal.Quotient.mk _ c * algebraMap R T (Ideal.Quotient.mk _ (t ^ k)) := by
          change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * c) =
            Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ (algebraMap A A' (t ^ k))
          rw [map_pow, ← map_mul, mul_comm]
        rw [heq]
        exact Ideal.mul_mem_left _ _ hmem
      · rw [Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, RingHom.mem_ker, ← IsScalarTower.algebraMap_apply R T T',
          IsScalarTower.algebraMap_apply R R' T', RingHom.mem_ker.mp hr, map_zero]
    have hker_qT₀ : RingHom.ker (algebraMap T T₀) =
        (RingHom.ker (algebraMap R R₀)).map (algebraMap R T) := by
      apply le_antisymm
      · intro x hx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [RingHom.mem_ker] at hx
        change Ideal.Quotient.mk _ a = 0 at hx
        rw [Ideal.Quotient.eq_zero_iff_mem, hmap_span1, Ideal.mem_span_singleton] at hx
        obtain ⟨c, rfl⟩ := hx
        have ht1 : Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) t ∈
            RingHom.ker (algebraMap R R₀) := by
          rw [RingHom.mem_ker]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        have hmem := Ideal.mem_map_of_mem (algebraMap R T) ht1
        have heq : Ideal.Quotient.mk _ (algebraMap A A' t * c) =
            Ideal.Quotient.mk _ c * algebraMap R T (Ideal.Quotient.mk _ t) := by
          change Ideal.Quotient.mk _ (algebraMap A A' t * c) =
            Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ (algebraMap A A' t)
          rw [← map_mul, mul_comm]
        rw [heq]
        exact Ideal.mul_mem_left _ _ hmem
      · rw [Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, RingHom.mem_ker, ← IsScalarTower.algebraMap_apply R T T₀,
          IsScalarTower.algebraMap_apply R R₀ T₀, RingHom.mem_ker.mp hr, map_zero]
    have hqR_surj : Function.Surjective (algebraMap R R') := Ideal.Quotient.factor_surjective _
    have hqR₀_surj : Function.Surjective (algebraMap R R₀) := Ideal.Quotient.factor_surjective _
    have hqT_surj : Function.Surjective (algebraMap T T') := Ideal.Quotient.factor_surjective _
    have hqT₀_surj : Function.Surjective (algebraMap T T₀) := Ideal.Quotient.factor_surjective _

    refine Module.Flat.iff_rTensor_injective'.mpr fun I ↦ ?_

    let I' : Ideal R' := I.map qR
    let J : Ideal R₀ :=
      { carrier := { a : R₀ | mR a ∈ I }
        add_mem' := fun ha hb ↦ by change mR _ ∈ I; rw [map_add]; exact I.add_mem ha hb
        zero_mem' := by change mR 0 ∈ I; rw [map_zero]; exact I.zero_mem
        smul_mem' := fun r₀ a ha ↦ by
          obtain ⟨r, rfl⟩ := hqR₀_surj r₀
          change mR _ ∈ I
          rw [IsScalarTower.algebraMap_smul, map_smul]
          exact I.smul_mem r ha }
    let f : J →ₗ[R] I :=
      { toFun := fun a ↦ ⟨mR a.1, a.2⟩
        map_add' := fun a b ↦ Subtype.ext (map_add mR a.1 b.1)
        map_smul' := fun r a ↦ Subtype.ext (map_smul mR r a.1) }
    let g : I →ₗ[R] I' :=
      { toFun := fun x ↦ ⟨qR x.1, Ideal.mem_map_of_mem qR x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add qR x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (by
          change qR (r * x.1) = qR r * qR x.1; rw [map_mul]) }
    have hg_surj : Function.Surjective g := by
      intro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective qR hqR_surj).mp hy
      exact ⟨⟨x, hx⟩, rfl⟩
    have hfg_exact : Function.Exact f g := by
      intro ⟨x, hx⟩
      constructor
      · intro hgx
        have hq0 : qR x = 0 := congrArg Subtype.val hgx
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) a = 0 at hq0
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
        exact ⟨⟨Ideal.Quotient.mk (Ideal.span {t}) b, hx⟩, Subtype.ext rfl⟩
      · rintro ⟨⟨a, ha⟩, heq⟩
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hx_eq : x = Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) (t ^ k * b) :=
          (congrArg Subtype.val heq).symm
        apply Subtype.ext
        change qR x = 0
        rw [hx_eq]
        change Ideal.Quotient.mk (Ideal.span {t ^ k}) (t ^ k * b) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right b _ (Ideal.subset_span rfl))
    have htexact : Function.Exact (f.rTensor T) (g.rTensor T) :=
      rTensor_exact T hfg_exact hg_surj

    let φ : I ⊗[R] T →ₗ[R] T := (TensorProduct.lid R T).toLinearMap.comp (I.subtype.rTensor T)
    let ψJ : J ⊗[R] T →ₗ[R] J ⊗[R₀] T₀ :=
      TensorProduct.lift
        { toFun := fun a ↦
            { toFun := fun t ↦ a ⊗ₜ[R₀] algebraMap T T₀ t
              map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
              map_smul' := fun r t ↦ by
                simp only [RingHom.id_apply]
                rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R T T₀,
                  IsScalarTower.algebraMap_apply R R₀ T₀, ← Algebra.smul_def,
                  TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul] }
          map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul m₁ m₂ _
          map_smul' := fun r m ↦ LinearMap.ext fun t ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              TensorProduct.smul_tmul'] }
    let ψI' : I' ⊗[R] T →ₗ[R] I' ⊗[R'] T' :=
      TensorProduct.lift
        { toFun := fun a ↦
            { toFun := fun t ↦ a ⊗ₜ[R'] algebraMap T T' t
              map_add' := fun t₁ t₂ ↦ by rw [map_add, TensorProduct.tmul_add]
              map_smul' := fun r t ↦ by
                simp only [RingHom.id_apply]
                rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R T T',
                  IsScalarTower.algebraMap_apply R R' T', ← Algebra.smul_def,
                  TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul] }
          map_add' := fun m₁ m₂ ↦ LinearMap.ext fun t ↦ TensorProduct.add_tmul m₁ m₂ _
          map_smul' := fun r m ↦ LinearMap.ext fun t ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              TensorProduct.smul_tmul'] }
    let α : J ⊗[R] T →ₗ[R] T₀ :=
      (((TensorProduct.lid R₀ T₀).toLinearMap.comp (J.subtype.rTensor T₀)).restrictScalars R).comp
        ψJ
    let β : I' ⊗[R] T →ₗ[R] T' :=
      (((TensorProduct.lid R' T').toLinearMap.comp (I'.subtype.rTensor T')).restrictScalars R).comp
        ψI'
    have hα_inj : Function.Injective α := by
      have hψJ := (tensorQuotMod_bijective hqR₀_surj hqT₀_surj hker_qT₀ J).1
      have hflat0 := (Module.Flat.iff_rTensor_injective'.mp hflat1) J
      exact ((TensorProduct.lid R₀ T₀).injective.comp hflat0).comp hψJ
    have hβ_inj : Function.Injective β := by
      have hψI' := (tensorQuotMod_bijective hqR_surj hqT_surj hker_qT I').1
      have hflatk := (Module.Flat.iff_rTensor_injective'.mp ih) I'
      exact ((TensorProduct.lid R' T').injective.comp hflatk).comp hψI'

    have hsq1 : ∀ y : J ⊗[R] T, mT (α y) = φ (f.rTensor T y) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a x =>
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a.1
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
        have ha : a.1 = Ideal.Quotient.mk (Ideal.span {t}) b := hb.symm
        change mT (a.1 • algebraMap T T₀ (Ideal.Quotient.mk _ c)) =
          mR a.1 • Ideal.Quotient.mk _ c
        rw [ha, Algebra.smul_def, Algebra.smul_def]
        change Ideal.Quotient.mk _ (algebraMap A A' t ^ k * (algebraMap A A' b * c)) =
          Ideal.Quotient.mk _ (algebraMap A A' (t ^ k * b)) * Ideal.Quotient.mk _ c
        rw [← map_mul]
        congr 1
        rw [map_mul, map_pow, mul_assoc]
      | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
    have hsq2 : ∀ z : I ⊗[R] T, qT (φ z) = β (g.rTensor T z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a x =>
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a.1
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
        have ha : a.1 = Ideal.Quotient.mk (Ideal.span {t ^ (k + 1)}) b := hb.symm
        change qT (a.1 • Ideal.Quotient.mk _ c) =
          qR a.1 • qT (Ideal.Quotient.mk _ c)
        rw [ha, Algebra.smul_def, Algebra.smul_def]
        change qT (Ideal.Quotient.mk _ (algebraMap A A' b) * Ideal.Quotient.mk _ c) =
          Ideal.Quotient.mk _ (algebraMap A A' b) * Ideal.Quotient.mk _ c
        rw [map_mul]; rfl
      | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]

    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      have hβ0 : β (g.rTensor T z) = 0 := by rw [← hsq2, hz, map_zero]
      have hg0 : g.rTensor T z = 0 := hβ_inj (hβ0.trans (map_zero β).symm)
      obtain ⟨y, rfl⟩ := (htexact z).mp hg0
      have hm0 : mT (α y) = 0 := by rw [hsq1, hz]
      have hα0 : α y = 0 := hmT_inj (hm0.trans (map_zero mT).symm)
      have hy0 : y = 0 := hα_inj (hα0.trans (map_zero α).symm)
      rw [hy0, map_zero]
    exact fun x₁ x₂ h ↦
      hφ_inj (by dsimp only [φ]; rw [LinearMap.comp_apply, LinearMap.comp_apply, h])

theorem faithfullyFlat_mod_pow_of_faithfullyFlat_mod_one {A A' : Type u} [CommRing A] [CommRing A']
    [Algebra A A'] {t : A} (hAt : IsSMulRegular A t) (hA't : IsSMulRegular A' (algebraMap A A' t))
    (hff1 : Module.FaithfullyFlat (A ⧸ Ideal.span {t})
      (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) :
    ∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {t ^ N})
      (A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) := by
  intro N
  have hflat := flat_mod_pow_of_flat_mod_one hAt hA't hff1.toFlat N
  rcases eq_or_ne N 0 with rfl | hN0
  · have htop : Ideal.span {t ^ 0} = (⊤ : Ideal A) := by rw [pow_zero, Ideal.span_singleton_one]
    have : Subsingleton (A ⧸ Ideal.span {t ^ 0}) := Ideal.Quotient.subsingleton_iff.mpr htop
    refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).mpr ⟨hflat, fun I hI ↦ ?_⟩
    exact (hI (Subsingleton.elim I ⊤)).elim
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).mpr ⟨hflat, fun I hI hIT ↦ ?_⟩
  obtain ⟨m, hm_max, hIm⟩ := Ideal.exists_le_maximal I hI

  have ht_mem : Ideal.Quotient.mk (Ideal.span {t ^ N}) t ∈ m := by
    apply hm_max.isPrime.mem_of_pow_mem N
    rw [← map_pow]
    have h0 : Ideal.Quotient.mk (Ideal.span {t ^ N}) (t ^ N) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [h0]
    exact m.zero_mem
  let qR : (A ⧸ Ideal.span {t ^ N}) →+* (A ⧸ Ideal.span {t}) :=
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self t hN0))
  let qT : (A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) →+*
      (A' ⧸ (Ideal.span {t}).map (algebraMap A A')) :=
    Ideal.Quotient.factor
      (Ideal.map_mono (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self t hN0)))
  let m₀ : Ideal (A ⧸ Ideal.span {t}) := m.map qR
  have hm₀_ne_top : m₀ ≠ ⊤ := by
    intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_map_iff_of_surjective qR
      (Ideal.Quotient.factor_surjective _)] at htop
    obtain ⟨x, hxm, hx1⟩ := htop
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (Ideal.span {t}) a = 1 at hx1
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {t})), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx1
    obtain ⟨c, hc⟩ := hx1
    have h1 : (1 : A ⧸ Ideal.span {t ^ N}) =
        Ideal.Quotient.mk (Ideal.span {t ^ N}) a -
        Ideal.Quotient.mk (Ideal.span {t ^ N}) c * Ideal.Quotient.mk (Ideal.span {t ^ N}) t := by
      rw [← map_mul, ← map_sub, ← map_one (Ideal.Quotient.mk (Ideal.span {t ^ N}))]
      congr 1; linear_combination -hc
    have h1m : (1 : A ⧸ Ideal.span {t ^ N}) ∈ m := by
      rw [h1]; exact m.sub_mem hxm (m.mul_mem_left _ ht_mem)
    exact hm_max.ne_top ((Ideal.eq_top_iff_one m).mpr h1m)

  have h1_mem : (1 : A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) ∈
      I • (⊤ : Submodule (A ⧸ Ideal.span {t ^ N}) _) := by rw [hIT]; trivial
  have h1_m : (1 : A' ⧸ (Ideal.span {t ^ N}).map (algebraMap A A')) ∈
      m • (⊤ : Submodule (A ⧸ Ideal.span {t ^ N}) _) :=
    Submodule.smul_mono_left hIm h1_mem
  have hm₀_top : m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
      (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hqT_1 : qT 1 ∈ m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
        (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) := by
      refine Submodule.smul_induction_on
        (p := fun z ↦ qT z ∈ m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
          (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))))
        h1_m (fun r hr z _ ↦ ?_)
        (fun z₁ z₂ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      have hcomm : qT (r • z) = qR r • qT z := by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [Algebra.smul_def, Algebra.smul_def]
        change qT (Ideal.Quotient.mk _ (algebraMap A A' a) * Ideal.Quotient.mk _ b) =
          Ideal.Quotient.mk _ (algebraMap A A' a) * Ideal.Quotient.mk _ b
        rw [map_mul]; rfl
      rw [hcomm]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem qR hr) trivial
    rw [map_one] at hqT_1
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmul_mem : ∀ z ∈ m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
        (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))),
        Ideal.Quotient.mk _ b * z ∈ m₀ • (⊤ : Submodule (A ⧸ Ideal.span {t})
          (A' ⧸ (Ideal.span {t}).map (algebraMap A A'))) := by
      intro z hz
      refine Submodule.smul_induction_on hz
        (fun r₀ hr₀ w _ ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      rw [Algebra.smul_def r₀ w, mul_left_comm, ← Algebra.smul_def r₀ (Ideal.Quotient.mk _ b * w)]
      exact Submodule.smul_mem_smul hr₀ trivial
    simpa only [mul_one] using hmul_mem 1 hqT_1
  exact ((Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).mp hff1).2 m₀ hm₀_ne_top hm₀_top

end LiftFaithfullyFlat

end DirectSummand
end

section
-- perfect complete
open Ideal MvPolynomial
open scoped nonZeroDivisors

universe u

namespace DirectSummand

section AndreLemmaMain

variable {p : ℕ} [Fact p.Prime]


set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem exists_perfect_complete_of_prismBase {S₀ B : Type u} [CommRing S₀] [CharP S₀ p]
    [PerfectRing S₀ p] [CommRing B] [CharP B p] [Algebra S₀ B] {ξ₀ : S₀}
    (hR₀_nt : Nontrivial (S₀ ⧸ Ideal.span {ξ₀}))
    (hξ₀_reg : IsSMulRegular S₀ ξ₀)
    (hB_reg : IsSMulRegular B (algebraMap S₀ B ξ₀))
    (hB_ff1 : Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀})
      (B ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ B))) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Nontrivial S) (_ : CharP S p) (_ : PerfectRing S p)
      (toS : B →+* S),
      let ι_S : S₀ →+* S := toS.comp (algebraMap S₀ B)
      let _ : Algebra S₀ S := ι_S.toAlgebra
      IsSMulRegular S (ι_S ξ₀) ∧
      IsAdicComplete (Ideal.span {ι_S ξ₀}) S ∧
      Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀})
        (S ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ S)) := by
  let ι_B : S₀ →+* B := algebraMap S₀ B
  have hB_ff_all : ∀ N : ℕ, Module.FaithfullyFlat (S₀ ⧸ Ideal.span {ξ₀ ^ N})
      (B ⧸ (Ideal.span {ξ₀ ^ N}).map ι_B) :=
    faithfullyFlat_mod_pow_of_faithfullyFlat_mod_one hξ₀_reg hB_reg hB_ff1
  let S₁ := ColimPerf p B
  let t₁ : S₁ := colimPerfOf (p := p) 0 (ι_B ξ₀)
  have hS₁_reg : IsSMulRegular S₁ t₁ := colimPerf_regular (p := p) hB_reg
  let R₀ := S₀ ⧸ Ideal.span {ξ₀}
  let G (n : ℕ) := B ⧸ Ideal.span {ι_B ξ₀ ^ (p ^ n)}
  let frobS₀Pow (n : ℕ) : S₀ ≃+* S₀ :=
    (_root_.frobeniusEquiv S₀ p).trans^[n] (RingEquiv.refl S₀)
  have hfrobS₀Pow_apply : ∀ (n : ℕ) (s : S₀), frobS₀Pow n s = s ^ (p ^ n) := by
    intro n
    induction n with
    | zero => intro s; simp [frobS₀Pow]
    | succ n ih =>
      intro s
      have hstep : frobS₀Pow (n + 1) s = frobS₀Pow n (s ^ p) := by
        simp [frobS₀Pow, Function.iterate_succ_apply', frobenius_def]
      rw [hstep, ih, ← pow_mul, mul_comm, ← pow_succ]
  let algR₀G (n : ℕ) : Algebra R₀ (G n) :=
    (Ideal.Quotient.lift (Ideal.span {ξ₀})
      ((Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ n)})).comp
        (ι_B.comp (frobS₀Pow n).toRingHom))
      fun s hs ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hs
        change Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ n)})
          (ι_B (frobS₀Pow n (ξ₀ * c))) = 0
        rw [hfrobS₀Pow_apply, mul_pow, map_mul, map_pow, map_mul,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl :
            ι_B ξ₀ ^ p ^ n ∈ Ideal.span {ι_B ξ₀ ^ p ^ n}), zero_mul]).toAlgebra
  have hG_trans_well (i j : ℕ) (hij : i ≤ j) :
      ∀ b ∈ Ideal.span {ι_B ξ₀ ^ (p ^ i)},
        Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ j)})
          (frobTrans (p := p) i j hij b) = 0 := by
    intro b hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
    rw [frobTrans_apply, mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hij]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  let fG (i j : ℕ) (hij : i ≤ j) : G i →ₐ[R₀] G j :=
    let _ := algR₀G i; let _ := algR₀G j
    AlgHom.mk' (Ideal.Quotient.lift (Ideal.span {ι_B ξ₀ ^ (p ^ i)})
      ((Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ j)})).comp (frobTrans (p := p) i j hij))
      (hG_trans_well i j hij)) fun r₀ x ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r₀
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [Algebra.smul_def, Algebra.smul_def]
        change Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ j)})
            (frobTrans (p := p) i j hij (ι_B (frobS₀Pow i s) * b)) =
          Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ j)})
            (ι_B (frobS₀Pow j s)) *
          Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ j)}) (frobTrans (p := p) i j hij b)
        rw [map_mul, map_mul, frobTrans_apply, hfrobS₀Pow_apply, hfrobS₀Pow_apply]
        have hs : ι_B (s ^ p ^ i) ^ p ^ (j - i) = ι_B (s ^ p ^ j) := by
          rw [← map_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hij]
        rw [hs]
  have hDirG : DirectedSystem G (fun i j h ↦ fG i j h) :=
    { map_self := fun i x ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ i)})
            (frobTrans (p := p) i i le_rfl b) =
          Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ i)}) b
        rw [frobTrans_apply, Nat.sub_self, pow_zero, pow_one]
      map_map := fun k j i hij hjk x ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ k)})
            (frobTrans (p := p) j k hjk (frobTrans (p := p) i j hij b)) =
          Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ k)})
            (frobTrans (p := p) i k (hij.trans hjk) b)
        rw [frobTrans_apply, frobTrans_apply, frobTrans_apply, ← pow_mul, ← pow_add, add_comm,
          Nat.sub_add_sub_cancel hjk hij] }
  have hG_ff (n : ℕ) : let _ := algR₀G n; Module.FaithfullyFlat R₀ (G n) := by
    let _ := algR₀G n
    let eR : (S₀ ⧸ Ideal.span {ξ₀ ^ (p ^ n)}) ≃+* R₀ :=
      (Ideal.quotientEquiv (Ideal.span {ξ₀}) (Ideal.span {ξ₀ ^ (p ^ n)}) (frobS₀Pow n) (by
        rw [Ideal.map_span, Set.image_singleton]
        change Ideal.span {ξ₀ ^ (p ^ n)} = Ideal.span {frobS₀Pow n ξ₀}
        rw [hfrobS₀Pow_apply])).symm
    let eS : (B ⧸ (Ideal.span {ξ₀ ^ (p ^ n)}).map ι_B) ≃+* G n :=
      Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton, map_pow])
    refine faithfullyFlat_of_ringEquiv eR eS (fun r ↦ ?_) (hB_ff_all (p ^ n))
    obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨s, rfl⟩ := (frobS₀Pow n).surjective s'
    have heR : eR (Ideal.Quotient.mk (Ideal.span {ξ₀ ^ (p ^ n)}) (frobS₀Pow n s)) =
        Ideal.Quotient.mk (Ideal.span {ξ₀}) s := by
      apply eR.symm.injective
      rw [eR.symm_apply_apply]
      rfl
    rw [heR]
    rfl
  have hG_flat (n : ℕ) : let _ := algR₀G n; Module.Flat R₀ (G n) := (hG_ff n).toFlat
  let D := Ring.DirectLimit G (fun i j h ↦ (fG i j h).toRingHom)
  let _ : Algebra R₀ D := ringDirectLimitAlgebra G fG
  have hD_flat : Module.Flat R₀ D := flat_ringDirectLimit G fG
  have hD_ff : Module.FaithfullyFlat R₀ D := by
    refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal R₀ D).mpr
      ⟨hD_flat, fun I hI hIT ↦ ?_⟩
    have h1 : (1 : D) ∈ I • (⊤ : Submodule R₀ D) := by rw [hIT]; trivial
    have hex : ∃ (l : ℕ) (r : Fin l → R₀) (x : Fin l → D),
        (∀ a, r a ∈ I) ∧ (1 : D) = ∑ a : Fin l, r a • x a := by
      refine Submodule.smul_induction_on h1 ?_ ?_
      · intro r hr x _
        exact ⟨1, fun _ ↦ r, fun _ ↦ x, fun _ ↦ hr, by simp⟩
      · rintro _ _ ⟨l₁, r₁, x₁, hr₁, h₁⟩ ⟨l₂, r₂, x₂, hr₂, h₂⟩
        refine ⟨l₁ + l₂, Fin.append r₁ r₂, Fin.append x₁ x₂, fun a ↦ ?_, ?_⟩
        · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a
          · simpa using hr₁ i
          · simpa using hr₂ j
        · rw [Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right, ← h₁, ← h₂]
    obtain ⟨l, r, x, hr, h1_eq⟩ := hex
    obtain ⟨i, y, hy⟩ := ringDirectLimit_exists_common_stage G fG x
    have hzero : Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) i
        (1 - ∑ a : Fin l, let _ := algR₀G i; r a • y a) = 0 := by
      rw [map_sub, map_one, map_sum]
      simp_rw [ringDirectLimit_of_smul G fG i, hy, ← h1_eq, sub_self]
    obtain ⟨j, hij, hj⟩ := Ring.DirectLimit.of.zero_exact hzero
    let _ := algR₀G j
    have h1_Gj : (1 : G j) ∈ I • (⊤ : Submodule R₀ (G j)) := by
      have hj' : (1 : G j) = ∑ a : Fin l, r a • fG i j hij (y a) := by
        have : fG i j hij (1 - ∑ a : Fin l, let _ := algR₀G i; r a • y a) = 0 := hj
        rw [map_sub, map_one, map_sum] at this
        simp_rw [map_smul] at this
        exact sub_eq_zero.mp this
      rw [hj']
      exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem_smul (hr a) trivial
    have hGj_top : I • (⊤ : Submodule R₀ (G j)) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hmul_mem : ∀ w ∈ I • (⊤ : Submodule R₀ (G j)),
          z * w ∈ I • (⊤ : Submodule R₀ (G j)) := by
        intro w hw
        refine Submodule.smul_induction_on hw (fun r hr u _ ↦ ?_)
          (fun w₁ w₂ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
        rw [Algebra.smul_def r u, mul_left_comm, ← Algebra.smul_def r (z * u)]
        exact Submodule.smul_mem_smul hr trivial
      simpa only [mul_one] using hmul_mem 1 h1_Gj
    exact ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R₀ (G j)).mp (hG_ff j)).2 I hI hGj_top

  let S₁ToD : S₁ →+* D :=
    Ring.DirectLimit.lift (fun _ : ℕ ↦ B) (fun i j h ↦ frobTrans (p := p) i j h) D
      (fun n ↦ (Ring.DirectLimit.of G (fun i j h ↦ (fG i j h).toRingHom) n).comp
        (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ n)})))
      fun i j hij b ↦ by
        change Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) j
            ((fG i j hij) (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ i)}) b)) =
          Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) i
            (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ i)}) b)
        exact Ring.DirectLimit.of_f (G := G) (f := fun a b h ↦ (fG a b h).toRingHom) hij _
  let qS₁ToD : S₁ ⧸ Ideal.span {t₁} →+* D :=
    Ideal.Quotient.lift (Ideal.span {t₁}) S₁ToD fun x hx ↦ by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul]
      have ht0 : S₁ToD t₁ = 0 := by
        have h1 : S₁ToD (colimPerfOf (p := p) 0 (ι_B ξ₀)) =
            Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) 0
              (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ 0)}) (ι_B ξ₀)) :=
          Ring.DirectLimit.lift_of _ _ _ _ _
        have hmk0 : Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ 0)}) (ι_B ξ₀) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (by rw [pow_zero, pow_one]; exact Ideal.subset_span rfl)
        change S₁ToD (colimPerfOf (p := p) 0 (ι_B ξ₀)) = 0
        rw [h1, hmk0, map_zero]
      rw [ht0, zero_mul]
  let DToqS₁ : D →+* S₁ ⧸ Ideal.span {t₁} :=
    Ring.DirectLimit.lift G (fun i j h ↦ (fG i j h).toRingHom) (S₁ ⧸ Ideal.span {t₁})
      (fun n ↦ Ideal.Quotient.lift (Ideal.span {ι_B ξ₀ ^ (p ^ n)})
        ((Ideal.Quotient.mk (Ideal.span {t₁})).comp (colimPerfOf (p := p) n))
        fun b hb ↦ by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
          rw [RingHom.comp_apply, map_mul, map_mul]
          have ht_n : colimPerfOf (p := p) n (ι_B ξ₀ ^ (p ^ n)) = t₁ := by
            have := Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
              (f := fun a b h ↦ frobTrans (p := p) a b h) (Nat.zero_le n) (ι_B ξ₀)
            rw [frobTrans_apply, Nat.sub_zero] at this
            exact this
          rw [ht_n, Ideal.Quotient.mk_singleton_self, zero_mul])
      fun i j hij x ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (Ideal.span {t₁}) (colimPerfOf (p := p) j
            (frobTrans (p := p) i j hij b)) =
          Ideal.Quotient.mk (Ideal.span {t₁}) (colimPerfOf (p := p) i b)
        congr 1
        exact Ring.DirectLimit.of_f (G := fun _ : ℕ ↦ B)
          (f := fun a b h ↦ frobTrans (p := p) a b h) hij b
  let eS₁D : S₁ ⧸ Ideal.span {t₁} ≃+* D :=
    RingEquiv.ofRingHom qS₁ToD DToqS₁
      (RingHom.ext fun x ↦ by
        obtain ⟨n, y, rfl⟩ := Ring.DirectLimit.exists_of x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        change qS₁ToD (DToqS₁ (Ring.DirectLimit.of G _ n (Ideal.Quotient.mk _ b))) = _
        have h1 : DToqS₁ (Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) n
            (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ n)}) b)) =
            Ideal.Quotient.mk (Ideal.span {t₁}) (colimPerfOf (p := p) n b) :=
          Ring.DirectLimit.lift_of _ _ _ _ _
        rw [h1]
        change S₁ToD (colimPerfOf (p := p) n b) = _
        exact Ring.DirectLimit.lift_of _ _ _ _ _)
      (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ by
        obtain ⟨n, b, rfl⟩ := Ring.DirectLimit.exists_of x
        change DToqS₁ (S₁ToD (colimPerfOf (p := p) n b)) = _
        have h1 : S₁ToD (colimPerfOf (p := p) n b) =
            Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) n (Ideal.Quotient.mk _ b) :=
          Ring.DirectLimit.lift_of _ _ _ _ _
        rw [h1]
        exact Ring.DirectLimit.lift_of _ _ _ _ _))
  have hD_nt : Nontrivial D := by
    rcases subsingleton_or_nontrivial D with hsub | hnt
    · exfalso
      have hne :=
        ((Module.FaithfullyFlat.iff_flat_and_proper_ideal R₀ D).mp hD_ff).2 ⊥ bot_ne_top
      exact hne (Subsingleton.elim _ _)
    · exact hnt
  have hS₁_mod_nt : Nontrivial (S₁ ⧸ Ideal.span {t₁}) := eS₁D.toEquiv.nontrivial
  have hS₁_nt : Nontrivial S₁ := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne (S₁ ⧸ Ideal.span {t₁})
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨⟨x, y, fun hxy ↦ hab (by rw [hxy])⟩⟩
  obtain ⟨hS₁_charP, hS₁_perf⟩ := colimPerf_perfectRing (p := p) (B := B)

  let S := principalCompletion t₁
  let tS : S := toPrincipalCompletion t₁ t₁
  let toS : B →+* S := (toPrincipalCompletion t₁).comp (colimPerfOf (p := p) 0)
  let _ : Algebra S₀ S := (toS.comp ι_B).toAlgebra
  have hι_S_ξ₀ : algebraMap S₀ S ξ₀ = tS := rfl
  obtain ⟨hS_nt, hS_charP, hS_perf, hS_reg, hS_comp, hS_proj⟩ :=
    principalCompletion_properties (p := p) hS₁_reg
  have heq1 : Ideal.span {t₁ ^ 1} = Ideal.span {t₁} := by rw [pow_one]
  have heqS1 : Ideal.span {tS ^ 1} = (Ideal.span {ξ₀}).map (algebraMap S₀ S) := by
    rw [pow_one, Ideal.map_span, Set.image_singleton, hι_S_ξ₀]
  let eSD : (S ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ S)) ≃+* D :=
    ((Ideal.quotEquivOfEq heqS1.symm).trans
      ((Ideal.quotEquivOfEq (hS_proj 1).2.symm).trans
        (RingHom.quotientKerEquivOfSurjective (hS_proj 1).1))).trans
      ((Ideal.quotEquivOfEq heq1).trans eS₁D)
  have hS_ff : Module.FaithfullyFlat R₀ (S ⧸ (Ideal.span {ξ₀}).map (algebraMap S₀ S)) := by
    refine faithfullyFlat_of_ringEquiv (RingEquiv.refl R₀) eSD.symm (fun r₀ ↦ ?_) hD_ff
    apply eSD.injective
    rw [eSD.apply_symm_apply]
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r₀
    change algebraMap R₀ D (Ideal.Quotient.mk (Ideal.span {ξ₀}) s) =
      eSD (Ideal.Quotient.mk ((Ideal.span {ξ₀}).map (algebraMap S₀ S)) (algebraMap S₀ S s))
    have hR : eSD (Ideal.Quotient.mk ((Ideal.span {ξ₀}).map (algebraMap S₀ S))
        (algebraMap S₀ S s)) =
        Ring.DirectLimit.of G (fun a b h ↦ (fG a b h).toRingHom) 0
          (Ideal.Quotient.mk (Ideal.span {ι_B ξ₀ ^ (p ^ 0)}) (ι_B s)) := by
      change eS₁D (Ideal.Quotient.mk (Ideal.span {t₁}) (colimPerfOf (p := p) 0 (ι_B s))) = _
      change S₁ToD (colimPerfOf (p := p) 0 (ι_B s)) = _
      exact Ring.DirectLimit.lift_of _ _ _ _ _
    rw [hR]
    exact (ringDirectLimit_of_algebraMap G fG 0 (Ideal.Quotient.mk (Ideal.span {ξ₀}) s)).symm
  exact ⟨S, inferInstance, hS_nt, hS_charP, hS_perf, toS, hS_reg, hS_comp, hS_ff⟩

end AndreLemmaMain
end DirectSummand
end

private theorem monomialPerfectoid_H2 : MonomialPerfectoid.H2 := fun p _ ↦ DirectSummand.exists_perfect_complete_of_prismBase (p := p)


/- ### Adapted from proofs/SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R2.H3.R1.H2.R1.H2.R1.H3.lean (import lines dropped; byte-identical duplicates of earlier declarations removed). -/
/-!
部分引理移植自 Google DeepMind Formal Papers 的 PaperLib 和 Tau Ceti，已按当前 Mathlib 版本改写。
Copyright (c) 2026 The PaperLib contributors and the Tau Ceti contributors.
Apache License 2.0. Sources
https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94/PaperLib
https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti
-/

theorem bcm_mem_jacobson {A : Type*} [CommRing A] {x : A} :
    x ∈ Ring.jacobson A ↔ ∀ y : A, IsUnit (x * y + 1) := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot]

section
-- AdicCompletion.Pow
variable {R : Type*} [CommRing R] {I J : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]

theorem IsHausdorff.of_pow_le [IsHausdorff I M] {k : ℕ} (hJI : J ^ k ≤ I) : IsHausdorff J M where
  haus' x hx := IsHausdorff.haus' (I := I) x fun m ↦
    (hx (k * m)).mono (Submodule.smul_mono_left ((pow_mul J k m).le.trans
      (Ideal.pow_right_mono hJI m)))

theorem IsHausdorff.of_le [IsHausdorff I M] (h : J ≤ I) : IsHausdorff J M :=
  .of_pow_le (I := I) ((pow_one J).trans_le h)

theorem IsPrecomplete.of_pow_le_of_pow_le [IsPrecomplete I M] {k l : ℕ} (hJI : J ^ k ≤ I)
    (hIJ : I ^ l ≤ J) : IsPrecomplete J M := by
  have pow_mul_le {A B : Ideal R} {a : ℕ} (h : A ^ a ≤ B) (m : ℕ) : A ^ ((a + 1) * m) ≤ B ^ m :=
    (pow_mul A (a + 1) m).le.trans
      (Ideal.pow_right_mono ((Ideal.pow_le_pow_right a.le_succ).trans h) m)
  refine ⟨fun f hf ↦ ?_⟩

  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun m ↦ f ((k + 1) * m)) fun {m n} hmn ↦
    (hf (Nat.mul_le_mul_left _ hmn)).mono (Submodule.smul_mono_left (pow_mul_le hJI m))
  exact ⟨L, fun m ↦ (hf ((Nat.le_mul_of_pos_left m l.succ_pos).trans
    (Nat.le_mul_of_pos_left _ k.succ_pos))).trans
    ((hL ((l + 1) * m)).mono (Submodule.smul_mono_left (pow_mul_le hIJ m)))⟩

theorem IsAdicComplete.of_pow_le_of_pow_le [IsAdicComplete I M] {k l : ℕ} (hJI : J ^ k ≤ I)
    (hIJ : I ^ l ≤ J) : IsAdicComplete J M where
  toIsHausdorff := .of_pow_le hJI
  toIsPrecomplete := .of_pow_le_of_pow_le hJI hIJ

theorem IsHausdorff.pow [IsHausdorff I M] {n : ℕ} (hn : n ≠ 0) : IsHausdorff (I ^ n) M :=
  .of_le (Ideal.pow_le_self hn)

theorem IsPrecomplete.pow [IsPrecomplete I M] (n : ℕ) : IsPrecomplete (I ^ n) M := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero, Ideal.one_eq_top]
    exact IsPrecomplete.top M
  exact .of_pow_le_of_pow_le (I := I) ((pow_one _).trans_le (Ideal.pow_le_self hn)) le_rfl

theorem IsAdicComplete.pow [IsAdicComplete I M] {n : ℕ} (hn : n ≠ 0) :
    IsAdicComplete (I ^ n) M where
  toIsHausdorff := .pow hn
  toIsPrecomplete := .pow n
end

section
-- AdicCompletion.Principal
open AdicCompletion Finset

variable {R : Type*} [CommRing R] {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]

theorem IsAdicComplete.exists_smodEq_sum_range [IsAdicComplete I M] {r : R} (hr : r ∈ I)
    (c : ℕ → M) : ∃ L : M, ∀ n,
      (∑ j ∈ range n, r ^ j • c j) ≡ L [SMOD (Ideal.span {r} ^ n • ⊤ : Submodule R M)] := by
  let s (k n : ℕ) : M := ∑ j ∈ range n, r ^ j • c (k + j)
  have hc (k : ℕ) : IsAdicCauchy I M (s k) := by
    rw [isAdicCauchy_iff]
    intro n
    rw [SModEq.sub_mem]
    simp only [s, sum_range_succ, sub_add_cancel_left]
    exact Submodule.neg_mem _ (Submodule.smul_mem_smul (Ideal.pow_mem_pow hr n) trivial)

  choose L hL using fun k ↦ IsPrecomplete.prec' (I := I) (s k) (hc k)
  have hsplit (n m : ℕ) : s 0 (n + m) = s 0 n + r ^ n • s n m := by
    simp only [s, sum_range_add, smul_sum, zero_add, pow_add, mul_smul]

  have htail (n : ℕ) : L 0 = s 0 n + r ^ n • L n := by
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro m
    have h := (hL 0 (n + m)).mono
      (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_left m n)))
    rw [hsplit] at h
    exact h.symm.trans ((SModEq.refl (s 0 n)).add ((hL n m).smul (r ^ n)))
  refine ⟨L 0, fun n ↦ ?_⟩
  rw [htail n, SModEq.sub_mem]
  simp only [s, zero_add, sub_add_cancel_left]
  exact Submodule.neg_mem _ (Submodule.smul_mem_smul
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self r) n) trivial)

theorem IsAdicComplete.span_singleton_of_mem [IsAdicComplete I M] {r : R} (hr : r ∈ I) :
    IsAdicComplete (Ideal.span {r}) M where
  toIsHausdorff := IsHausdorff.of_le (I.span_singleton_le_iff_mem.mpr hr)
  toIsPrecomplete := by
    classical
    refine ⟨fun f hf ↦ ?_⟩
    have hd (n : ℕ) : ∃ c : M, r ^ n • c = f (n + 1) - f n := by
      have h := SModEq.sub_mem.mp (hf (Nat.le_succ n)).symm
      simpa only [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and] using h
    choose c hc using hd
    obtain ⟨L, hL⟩ := IsAdicComplete.exists_smodEq_sum_range hr c
    have htel (n : ℕ) : ∑ j ∈ range n, r ^ j • c j = f n - f 0 := by
      simp only [hc]
      exact sum_range_sub f n
    refine ⟨L + f 0, fun n ↦ ?_⟩
    have h := (hL n).add (SModEq.refl (f 0))
    simpa only [htel, sub_add_cancel] using h

theorem IsAdicComplete.span_singleton_of_dvd {π r : R}
    [IsAdicComplete (Ideal.span {π}) M] (h : π ∣ r) :
    IsAdicComplete (Ideal.span {r}) M :=
  .span_singleton_of_mem (Ideal.mem_span_singleton.mpr h)

instance IsAdicComplete.span_singleton_zero : IsAdicComplete (Ideal.span {(0 : R)}) M := by
  rw [Ideal.span_singleton_eq_bot.mpr rfl]
  infer_instance

theorem IsAdicComplete.not_isUnit_of_mem [Nontrivial R] [IsAdicComplete I R] {x : R}
    (hx : x ∈ I) : ¬IsUnit x := fun h ↦
  bot_ne_top <| Ideal.jacobson_eq_top_iff.mp <|
    Ideal.eq_top_of_isUnit_mem _ (by
      simpa only [Ideal.jacobson_bot] using IsAdicComplete.le_jacobson_bot I hx) h
end

section
-- Perfectoid
open Ideal
open scoped nonZeroDivisors

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

class IsIntegralPerfectoid : Prop where

  exists_adic_element : ∃ π : A, π ^ p ∣ (p : A) ∧ IsAdicComplete (span {π}) A

  frobenius_surjective : Function.Surjective fun x : ModP A p ↦ x ^ p

  theta_kernel_principal : ∀ (hp : ¬IsUnit (p : A)) (hc : IsAdicComplete (span {(p : A)}) A),
    letI : Fact (¬IsUnit (p : A)) := ⟨hp⟩
    letI := hc
    (RingHom.ker (WittVector.fontaineTheta A p)).IsPrincipal

namespace IsIntegralPerfectoid

section Basic

variable {p A} [IsIntegralPerfectoid p A]

instance isAdicComplete_span_natCast : IsAdicComplete (span {(p : A)}) A := by
  obtain ⟨π, hπ, hc⟩ := exists_adic_element (p := p) (A := A)
  exact .span_singleton_of_dvd ((dvd_pow_self π (Fact.out : p.Prime).ne_zero).trans hπ)

theorem not_isUnit_natCast [Nontrivial A] : ¬IsUnit (p : A) :=
  IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self (p : A))

theorem isPrincipal_ker_fontaineTheta [Fact ¬IsUnit (p : A)] :
    (RingHom.ker (WittVector.fontaineTheta A p)).IsPrincipal :=
  theta_kernel_principal Fact.out inferInstance

theorem exists_natCast_dvd_sub_pow (x : A) : ∃ y, (p : A) ∣ x - y ^ p := by
  obtain ⟨y, hy⟩ := frobenius_surjective (p := p) (Ideal.Quotient.mk (span {(p : A)}) x)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨y, mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
  rw [map_pow]
  exact hy.symm

theorem surjective_fontaineTheta [Fact ¬IsUnit (p : A)] :
    Function.Surjective (WittVector.fontaineTheta A p) :=
  _root_.surjective_fontaineTheta (frobenius_surjective (p := p) (A := A))

end Basic
end IsIntegralPerfectoid
end TauCeti.Perfectoid
end

section
-- completion
namespace AdicCompletion

variable {R : Type*} [CommRing R] {I : Ideal R}

theorem ker_evalₐ_eq_map_pow (fg : I.FG) (n : ℕ) :
    RingHom.ker (evalₐ I n) = (I ^ n).map (algebraMap R (AdicCompletion I R)) := by
  ext x
  trans x ∈ (eval I R n).ker
  · have eq : (I ^ n • ⊤ : Ideal R) = I ^ n := by simp
    rw [RingHom.mem_ker, ← factor_eval_eq_evalₐ I x eq.le, LinearMap.mem_ker]

    exact map_eq_zero_iff _ (Ideal.quotientEquivAlgOfEq R eq).injective
  · simp [← pow_smul_top_eq_ker_eval fg, Ideal.smul_top_eq_map]

noncomputable def quotientMapPowAlgEquiv (fg : I.FG) (n : ℕ) :
    (AdicCompletion I R ⧸ (I ^ n).map (algebraMap R (AdicCompletion I R))) ≃ₐ[R] R ⧸ I ^ n :=
  (Ideal.quotientEquivAlgOfEq R (ker_evalₐ_eq_map_pow fg n).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (surjective_evalₐ I n))

@[simp]
theorem quotientMapPowAlgEquiv_mk (fg : I.FG) (n : ℕ) (x : AdicCompletion I R) :
    quotientMapPowAlgEquiv fg n (Ideal.Quotient.mk _ x) = evalₐ I n x := by
  simp [quotientMapPowAlgEquiv]

@[simp]
theorem algebraMap_mem_map_pow_iff (n : ℕ) {x : R} :
    algebraMap R (AdicCompletion I R) x ∈ (I ^ n).map (algebraMap R (AdicCompletion I R)) ↔
      x ∈ I ^ n := by
  refine ⟨fun h ↦ ?_, Ideal.mem_map_of_mem _⟩
  have hker : (I ^ n).map (algebraMap R (AdicCompletion I R)) ≤ RingHom.ker (evalₐ I n) := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    simp [algebraMap_apply, Ideal.Quotient.eq_zero_iff_mem, hy]
  simpa [algebraMap_apply, Ideal.Quotient.eq_zero_iff_mem] using hker h

theorem exists_sub_algebraMap_mem_map_pow (fg : I.FG) (n : ℕ) (x : AdicCompletion I R) :
    ∃ y : R, x - algebraMap R (AdicCompletion I R) y ∈
      (I ^ n).map (algebraMap R (AdicCompletion I R)) := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
  refine ⟨y, ?_⟩
  rw [← ker_evalₐ_eq_map_pow fg, RingHom.mem_ker, map_sub, ← hy]
  exact sub_eq_zero.mpr (evalₐ_of I n y).symm

end AdicCompletion
end

section
-- WittVector.Units
namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]








section CharP

variable [CharP R p]





end CharP

end WittVector
end

section
-- distinguished
namespace WittVector
variable {p : ℕ} {S : Type*} [CommRing S]

variable [Fact p.Prime]
end WittVector
end

section
-- Perfection
namespace Perfection

variable {M : Type*} [CommMonoid M] {p : ℕ}

theorem coeffMonoidHom_surjective (h : Function.Surjective fun x : M ↦ x ^ p) (n : ℕ) :
    Function.Surjective (coeffMonoidHom M p n) := by
  intro x

  choose r hr using h
  let f : Perfection M p := ⟨fun k ↦ r^[k] x, fun k ↦ by
    simp only [Function.iterate_succ_apply', hr]⟩
  refine ⟨f ^ p ^ n, ?_⟩
  have hf := coeffMonoidHom_pow_p_pow f 0 n
  rw [zero_add] at hf
  exact hf.trans (coeffMonoidHom_mk _ _ 0)

theorem coeff_lift_apply [Fact p.Prime] {k R : Type*} [CommSemiring k] [CharP k p]
    [PerfectRing k p] [CommSemiring R] [CharP R p] (φ : k →+* R) (n : ℕ) (x : k) :
    coeff R p n (lift p k R φ x) = φ ((iterateFrobeniusEquiv k p n).symm x) := by
  rw [iterateFrobeniusEquiv_symm, RingAut.coe_pow]
  rfl

section Reduced

variable {R : Type*} [CommSemiring R] [Fact p.Prime] [CharP R p] [IsReduced R]

@[simp]
theorem coeff_eq_zero_iff (n : ℕ) {f : Perfection R p} : coeff R p n f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ map_zero _⟩
  have hlater (m : ℕ) : coeff R p (n + m) f = 0 := by
    induction m with
    | zero => exact h
    | succ m ih => exact IsNilpotent.eq_zero ⟨p, by rw [← add_assoc, coeff_pow_p', ih]⟩
  ext k
  rw [map_zero]
  exact not_not.mp fun hk ↦ coeff_ne_zero_of_le hk (Nat.le_add_left k n) (hlater k)

end Reduced

end Perfection

namespace PreTilt

variable {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]

theorem ext {f g : PreTilt O p} (h : ∀ n, coeff n f = coeff n g) : f = g :=
  Perfection.ext h

def equivPerfection : PreTilt O p ≃+* Perfection (ModP O p) p :=
  RingEquiv.refl (Perfection (ModP O p) p)

@[simp]
theorem coeff_equivPerfection (x : PreTilt O p) (n : ℕ) :
    Perfection.coeff (ModP O p) p n (equivPerfection x) = coeff n x := by
  rw [equivPerfection, coeff_def]
  rfl

@[simp]
theorem coeff_equivPerfection_symm (x : Perfection (ModP O p) p) (n : ℕ) :
    coeff n (equivPerfection.symm x) = Perfection.coeff (ModP O p) p n x := by
  rw [equivPerfection, coeff_def]
  rfl

@[simp]
theorem coeff_eq_zero_iff [IsReduced (ModP O p)] (n : ℕ) {f : PreTilt O p} :
    coeff n f = 0 ↔ f = 0 :=

  Perfection.coeff_eq_zero_iff (R := ModP O p) n

end PreTilt

namespace TauCeti

section CommMonoid

variable {R : Type*} [CommMonoid R] {p : ℕ} {r : ℕ → R}

theorem dvd_of_compatible_roots (hr : ∀ n, r (n + 1) ^ p = r n)
    {m n : ℕ} (hmn : m ≤ n) : r n ∣ r m := by
  by_cases hp : p = 0
  · have hone (n : ℕ) : r n = 1 := by
      simpa only [hp, pow_zero] using (hr n).symm
    simp only [hone, dvd_refl]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hpow : r (m + k) ^ p ^ k = r m := by
    simpa only [Perfection.coeffMonoidHom_mk] using
      Perfection.coeffMonoidHom_pow_p_pow' (⟨r, hr⟩ : Perfection R p) m k
  rw [← hpow]
  exact dvd_pow_self _ (pow_ne_zero k hp)

end CommMonoid

end TauCeti
end

section
-- Perfect.Basic
namespace TauCeti

variable {R : Type*} [CommSemiring R] {p : ℕ} [ExpChar R p] [PerfectRing R p]

@[simp]
theorem iterateFrobeniusEquiv_symm_add_pow (x : R) (m n : ℕ) :
    (iterateFrobeniusEquiv R p (m + n)).symm x ^ p ^ n = (iterateFrobeniusEquiv R p m).symm x := by
  rw [add_comm, iterateFrobeniusEquiv_symm_add_apply, ← iterateFrobeniusEquiv_def,
    RingEquiv.apply_symm_apply]

@[simp]
theorem iterateFrobeniusEquiv_symm_succ_pow (x : R) (n : ℕ) :
    (iterateFrobeniusEquiv R p (n + 1)).symm x ^ p = (iterateFrobeniusEquiv R p n).symm x := by
  rw [← iterateFrobeniusEquiv_symm_add_pow x n 1, pow_one]

theorem iterateFrobeniusEquiv_symm_dvd_of_le (x : R) {m n : ℕ} (h : m ≤ n) :
    (iterateFrobeniusEquiv R p n).symm x ∣ (iterateFrobeniusEquiv R p m).symm x :=
  dvd_of_compatible_roots (r := fun n ↦ (iterateFrobeniusEquiv R p n).symm x)
    (iterateFrobeniusEquiv_symm_succ_pow x) h

variable (R p) in

theorem isReduced_of_perfectRing [hp : Fact p.Prime] : IsReduced R :=

  ⟨fun x ⟨n, hn⟩ ↦ (iterateFrobeniusEquiv R p n).injective <| by
    rw [map_zero, iterateFrobeniusEquiv_def,
      pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le hn]⟩

omit [ExpChar R p] in

theorem mul_eq_zero_of_mul_pow_eq_zero_of_perfectRing {a b : R} (h : a * b ^ p = 0) :
    a * b = 0 := by

  have hinj := (PerfectRing.bijective_frobenius (R := R) (p := p)).1
  cases p with
  | zero => exact hinj (by simp : (a * b) ^ 0 = (0 : R) ^ 0)
  | succ q =>
    refine hinj (show (a * b) ^ (q + 1) = (0 : R) ^ (q + 1) by
      rw [mul_pow, zero_pow q.succ_ne_zero,
        show a ^ (q + 1) * b ^ (q + 1) = a ^ q * (a * b ^ (q + 1)) by ring, h, mul_zero])

theorem mul_iterateFrobeniusEquiv_symm_succ_eq_zero {x c : R} {n : ℕ}
    (h : c * (iterateFrobeniusEquiv R p n).symm x = 0) :
    c * (iterateFrobeniusEquiv R p (n + 1)).symm x = 0 := by

  rw [← iterateFrobeniusEquiv_symm_succ_pow x n] at h
  exact mul_eq_zero_of_mul_pow_eq_zero_of_perfectRing h

theorem mul_iterateFrobeniusEquiv_symm_succ_pow_eq_zero {x c : R} {n k : ℕ} (hk : k ≠ 0)
    (h : c * (iterateFrobeniusEquiv R p n).symm x = 0) :
    c * (iterateFrobeniusEquiv R p (n + 1)).symm x ^ k = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pow_succ', ← mul_assoc, mul_iterateFrobeniusEquiv_symm_succ_eq_zero h, zero_mul]

theorem frobeniusEquiv_symm_smul {A : Type*} [CommSemiring A] [ExpChar A p] [PerfectRing A p]
    [Algebra A R] (a : A) (x : R) :
    (frobeniusEquiv R p).symm (a • x) =
      (frobeniusEquiv A p).symm a • (frobeniusEquiv R p).symm x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, RingHom.map_frobeniusEquiv_symm]

variable (p) [Fact p.Prime]

theorem isRadical_iff_frobeniusEquiv_symm_mem {I : Ideal R} :
    I.IsRadical ↔ ∀ x ∈ I, (frobeniusEquiv R p).symm x ∈ I := by
  rw [Ideal.isRadical_iff_pow_one_lt p (Fact.out : p.Prime).one_lt]
  refine ⟨fun h x hx ↦ h _ ?_, fun h x hx ↦ ?_⟩
  · rwa [← frobenius_def, frobenius_apply_frobeniusEquiv_symm]
  · simpa using h _ hx

end TauCeti

namespace Ideal.IsRadical

open TauCeti

variable {R S F : Type*} [CommSemiring R] [CommSemiring S] {I J : Ideal R}

theorem sup (p : ℕ) [Fact p.Prime] [ExpChar R p] [PerfectRing R p] (hI : I.IsRadical)
    (hJ : J.IsRadical) : (I ⊔ J).IsRadical := by
  refine (isRadical_iff_frobeniusEquiv_symm_mem p).mpr fun x hx ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact add_mem (mem_sup_left ((isRadical_iff_frobeniusEquiv_symm_mem p).mp hI a ha))
    (mem_sup_right ((isRadical_iff_frobeniusEquiv_symm_mem p).mp hJ b hb))

variable [FunLike F R S] [RingHomClass F R S]

theorem map (p : ℕ) [Fact p.Prime] [ExpChar R p] [PerfectRing R p] [ExpChar S p]
    [PerfectRing S p] (hI : I.IsRadical) (φ : F) : (I.map φ).IsRadical := by
  refine (isRadical_iff_frobeniusEquiv_symm_mem p).mpr fun y hy ↦ ?_

  refine (map_le_iff_le_comap.mpr fun x hx ↦ ?_ : I.map φ ≤ (I.map φ).comap
    (frobeniusEquiv S p).symm) hy
  rw [mem_comap, mem_comap, ← RingHom.coe_coe φ, ← RingHom.map_frobeniusEquiv_symm]
  exact mem_map_of_mem _ ((isRadical_iff_frobeniusEquiv_symm_mem p).mp hI x hx)

theorem map_inf (p : ℕ) [Fact p.Prime] [ExpChar R p] [PerfectRing R p] [ExpChar S p]
    [PerfectRing S p] (hI : I.IsRadical) (hJ : J.IsRadical) (φ : F) :
    (I ⊓ J).map φ = I.map φ ⊓ J.map φ := by
  refine le_antisymm (map_inf_le φ) ?_
  calc I.map φ ⊓ J.map φ ≤ ((I * J).map φ).radical := by
        rw [Ideal.map_mul, radical_mul]
        exact inf_le_inf le_radical le_radical
    _ ≤ ((I ⊓ J).map φ).radical := radical_mono (map_mono mul_le_inf)
    _ = (I ⊓ J).map φ := ((hI.inf hJ).map p φ).radical

end Ideal.IsRadical
end

section
-- Jacobson.Associated
namespace TauCeti

theorem associated_of_mul_dvd_sub_of_mem_jacobson {R : Type*} [CommRing R] {x y z : R}
    (hz : z ∈ Ideal.jacobson (⊥ : Ideal R)) (h : x * z ∣ y - x) : Associated x y := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(bcm_mem_jacobson.mp (by simpa only [Ideal.jacobson_bot] using hz) c).unit, ?_⟩
  rw [IsUnit.unit_spec, mul_add_one, ← mul_assoc, ← hc, sub_add_cancel]

end TauCeti
end

section
-- Teichmuller
namespace Perfection

variable {p : ℕ} {R : Type*} [CommRing R] [Fact p.Prime] {I : Ideal R}
  [CharP (R ⧸ I) p] [IsAdicComplete I R]

@[simp]
theorem quotientMulEquiv_symm_powMulEquiv (z : Perfection R p) :
    quotientMulEquiv p I ((powMulEquiv (Perfection R p) p).symm z) =
      (powMulEquiv (Perfection (R ⧸ I) p) p).symm (quotientMulEquiv p I z) := by
  apply Perfection.ext
  intro n
  simp only [← coeffMonoidHom_eq_coeff, coeffMonoidHom_symm_powMulEquiv,
    coeff_quotientMulEquiv]
  exact (coeff_quotientMulEquiv z (n + 1)).symm

theorem semiconj_symm_quotientMulEquiv_pthRootMonoidHom :
    Function.Semiconj (quotientMulEquiv p I).symm
      (pthRootMonoidHom (R ⧸ I) p) (pthRootMonoidHom R p) := by
  intro y
  apply (quotientMulEquiv p I).injective
  simp only [coe_pthRootMonoidHom_eq_powMulEquiv_symm,
    quotientMulEquiv_symm_powMulEquiv, MulEquiv.apply_symm_apply]

@[simp]
theorem coeffMonoidHom_symm_quotientMulEquiv (x : Perfection (R ⧸ I) p) (n : ℕ) :
    coeffMonoidHom R p n ((quotientMulEquiv p I).symm x) =
      teichmuller₀ p I ((pthRootMonoidHom (R ⧸ I) p)^[n] x) := by
  have hc := coeffMonoidHom_iterate_symm_powMulEquiv
    ((quotientMulEquiv p I).symm x) 0 n
  rw [Nat.zero_add, ← coe_pthRootMonoidHom_eq_powMulEquiv_symm,
    ← semiconj_symm_quotientMulEquiv_pthRootMonoidHom.iterate_right n x,
    coeff_zero_symm_quotientMulEquiv] at hc
  exact hc.symm

end Perfection
end

section
-- precomp
open AdicCompletion
variable {R : Type*} [CommRing R] (I : Ideal R) {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

theorem IsPrecomplete.of_surjective [IsPrecomplete I M] (f : M →ₗ[R] N)
    (hf : Function.Surjective f) : IsPrecomplete I N := by
  refine AdicCompletion.of_surjective_iff.mp fun y ↦ ?_
  obtain ⟨z, rfl⟩ := map_surjective I hf y
  obtain ⟨x, rfl⟩ := AdicCompletion.of_surjective I M z
  exact ⟨f x, (map_of I f x).symm⟩
end

section
-- quotient
open AdicCompletion Ideal

variable {R : Type*} [CommRing R] {I : Ideal R} {ξ : R}

theorem IsHausdorff.quotient_span_singleton [IsAdicComplete I R]
    (h : ∀ (n : ℕ) (x : R), ξ * x ∈ I ^ n → x ∈ I ^ n) :
    IsHausdorff (I.map (Ideal.Quotient.mk (span {ξ}))) (R ⧸ span {ξ}) := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x

  have hy (n : ℕ) : ∃ a : R, y - ξ * a ∈ I ^ n := by
    have := hx n
    rw [SModEq.zero, smul_eq_mul, mul_top, ← Ideal.map_pow, mem_quotient_iff_mem_sup,
      Submodule.mem_sup] at this
    obtain ⟨i, hi, _, hz, rfl⟩ := this
    obtain ⟨a, rfl⟩ := mem_span_singleton'.mp hz
    exact ⟨a, by rwa [mul_comm, add_sub_cancel_right]⟩
  choose a ha using hy

  have hcauchy : IsAdicCauchy I R a := by
    refine (isAdicCauchy_iff _ _ a).mpr fun n ↦ ?_
    rw [SModEq.sub_mem, smul_eq_mul, mul_top]
    refine h n _ ?_
    convert sub_mem (pow_le_pow_right n.le_succ (ha (n + 1))) (ha n) using 1
    ring
  obtain ⟨L, hL⟩ := IsPrecomplete.prec inferInstance hcauchy

  have hyL : y = ξ * L := by
    refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_
    have hn := hL n
    rw [SModEq.sub_mem, smul_eq_mul, mul_top] at hn ⊢
    convert add_mem (ha n) (mul_mem_left _ ξ hn) using 1
    ring
  rw [hyL, Ideal.Quotient.eq_zero_iff_mem]
  exact mem_span_singleton.mpr (dvd_mul_right ξ L)

theorem IsAdicComplete.quotient_span_singleton [IsAdicComplete I R]
    (h : ∀ (n : ℕ) (x : R), ξ * x ∈ I ^ n → x ∈ I ^ n) :
    IsAdicComplete (I.map (Ideal.Quotient.mk (span {ξ}))) (R ⧸ span {ξ}) where
  toIsHausdorff := .quotient_span_singleton h
  toIsPrecomplete := by
    have := IsPrecomplete.of_surjective I (Ideal.Quotient.mkₐ R (span {ξ})).toLinearMap (Ideal.Quotient.mk_surjective (I := span {ξ}))
    rwa [← IsPrecomplete.map_algebraMap_iff (S := R ⧸ span {ξ}),
      Ideal.Quotient.algebraMap_eq] at this
end

section
-- WittVector.TeichmullerCoeff
namespace WittVector

open scoped nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]


variable (p) in
omit [CharP R p] [PerfectRing R p] in

theorem teichmuller_ne_zero {a : R} (ha : a ≠ 0) : teichmuller p a ≠ 0 := fun h ↦
  ha (by simpa using congrArg (coeff · 0) h)

noncomputable def teichmullerCoeff (x : WittVector p R) (n : ℕ) : R :=
  (iterateFrobeniusEquiv R p n).symm (x.coeff n)

@[simp]
theorem teichmullerCoeff_pow (x : WittVector p R) (n : ℕ) : x.teichmullerCoeff n ^ p ^ n = x.coeff n :=
  (iterateFrobeniusEquiv R p n).apply_symm_apply _

theorem teichmullerCoeff_eq_iff {x : WittVector p R} {n : ℕ} {a : R} :
    x.teichmullerCoeff n = a ↔ x.coeff n = a ^ p ^ n := by
  rw [teichmullerCoeff, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_def]

@[simp]
theorem teichmullerCoeff_zero (x : WittVector p R) : x.teichmullerCoeff 0 = x.coeff 0 := by
  simp [teichmullerCoeff_eq_iff]

@[simp]
theorem zero_teichmullerCoeff (n : ℕ) : (0 : WittVector p R).teichmullerCoeff n = 0 := by
  simp [teichmullerCoeff]

@[simp]
theorem teichmullerCoeff_sum_teichmuller_mul_pow (a : ℕ → R) (s : Finset ℕ) (i : ℕ) :
    (∑ j ∈ s, teichmuller p (a j) * (p : WittVector p R) ^ j).teichmullerCoeff i =
      if i ∈ s then a i else 0 := by
  have hcoeff (j k : ℕ) : (teichmuller p (a j) * (p : WittVector p R) ^ j).coeff k =
      if k = j then a j ^ p ^ j else 0 := by
    split_ifs with h
    · rw [h, teichmuller_mul_pow_coeff]
    · exact teichmuller_mul_pow_coeff_of_ne _ h
  rw [teichmullerCoeff_eq_iff, sum_coeff_eq_coeff_sum]
  · simp only [hcoeff, Finset.sum_ite_eq]
    split_ifs <;> simp [hp.out.ne_zero]
  · refine fun k ↦ ⟨fun ⟨j, _, hj⟩ ⟨l, _, hl⟩ ↦ Subtype.ext ?_⟩
    simp only [hcoeff, ne_eq, ite_eq_right_iff, not_forall] at hj hl
    exact hj.1.symm.trans hl.1

@[simp]
theorem teichmullerCoeff_natCast_pow (m n : ℕ) :
    ((p : WittVector p R) ^ m).teichmullerCoeff n = if n = m then 1 else 0 := by
  simpa using teichmullerCoeff_sum_teichmuller_mul_pow (p := p) (fun _ ↦ (1 : R)) {m} n

@[simp]
theorem teichmullerCoeff_teichmuller (a : R) (n : ℕ) :
    (teichmuller p a).teichmullerCoeff n = if n = 0 then a else 0 := by
  simpa using teichmullerCoeff_sum_teichmuller_mul_pow (p := p) (fun _ ↦ a) {0} n

theorem pow_dvd_sub_sum_teichmullerCoeff (x : WittVector p R) (n : ℕ) :
    (p : WittVector p R) ^ (n + 1) ∣ x - ∑ i ≤ n, teichmuller p (x.teichmullerCoeff i) * (p : WittVector p R) ^ i := by
  simpa [teichmullerCoeff, iterateFrobeniusEquiv_symm] using
    dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n

theorem exists_eq_sum_teichmullerCoeff_add_pow_mul (x : WittVector p R) (m : ℕ) :
    ∃ b : WittVector p R, x = ∑ i ∈ Finset.range m, teichmuller p (x.teichmullerCoeff i) * (p : WittVector p R) ^ i +
      (p : WittVector p R) ^ m * b := by
  cases m with
  | zero => exact ⟨x, by simp⟩
  | succ n =>
    obtain ⟨b, hb⟩ := pow_dvd_sub_sum_teichmullerCoeff x n
    exact ⟨b, by rw [Nat.range_succ_eq_Iic, ← hb, add_sub_cancel]⟩

theorem pow_dvd_sub_iff_forall_teichmullerCoeff_eq {x y : WittVector p R} {n : ℕ} :
    (p : WittVector p R) ^ (n + 1) ∣ x - y ↔ ∀ i ≤ n, x.teichmullerCoeff i = y.teichmullerCoeff i := by
  rw [← Ideal.mem_span_singleton, mem_span_p_pow_iff_le_coeff_eq_zero,
    ← le_coeff_eq_iff_le_sub_coeff_eq_zero]
  simp only [Nat.lt_succ_iff, teichmullerCoeff, EquivLike.apply_eq_iff_eq]

@[simp]
theorem teichmullerCoeff_teichmuller_mul (c : R) (x : WittVector p R) (n : ℕ) :
    (teichmuller p c * x).teichmullerCoeff n = c * x.teichmullerCoeff n := by
  have h : (p : WittVector p R) ^ (n + 1) ∣ teichmuller p c * x -
      ∑ i ≤ n, teichmuller p (c * x.teichmullerCoeff i) * (p : WittVector p R) ^ i := by
    convert (pow_dvd_sub_sum_teichmullerCoeff x n).mul_left (teichmuller p c) using 1
    simp only [mul_sub, Finset.mul_sum, map_mul, mul_assoc]
  rw [pow_dvd_sub_iff_forall_teichmullerCoeff_eq.mp h n le_rfl,
    teichmullerCoeff_sum_teichmuller_mul_pow]
  simp

theorem teichmullerCoeff_injective : Function.Injective (teichmullerCoeff : WittVector p R → ℕ → R) :=
  fun x y h ↦ ext fun n ↦ by rw [← teichmullerCoeff_pow, ← teichmullerCoeff_pow, congrFun h n]

@[simp]
theorem teichmullerCoeff_mul_natCast_pow_add (x : WittVector p R) (m n : ℕ) :
    (x * (p : WittVector p R) ^ m).teichmullerCoeff (n + m) = x.teichmullerCoeff n := by
  rw [teichmullerCoeff_eq_iff, mul_pow_charP_coeff_succ, ← teichmullerCoeff_pow, ← pow_mul,
    ← pow_add]

theorem teichmullerCoeff_mul_natCast_pow_of_lt (x : WittVector p R) {m n : ℕ} (h : n < m) :
    (x * (p : WittVector p R) ^ m).teichmullerCoeff n = 0 := by
  rw [teichmullerCoeff_eq_iff, mul_pow_charP_coeff_zero _ h,
    zero_pow (pow_ne_zero n hp.out.ne_zero)]

theorem teichmuller_dvd_iff {c : R} {x : WittVector p R} :
    teichmuller p c ∣ x ↔ ∀ n, c ∣ x.teichmullerCoeff n := by
  refine ⟨fun ⟨y, hy⟩ n ↦ ⟨y.teichmullerCoeff n, by rw [hy, teichmullerCoeff_teichmuller_mul]⟩,
    fun h ↦ ?_⟩
  choose y hy using h
  have hmk (n : ℕ) : (mk p fun n ↦ y n ^ p ^ n).teichmullerCoeff n = y n :=
    teichmullerCoeff_eq_iff.mpr (congrFun (coeff_mk p _) n)
  exact ⟨_, teichmullerCoeff_injective <| funext fun n ↦ by
    rw [teichmullerCoeff_teichmuller_mul, hmk, hy]⟩

@[simp]
theorem teichmuller_dvd_mul_natCast_pow_iff {c : R} {x : WittVector p R} {m : ℕ} :
    teichmuller p c ∣ x * (p : WittVector p R) ^ m ↔ teichmuller p c ∣ x :=
  ⟨fun h ↦ teichmuller_dvd_iff.mpr fun n ↦ by
    simpa using teichmuller_dvd_iff.mp h (n + m), (Dvd.dvd.mul_right · _)⟩

@[simp]
theorem teichmuller_mem_nonZeroDivisors_iff {c : R} :
    teichmuller p c ∈ (WittVector p R)⁰ ↔ c ∈ R⁰ := by
  simp only [mem_nonZeroDivisors_iff_left]
  refine ⟨fun h a ha ↦ ?_, fun h x hx ↦ teichmullerCoeff_injective <| funext fun n ↦ ?_⟩
  · simpa using congrArg (coeff · 0) (h (teichmuller p a) (by rw [← map_mul, ha, teichmuller_zero]))
  · rw [zero_teichmullerCoeff]
    exact h _ (by rw [← teichmullerCoeff_teichmuller_mul, hx, zero_teichmullerCoeff])

theorem ringHom_ext_teichmuller {S : Type*} [CommRing S] [IsHausdorff (Ideal.span {(p : S)}) S]
    {f g : WittVector p R →+* S} (h : ∀ a, f (teichmuller p a) = g (teichmuller p a)) : f = g := by
  ext x
  refine IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : S)}).mpr fun n ↦ ?_

  obtain ⟨b, hb⟩ := exists_eq_sum_teichmullerCoeff_add_pow_mul x n
  rw [hb]
  simp only [map_add, map_sum, map_mul, map_pow, map_natCast, h, SModEq.sub_mem,
    add_sub_add_left_eq_sub, ← mul_sub, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end WittVector
end

section
-- complete
namespace WittVector

open Ideal

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]


@[simp]
theorem forall_coeff_sub_mem_iff (x y : WittVector p R) (J : Ideal R) (n : ℕ) :
    (∀ i < n, (x - y).coeff i ∈ J) ↔ ∀ i < n, x.coeff i - y.coeff i ∈ J := by
  have := le_coeff_eq_iff_le_sub_coeff_eq_zero (x := map (Ideal.Quotient.mk J) x)
    (y := map (Ideal.Quotient.mk J) y) (n := n)
  simp only [← map_sub, map_coeff, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq] at this
  exact this.symm

section CharP

variable [CharP R p]

theorem pow_dvd_coeff_of_mem_span_p_teichmuller_pow {ϖ : R} {x : WittVector p R} {m n : ℕ}
    (hx : x ∈ span {(p : WittVector p R), teichmuller p ϖ} ^ (m + n)) {i : ℕ} (hi : i < m) :
    ϖ ^ n ∣ x.coeff i := by
  have hle : span {(p : WittVector p R), teichmuller p ϖ} ^ (m + n) ≤
      span {(p : WittVector p R) ^ m, teichmuller p ϖ ^ n} := by
    rw [span_insert, span_insert, ← span_singleton_pow, ← span_singleton_pow]
    exact sup_pow_add_le_pow_sup_pow
  obtain ⟨u, v, rfl⟩ := mem_span_pair.1 (hle hx)

  have hv : (v * teichmuller p ϖ ^ n).coeff i ∈ span {ϖ ^ n} := by
    rw [← map_pow, ← Ideal.Quotient.eq_zero_iff_mem, ← map_coeff]
    simp [map_teichmuller, -map_pow, Ideal.Quotient.mk_singleton_self]
  generalize v * teichmuller p ϖ ^ n = w at hv ⊢

  have hu := (forall_coeff_sub_mem_iff (u * (p : WittVector p R) ^ m + w) w (span {ϖ ^ n}) m).1
    (fun j hj ↦ by
      rw [add_sub_cancel_right, mul_pow_charP_coeff_zero _ hj]
      exact zero_mem _) i hi
  rw [← mem_span_singleton]
  simpa using add_mem hu hv

instance isHausdorff_span_p_teichmuller (ϖ : R) [IsHausdorff (span {ϖ}) R] :
    IsHausdorff (span {(p : WittVector p R), teichmuller p ϖ}) (WittVector p R) where
  haus' x hx := by
    ext i
    rw [zero_coeff]
    refine IsHausdorff.haus ‹_› (x.coeff i) fun n ↦ ?_
    simp only [smul_eq_mul, mul_top, SModEq.zero, span_singleton_pow, mem_span_singleton] at hx ⊢
    exact pow_dvd_coeff_of_mem_span_p_teichmuller_pow (hx (i + 1 + n)) (Nat.lt_succ_self i)

theorem span_p_teichmuller_eq_top_iff {ϖ : R} :
    span {(p : WittVector p R), teichmuller p ϖ} = ⊤ ↔ IsUnit ϖ := by
  refine ⟨fun h ↦ ?_, fun h ↦
    eq_top_of_isUnit_mem _ (subset_span (by simp)) (h.map (teichmuller p))⟩
  simpa [map_span, Ideal.map_top, Set.image_pair, span_singleton_eq_top] using
    congrArg (Ideal.map (constantCoeff : WittVector p R →+* R)) h

section PerfectRing

variable [PerfectRing R p]

theorem mem_span_p_teichmuller_pow_of_pow_dvd_coeff {ϖ : R} {x : WittVector p R} {n : ℕ}
    (hx : ∀ i < n, ϖ ^ ((n - i) * p ^ i) ∣ x.coeff i) :
    x ∈ span {(p : WittVector p R), teichmuller p ϖ} ^ n := by
  set I := span {(p : WittVector p R), teichmuller p ϖ}
  have hpI : (p : WittVector p R) ∈ I := subset_span (by simp)
  have hϖI : teichmuller p ϖ ∈ I := subset_span (by simp)
  cases n with
  | zero => simp
  | succ n =>

    obtain ⟨c, hc⟩ := dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    rw [← sub_add_cancel x, hc]
    refine add_mem (mul_mem_right _ _ (pow_mem_pow hpI _)) (sum_mem fun i hi ↦ ?_)
    have hi : i < n + 1 := Nat.lt_succ_of_le (Finset.mem_Iic.1 hi)

    obtain ⟨r, hr⟩ := hx i hi

    have hroot : ((_root_.frobeniusEquiv R p).symm ^ i) (x.coeff i) =
        ϖ ^ (n + 1 - i) * ((_root_.frobeniusEquiv R p).symm ^ i) r := by
      rw [hr, ← iterateFrobeniusEquiv_symm, pow_mul, ← iterateFrobeniusEquiv_def, map_mul,
        RingEquiv.symm_apply_apply]
    rw [hroot, map_mul, map_pow]
    have hle : I ^ (n + 1 - i) * I ^ i ≤ I ^ (n + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hi.le]
    exact hle (mul_mem_mul (mul_mem_right _ _ (pow_mem_pow hϖI _)) (pow_mem_pow hpI _))

theorem mem_span_p_teichmuller_iff {ϖ : R} {x : WittVector p R} :
    x ∈ span {(p : WittVector p R), teichmuller p ϖ} ↔ ϖ ∣ x.coeff 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have := mem_map_of_mem (constantCoeff : WittVector p R →+* R) hx
    simpa [map_span, Set.image_pair, span_insert_zero, mem_span_singleton] using this
  · simpa using mem_span_p_teichmuller_pow_of_pow_dvd_coeff (n := 1) (by simpa using hx)

theorem ker_mk_comp_constantCoeff (ϖ : R) :
    RingHom.ker ((Ideal.Quotient.mk (span {ϖ})).comp (constantCoeff : WittVector p R →+* R)) =
      span {(p : WittVector p R), teichmuller p ϖ} := by
  ext x
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton,
    mem_span_p_teichmuller_iff]

instance isPrecomplete_span_p_teichmuller (ϖ : R) [IsPrecomplete (span {ϖ}) R] :
    IsPrecomplete (span {(p : WittVector p R), teichmuller p ϖ}) (WittVector p R) where
  prec' f hf := by

    simp only [smul_eq_mul, mul_top, SModEq.sub_mem] at hf ⊢

    have key {k l : ℕ} (hkl : k ≤ l) {i : ℕ} (hi : i < k) :
        ϖ ^ k ∣ (f (k + k)).coeff i - (f (l + l)).coeff i :=
      mem_span_singleton.1 <| (forall_coeff_sub_mem_iff _ _ (span {ϖ ^ k}) k).1
        (fun _ hj ↦ mem_span_singleton.2 <|
          pow_dvd_coeff_of_mem_span_p_teichmuller_pow (hf (by omega)) hj) i hi

    choose L hL using fun i ↦ IsPrecomplete.prec ‹IsPrecomplete (span {ϖ}) R›
      (f := fun k ↦ (f (k + i + 1 + (k + i + 1))).coeff i) fun {k l} hkl ↦ by
        simp only [smul_eq_mul, mul_top, SModEq.sub_mem, span_singleton_pow, mem_span_singleton]
        exact (pow_dvd_pow ϖ (by omega)).trans (key (by omega) (by omega))
    simp only [smul_eq_mul, mul_top, SModEq.sub_mem, span_singleton_pow,
      mem_span_singleton] at hL

    refine ⟨mk p L, fun n ↦ ?_⟩

    set M := n * p ^ n
    set N := M + n + (M + n)
    rw [← sub_add_sub_cancel _ (f N)]
    refine add_mem (hf (by omega)) (mem_span_p_teichmuller_pow_of_pow_dvd_coeff fun i hi ↦ ?_)
    have hM : (n - i) * p ^ i ≤ M :=
      Nat.mul_le_mul (Nat.sub_le n i) (Nat.pow_le_pow_right hp.out.pos hi.le)
    refine (pow_dvd_pow ϖ hM).trans (mem_span_singleton.1 <|
      (forall_coeff_sub_mem_iff (f N) (mk p L) (span {ϖ ^ M}) n).2 (fun j hj ↦ ?_) i hi)
    rw [mem_span_singleton, coeff_mk,
      ← sub_add_sub_cancel _ ((f (M + j + 1 + (M + j + 1))).coeff j)]
    refine dvd_add ?_ (hL j M)
    rw [dvd_sub_comm]
    exact (pow_dvd_pow ϖ (by omega)).trans (key (by omega) (by omega))

instance isAdicComplete_span_p_teichmuller (ϖ : R) [IsAdicComplete (span {ϖ}) R] :
    IsAdicComplete (span {(p : WittVector p R), teichmuller p ϖ}) (WittVector p R) where

end PerfectRing

end CharP

end WittVector
end

section
-- prim
namespace WittVector
open scoped nonZeroDivisors
variable {p : ℕ} [hp : Fact p.Prime] {S : Type*} [CommRing S]
section CharP

variable [CharP S p]

@[simp]
theorem isDistinguished_teichmuller_add_p_mul_iff (a : S) (u : WittVector p S) :
    (teichmuller p a + p * u).IsDistinguished ↔ IsUnit (u.coeff 0) := by
  rw [isDistinguished_iff, teichmuller_add_p_mul_coeff_succ, isUnit_pow_iff hp.out.ne_zero]
variable [PerfectRing S p]

theorem isDistinguished_iff_exists_unit {ξ : WittVector p S} :
    ξ.IsDistinguished ↔ ∃ u : (WittVector p S)ˣ, ξ = teichmuller p (ξ.coeff 0) + p * u := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u : WittVector p S, ξ = teichmuller p (ξ.coeff 0) + p * u := by
      simpa [teichmullerCoeff_zero] using exists_eq_sum_teichmullerCoeff_add_pow_mul ξ 1
    rw [hu, isDistinguished_teichmuller_add_p_mul_iff, ← isUnit_iff_isUnit_coeff_zero] at h
    exact ⟨h.unit, hu⟩
  · rw [hu, isDistinguished_teichmuller_add_p_mul_iff, ← isUnit_iff_isUnit_coeff_zero]
    exact u.isUnit
variable {ϖ : S}

theorem IsDistinguished.teichmuller_dvd_of_dvd_mul {ξ : WittVector p S} (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (Ideal.span {ϖ}).radical) {x : WittVector p S} (h : teichmuller p ϖ ∣ ξ * x) :
    teichmuller p ϖ ∣ x := by
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ
  obtain ⟨N, hN⟩ := hξ₀
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hN
  generalize ξ.coeff 0 = a at hu hd
  subst hu

  have h₁ : teichmuller p ϖ ∣ ((p : WittVector p S) * u) ^ N * x - (-teichmuller p a) ^ N * x := by
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow ((p : WittVector p S) * u) (-teichmuller p a) N
    rw [← sub_mul, hc, sub_neg_eq_add, add_comm, mul_right_comm]
    exact h.mul_right c
  have h₂ : teichmuller p ϖ ∣ (-teichmuller p a) ^ N * x := by
    rw [neg_pow, ← map_pow, hd, map_mul, mul_assoc, mul_assoc, mul_left_comm]
    exact dvd_mul_right _ _
  have h₃ : teichmuller p ϖ ∣ ((u ^ N : (WittVector p S)ˣ) : WittVector p S) * x * (p : WittVector p S) ^ N := by
    convert dvd_add h₁ h₂ using 1
    push_cast
    ring
  exact (Units.dvd_mul_left).mp (teichmuller_dvd_mul_natCast_pow_iff.mp h₃)

theorem IsDistinguished.teichmuller_pow_dvd_of_dvd_mul {ξ : WittVector p S} (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (Ideal.span {ϖ}).radical) {x : WittVector p S} {n : ℕ}
    (h : teichmuller p ϖ ^ n ∣ ξ * x) : teichmuller p ϖ ^ n ∣ x := by

  obtain ⟨N, hN⟩ := hξ₀
  rw [← map_pow] at h ⊢
  refine hξ.teichmuller_dvd_of_dvd_mul ⟨N * n, ?_⟩ h
  rw [pow_mul, ← Ideal.span_singleton_pow]
  exact Ideal.pow_mem_pow hN n
theorem IsDistinguished.mk_teichmuller_mem_nonZeroDivisors {ξ : WittVector p S} (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (Ideal.span {ϖ}).radical) (hϖ : ϖ ∈ S⁰) :
    Ideal.Quotient.mk (Ideal.span {ξ}) (teichmuller p ϖ) ∈ (WittVector p S ⧸ Ideal.span {ξ})⁰ := by
  have hϖ' : teichmuller p ϖ ∈ (WittVector p S)⁰ := teichmuller_mem_nonZeroDivisors_iff.mpr hϖ
  refine mem_nonZeroDivisors_iff_left.mpr fun y hy ↦ ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hy
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨z, hz⟩ := hy
  obtain ⟨w, rfl⟩ := hξ.teichmuller_dvd_of_dvd_mul hξ₀ ⟨y, hz.symm⟩
  rw [mul_left_comm, mul_cancel_left_mem_nonZeroDivisors hϖ'] at hz
  exact ⟨w, hz⟩

end CharP
end WittVector
end

section
-- WittVector.Primitive.Quotient
namespace WittVector

open Ideal
open scoped nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  {ϖ : S} {ξ : WittVector p S}


namespace IsDistinguished

theorem isAdicComplete_quotient (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S] :
    IsAdicComplete (span {Ideal.Quotient.mk (span {ξ}) (teichmuller p ϖ)}) (WittVector p S ⧸ span {ξ}) := by
  have : IsAdicComplete (span {teichmuller p ϖ}) (WittVector p S) :=
    .span_singleton_of_mem (I := span {(p : WittVector p S), teichmuller p ϖ}) (subset_span (by simp))
  have h := IsAdicComplete.quotient_span_singleton (I := span {teichmuller p ϖ}) (ξ := ξ)
    fun n x hx ↦ by
      rw [span_singleton_pow, mem_span_singleton] at hx ⊢
      exact hξ.teichmuller_pow_dvd_of_dvd_mul hξ₀ hx
  rwa [map_span, Set.image_singleton] at h

theorem span_pair_teichmuller_eq (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) :
    span {ξ, teichmuller p ϖ} = span {(p : WittVector p S), teichmuller p ϖ} := by
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ
  obtain ⟨c, hc⟩ := hξ₀
  rw [hc, map_mul] at hu
  rw [hu, span_pair_right_mul_add, span_insert, span_singleton_mul_right_unit u.isUnit,
    ← span_insert]

theorem map_span_p_teichmuller (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) :
    (span {(p : WittVector p S), teichmuller p ϖ}).map (Ideal.Quotient.mk (span {ξ})) =
      span {Ideal.Quotient.mk (span {ξ}) (teichmuller p ϖ)} := by
  rw [← hξ.span_pair_teichmuller_eq hξ₀, map_span, Set.image_pair, Ideal.Quotient.mk_singleton_self,
    span_insert_zero]

theorem isAdicComplete_quotient_natCast (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S] :
    IsAdicComplete (span {(p : WittVector p S ⧸ span {ξ})}) (WittVector p S ⧸ span {ξ}) := by
  have := hξ.isAdicComplete_quotient hξ₀
  obtain ⟨m, hm⟩ := hξ₀
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hm
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ

  have hξ' : Ideal.Quotient.mk (span {ξ}) (teichmuller p (ξ.coeff 0)) =
      -((p : WittVector p S ⧸ span {ξ}) * Ideal.Quotient.mk (span {ξ}) ↑u) := by
    rw [eq_neg_iff_add_eq_zero, ← map_natCast (Ideal.Quotient.mk (span {ξ})), ← map_mul, ← map_add,
      ← hu, Ideal.Quotient.mk_singleton_self]
  have hdvd : Ideal.Quotient.mk (span {ξ}) (teichmuller p ϖ) ∣ (p : WittVector p S ⧸ span {ξ}) ^ (m + 1) := by
    refine ⟨(-Ideal.Quotient.mk (span {ξ}) ↑u⁻¹) ^ (m + 1) *
      Ideal.Quotient.mk (span {ξ}) (teichmuller p (ξ.coeff 0 * c)), ?_⟩
    have hϖ : Ideal.Quotient.mk (span {ξ}) (teichmuller p ϖ) *
        Ideal.Quotient.mk (span {ξ}) (teichmuller p (ξ.coeff 0 * c)) =
        Ideal.Quotient.mk (span {ξ}) (teichmuller p (ξ.coeff 0)) ^ (m + 1) := by
      rw [← map_mul, ← map_mul, ← map_pow, ← map_pow, pow_succ, hc]
      congr 2
      ring
    have hu' : Ideal.Quotient.mk (span {ξ}) ↑u⁻¹ * Ideal.Quotient.mk (span {ξ}) ↑u = 1 := by
      rw [← map_mul, u.inv_mul, map_one]
    rw [mul_left_comm, hϖ, hξ', ← mul_pow]
    congr 1
    linear_combination -(p : WittVector p S ⧸ span {ξ}) * hu'
  have : IsAdicComplete (span {(p : WittVector p S ⧸ span {ξ})} ^ (m + 1)) (WittVector p S ⧸ span {ξ}) := by
    rw [span_singleton_pow]
    exact .span_singleton_of_dvd hdvd
  exact .of_pow_le_of_pow_le (k := m + 1) le_rfl
    ((pow_one _).trans_le (Ideal.pow_le_self m.succ_ne_zero))

private theorem span_le_ker_mk_comp_constantCoeff (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) :
    span {ξ} ≤ RingHom.ker ((Ideal.Quotient.mk (span {ϖ})).comp (constantCoeff : WittVector p S →+* S)) := by
  rw [ker_mk_comp_constantCoeff, ← hξ.span_pair_teichmuller_eq hξ₀]
  exact span_mono (by simp)

private noncomputable def quotientMap (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) :
    WittVector p S ⧸ span {ξ} →+* S ⧸ span {ϖ} :=
  Ideal.Quotient.lift (span {ξ}) ((Ideal.Quotient.mk (span {ϖ})).comp constantCoeff)
    fun _ ha ↦ RingHom.mem_ker.mp (span_le_ker_mk_comp_constantCoeff hξ hξ₀ ha)

private theorem quotientMap_mk (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) (x : WittVector p S) :
    quotientMap hξ hξ₀ (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (x.coeff 0) :=
  rfl

private theorem ker_quotientMap (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) :
    RingHom.ker (quotientMap hξ hξ₀) = span {Ideal.Quotient.mk (span {ξ}) (teichmuller p ϖ)} := by
  rw [quotientMap, Ideal.ker_quotient_lift _ (span_le_ker_mk_comp_constantCoeff hξ hξ₀),
    ker_mk_comp_constantCoeff, hξ.map_span_p_teichmuller hξ₀]

private theorem quotientMap_surjective (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) :
    Function.Surjective (quotientMap hξ hξ₀) :=
  Ideal.Quotient.lift_surjective_of_surjective _ _
    (Ideal.Quotient.mk_surjective.comp (constantCoeff_surjective (p := p)))

noncomputable def quotientTeichmullerEquiv (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) :
    (WittVector p S ⧸ span {ξ}) ⧸ span {Ideal.Quotient.mk (span {ξ}) (teichmuller p ϖ)} ≃+*
      S ⧸ span {ϖ} :=
  (quotEquivOfEq (ker_quotientMap hξ hξ₀).symm).trans
    (RingHom.quotientKerEquivOfSurjective (quotientMap_surjective hξ hξ₀))

@[simp]
theorem quotientTeichmullerEquiv_mk_mk (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0)
    (x : WittVector p S) :
    hξ.quotientTeichmullerEquiv hξ₀ (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x)) =
      Ideal.Quotient.mk _ (x.coeff 0) := by
  rw [quotientTeichmullerEquiv, RingEquiv.trans_apply, quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, quotientMap_mk]

@[simp]
theorem quotientTeichmullerEquiv_symm_mk (hξ : ξ.IsDistinguished) (hξ₀ : ϖ ∣ ξ.coeff 0) (a : S) :
    (hξ.quotientTeichmullerEquiv hξ₀).symm (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (teichmuller p a)) := by
  rw [RingEquiv.symm_apply_eq, quotientTeichmullerEquiv_mk_mk, teichmuller_coeff_zero]

theorem comap_map_algebraMap (hξ : ξ.IsDistinguished) (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical)
    (hϖ : ϖ ∈ S⁰) (L : Type*) [CommRing L] [Algebra (WittVector p S) L]
    [IsLocalization.Away (teichmuller p ϖ) L] :
    ((span {ξ}).map (algebraMap (WittVector p S) L)).comap (algebraMap (WittVector p S) L) = span {ξ} := by
  refine le_antisymm (fun x hx ↦ ?_) le_comap_map
  obtain ⟨_, ⟨n, rfl⟩, hx⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers (teichmuller p ϖ)) L _ x).mp (mem_comap.mp hx)

  have hreg := pow_mem (hξ.mk_teichmuller_mem_nonZeroDivisors hξ₀ hϖ) n
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow] at hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact mem_nonZeroDivisors_iff_left.mp hreg _ hx

end IsDistinguished

end WittVector
end

section
-- pretilt
open Finset Ideal
open scoped nonZeroDivisors

namespace ModP

def map (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    ModP A p →+* ModP B p :=
  Ideal.quotientMap (span {(p : B)}) f <| by
    rw [span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact mem_span_singleton_self (p : B)

theorem map_def (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    ∃ h : span {(p : A)} ≤ (span {(p : B)}).comap f,
      map p f = Ideal.quotientMap (span {(p : B)}) f h :=
  ⟨_, rfl⟩

@[simp]
theorem map_mk (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (a : A) :
    map p f (Ideal.Quotient.mk (span {(p : A)}) a) =
      Ideal.Quotient.mk (span {(p : B)}) (f a) :=
  Ideal.quotientMap_mk

end ModP

namespace Perfection

section MapEquiv

variable (p : ℕ) [Fact p.Prime] {R S : Type*} [CommSemiring R] [CommSemiring S]
  [CharP R p] [CharP S p]

def mapEquiv (e : R ≃+* S) : Perfection R p ≃+* Perfection S p :=
  RingEquiv.ofRingHom (map p e.toRingHom) (map p e.symm.toRingHom)
    (RingHom.ext fun x ↦ ext fun n ↦ e.apply_symm_apply (coeff S p n x))
    (RingHom.ext fun x ↦ ext fun n ↦ e.symm_apply_apply (coeff R p n x))

@[simp]
theorem mapEquiv_toRingHom (e : R ≃+* S) :
    (mapEquiv p e : Perfection R p →+* Perfection S p) = map p (e : R →+* S) := by
  rfl

variable {p}

@[simp]
theorem coeff_mapEquiv (e : R ≃+* S) (x : Perfection R p) (n : ℕ) :
    coeff S p n (mapEquiv p e x) = e (coeff R p n x) := by
  rfl

@[simp]
theorem coeff_mapEquiv_symm (e : R ≃+* S) (y : Perfection S p) (n : ℕ) :
    coeff R p n ((mapEquiv p e).symm y) = e.symm (coeff S p n y) := by
  rfl

end MapEquiv

end Perfection

namespace PreTilt

variable {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]

@[simp]
theorem isUnit_iff_coeff_zero {x : PreTilt O p} : IsUnit x ↔ IsUnit (PreTilt.coeff 0 x) := by
  refine ⟨fun hx ↦ hx.map (PreTilt.coeff 0), fun hx ↦ ?_⟩
  have hunit (n : ℕ) : IsUnit (PreTilt.coeff n x) :=
    (isUnit_pow_iff (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).mp
      (Perfection.coeffMonoidHom_pow_p_pow_self x n ▸ hx)
  let y : PreTilt O p :=
    ⟨fun n ↦ ↑(hunit n).unit⁻¹, fun n ↦ (hunit n).mul_right_inj.mp <| by
      rw [← coeff_pow_p x n, ← mul_pow, (hunit (n + 1)).mul_val_inv, one_pow, coeff_pow_p,
        (hunit n).mul_val_inv]⟩
  have hy (n : ℕ) : PreTilt.coeff n y = ↑(hunit n).unit⁻¹ := rfl
  exact isUnit_iff_exists_inv.mpr ⟨y, ext fun n ↦ by
    rw [map_mul, map_one, hy, (hunit n).mul_val_inv]⟩

theorem mem_jacobson_of_coeff_zero_mem {π : O} (hπ : π ∈ Ideal.jacobson ⊥) {w : PreTilt O p}
    (hw : PreTilt.coeff 0 w = Ideal.Quotient.mk _ π) : w ∈ Ideal.jacobson ⊥ := by
  have hπ' : ∀ a : O, IsUnit (π * a + 1) :=
    bcm_mem_jacobson.mp (by simpa only [Ideal.jacobson_bot] using hπ)
  suffices hw' : w ∈ Ring.jacobson (PreTilt O p) by simpa only [Ideal.jacobson_bot] using hw'
  refine bcm_mem_jacobson.mpr fun z ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff 0 z)
  have hmap : PreTilt.coeff 0 (w * z + 1) = Ideal.Quotient.mk _ (π * a + 1) := by
    rw [map_add, map_mul, map_one, hw, ← ha, map_add, map_mul, map_one]
  rw [isUnit_iff_coeff_zero, hmap]
  exact (hπ' a).map _

theorem mem_jacobson_of_coeff_zero_eq_zero {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0) :
    t ∈ Ideal.jacobson ⊥ :=
  mem_jacobson_of_coeff_zero_mem (zero_mem _) (by rw [ht, map_zero])

theorem coeff_zero_surjective (hF : Function.Surjective (fun x : ModP O p ↦ x ^ p)) :
    Function.Surjective (PreTilt.coeff (O := O) (p := p) 0) :=
  Perfection.coeffMonoidHom_surjective hF 0

private theorem coeff_pow_eq_zero_of_ge {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0)
    {k j : ℕ} (hkj : p ^ k ≤ j) : PreTilt.coeff k (t ^ j) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  have hk : PreTilt.coeff k t ^ p ^ k = PreTilt.coeff 0 t :=
    Perfection.coeffMonoidHom_pow_p_pow_self t k
  rw [pow_add, map_mul, map_pow, hk, ht, zero_mul]

private def tsumAux {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0) (c : ℕ → PreTilt O p) :
    PreTilt O p :=
  ⟨fun k ↦ ∑ j ∈ range (p ^ k), PreTilt.coeff k (t ^ j * c j), fun k ↦ by
    have h1 : (∑ j ∈ range (p ^ (k + 1)), PreTilt.coeff (k + 1) (t ^ j * c j)) ^ p =
        ∑ j ∈ range (p ^ (k + 1)), PreTilt.coeff k (t ^ j * c j) := by
      rw [← frobenius_def, map_sum]
      exact sum_congr rfl fun j _ ↦ by rw [frobenius_def, coeff_pow_p]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_succ k))
    have hzero : ∑ x ∈ range m, PreTilt.coeff k (t ^ (p ^ k + x) * c (p ^ k + x)) = 0 :=
      sum_eq_zero fun x _ ↦ by
        rw [map_mul, coeff_pow_eq_zero_of_ge ht (Nat.le_add_right _ _), zero_mul]
    rw [h1, hm, sum_range_add, hzero, add_zero]⟩

private theorem coeff_tsumAux {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0)
    (c : ℕ → PreTilt O p) (k : ℕ) :
    PreTilt.coeff k (tsumAux ht c) = ∑ j ∈ range (p ^ k), PreTilt.coeff k (t ^ j * c j) := rfl

private theorem tsumAux_split {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0)
    (c : ℕ → PreTilt O p) (n : ℕ) :
    tsumAux ht c = ∑ j ∈ range n, t ^ j * c j + t ^ n * tsumAux ht (fun j ↦ c (n + j)) := by
  apply PreTilt.ext; intro k
  rw [map_add, map_sum, map_mul, coeff_tsumAux, coeff_tsumAux]
  rcases le_or_gt (p ^ k) n with hkn | hnk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have h1 : ∑ x ∈ range d, PreTilt.coeff k (t ^ (p ^ k + x) * c (p ^ k + x)) = 0 :=
      sum_eq_zero fun x _ ↦ by
        rw [map_mul, coeff_pow_eq_zero_of_ge ht (Nat.le_add_right _ _), zero_mul]
    have h2 : PreTilt.coeff k (t ^ (p ^ k + d)) = 0 :=
      coeff_pow_eq_zero_of_ge ht (Nat.le_add_right _ _)
    rw [sum_range_add, h1, h2, add_zero, zero_mul, add_zero]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnk.le
    have hp : p ^ k = d + n := by omega
    conv_lhs => rw [hd, sum_range_add]
    congr 1
    have hzero : ∑ x ∈ range n,
        PreTilt.coeff k (t ^ n) * PreTilt.coeff k (t ^ (d + x) * c (n + (d + x))) = 0 :=
      sum_eq_zero fun x _ ↦ by
        rw [← map_mul, ← mul_assoc, ← pow_add, map_mul,
          coeff_pow_eq_zero_of_ge ht (by omega : p ^ k ≤ n + (d + x)), zero_mul]
    rw [mul_sum, hp, sum_range_add, hzero, add_zero]
    exact sum_congr rfl fun j _ ↦ by rw [← map_mul, ← mul_assoc, ← pow_add]

theorem isAdicComplete_of_coeff_zero_eq_zero {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0) :
    IsAdicComplete (Ideal.span {t}) (PreTilt O p) where
  haus' x hx := ext fun k ↦ by
    have hk := hx (p ^ k)
    rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hk
    obtain ⟨c, rfl⟩ := hk
    rw [map_zero, map_mul, coeff_pow_eq_zero_of_ge ht le_rfl, zero_mul]
  prec' f hf := by
    classical
    have hd (n : ℕ) : ∃ c : PreTilt O p, t ^ n * c = f (n + 1) - f n := by
      have h := SModEq.sub_mem.mp (hf (Nat.le_succ n)).symm
      rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
      exact h.imp fun _ hc ↦ hc.symm
    choose c hc using hd
    refine ⟨f 0 + tsumAux ht c, fun n ↦ ?_⟩
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, tsumAux_split ht c n]
    have htel : ∑ j ∈ range n, t ^ j * c j = f n - f 0 := by
      simp only [hc]; exact sum_range_sub f n
    exact ⟨-(tsumAux ht fun j ↦ c (n + j)), by linear_combination -htel⟩

theorem isAdicComplete_of_coeff_zero_pow_eq_zero {w : PreTilt O p} {m : ℕ} (hm : m ≠ 0)
    (hw : PreTilt.coeff 0 w ^ m = 0) : IsAdicComplete (Ideal.span {w}) (PreTilt O p) := by
  have : IsAdicComplete (Ideal.span {w ^ m}) (PreTilt O p) :=
    isAdicComplete_of_coeff_zero_eq_zero (by rw [map_pow, hw])
  rw [← Ideal.span_singleton_pow] at this
  exact IsAdicComplete.of_pow_le_of_pow_le (I := Ideal.span {w} ^ m) (k := m) (l := 1) le_rfl
    (by rw [pow_one]; exact Ideal.pow_le_self hm)

end PreTilt

namespace WittVector

theorem IsDistinguished.mem_nonZeroDivisors_of_perfectRing {p : ℕ} [Fact p.Prime] {S : Type*}
    [CommRing S] [CharP S p] [PerfectRing S p] {ξ : WittVector p S} (hξ : ξ.IsDistinguished) :
    ξ ∈ (WittVector p S)⁰ := by
  have : IsReduced S := TauCeti.isReduced_of_perfectRing S p
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ
  set a := ξ.coeff 0
  have hstep {x : WittVector p S} (hx : ξ * x = 0) :
      ∃ x' : WittVector p S, x = p * x' ∧ ξ * x' = 0 := by
    obtain ⟨x', hx'⟩ : ∃ x' : WittVector p S, x = teichmuller p (x.coeff 0) + p * x' := by
      simpa only [range_one, sum_singleton, pow_zero, pow_one, mul_one,
        teichmullerCoeff_zero] using exists_eq_sum_teichmullerCoeff_add_pow_mul x 1
    have hax₀ : a * x.coeff 0 = 0 := by
      simpa only [mul_coeff_zero, zero_coeff] using congrArg (coeff · 0) hx
    have hteich : teichmuller p a * teichmuller p (x.coeff 0) = 0 := by
      rw [← map_mul, hax₀, teichmuller_zero]
    have hp_prod : (u * teichmuller p (x.coeff 0) + teichmuller p a * x' + p * u * x') *
        (p : WittVector p S) = 0 := by
      have hexp : (teichmuller p a + p * u) * (teichmuller p (x.coeff 0) + p * x') =
          teichmuller p a * teichmuller p (x.coeff 0) +
            (u * teichmuller p (x.coeff 0) + teichmuller p a * x' + p * u * x') * p := by ring
      rw [← hu, ← hx', hx, hteich, zero_add] at hexp
      exact hexp.symm
    have hc0 : (u : WittVector p S).coeff 0 * x.coeff 0 + a * x'.coeff 0 = 0 := by
      simpa only [add_coeff_zero, mul_coeff_zero, teichmuller_coeff_zero, coeff_p_zero, zero_mul,
        add_zero, zero_coeff] using congrArg (coeff · 0) (eq_zero_of_p_mul_eq_zero _ hp_prod)
    have hsq : (u : WittVector p S).coeff 0 * x.coeff 0 ^ 2 = 0 := by
      calc
        (u : WittVector p S).coeff 0 * x.coeff 0 ^ 2 =
            x.coeff 0 * ((u : WittVector p S).coeff 0 * x.coeff 0 + a * x'.coeff 0) -
              (a * x.coeff 0) * x'.coeff 0 := by ring
        _ = 0 := by rw [hc0, hax₀, mul_zero, zero_mul, sub_zero]
    have hu0 : IsUnit ((u : WittVector p S).coeff 0) := isUnit_iff_isUnit_coeff_zero.mp u.isUnit
    have hx0 : x.coeff 0 = 0 :=
      IsNilpotent.eq_zero ⟨2, hu0.mul_right_inj.mp (hsq.trans (mul_zero _).symm)⟩
    have hx_eq : x = p * x' := by rw [hx', hx0, teichmuller_zero, zero_add]
    exact ⟨x', hx_eq, eq_zero_of_p_mul_eq_zero _ (by linear_combination hx - ξ * hx_eq)⟩
  have hpow (n : ℕ) :
      ∀ {x : WittVector p S}, ξ * x = 0 → (p : WittVector p S) ^ n ∣ x := by
    induction n with
    | zero => intro x _; simp
    | succ n ih =>
      intro x hx
      obtain ⟨x', rfl, hx'⟩ := hstep hx
      exact pow_succ' (p : WittVector p S) n ▸ mul_dvd_mul_left _ (ih hx')
  refine mem_nonZeroDivisors_iff_left.mpr fun x hx ↦
    IsHausdorff.haus (isAdicCompleteIdealSpanP (p := p) (k := S)).toIsHausdorff x fun n ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hpow n hx

end WittVector
end

section
-- permanence
open Ideal
open scoped nonZeroDivisors

section Helpers

private theorem isUnit_of_add_isUnit_of_mem_jacobson {R : Type*} [CommRing R] {a b : R}
    (ha : a ∈ Ring.jacobson R) (hab : IsUnit (a + b)) : IsUnit b := by
  have := isLocalHom_of_le_jacobson_bot (Ring.jacobson R) (by rw [Ideal.jacobson_bot])
  exact isUnit_of_map_unit (Ideal.Quotient.mk (Ring.jacobson R)) b <| by
    simpa only [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add] using
      hab.map (Ideal.Quotient.mk (Ring.jacobson R))

private theorem isDistinguished_p_add_teichmuller_mul_of_mem_jacobson {p : ℕ} [Fact p.Prime]
    {S : Type*} [CommRing S] [CharP S p] {w : S} (hw : w ∈ Ideal.jacobson ⊥)
    (α : WittVector p S) :
    ((p : WittVector p S) + WittVector.teichmuller p w * α).IsDistinguished := by
  obtain ⟨v, hv⟩ := WittVector.exists_eq_teichmuller_add_verschiebung
    (WittVector.teichmuller p w * α)
  have hv0 : v.coeff 0 = (WittVector.teichmuller p w * α).coeff 1 := by
    rw [hv, WittVector.teichmuller_add_verschiebung_coeff_succ]
  have h_eq : (p : WittVector p S) + WittVector.teichmuller p w * α =
      WittVector.teichmuller p ((WittVector.teichmuller p w * α).coeff 0) +
        WittVector.verschiebung (1 + v) := by
    rw [map_add, ← map_one (WittVector.frobenius (p := p) (R := S)),
      WittVector.verschiebung_frobenius]
    linear_combination hv
  rw [WittVector.isDistinguished_iff, h_eq, WittVector.teichmuller_add_verschiebung_coeff_succ,
    WittVector.add_coeff_zero, WittVector.one_coeff_zero, hv0, WittVector.mul_coeff_one_charP,
    WittVector.teichmuller_coeff_pos p w 1 one_pos, mul_zero, add_zero, add_comm,
    WittVector.teichmuller_coeff_zero]
  have hwp : w ^ p ∈ Ring.jacobson S := by
    simpa only [Ideal.jacobson_bot] using
      Ideal.pow_mem_of_mem _ hw p (Fact.out : p.Prime).pos
  exact bcm_mem_jacobson.mp hwp (α.coeff 1)

end Helpers

namespace TauCeti.Perfectoid

namespace IsIntegralPerfectoid

section Kernel

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)]

theorem isDistinguished_of_ker_fontaineTheta_eq_span {ξ : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A p) = span {ξ}) : ξ.IsDistinguished := by
  have hp : p.Prime := Fact.out
  obtain ⟨π, hπp, hπc⟩ := exists_adic_element (p := p) (A := A)
  have hπjac : π ∈ Ideal.jacobson (⊥ : Ideal A) := by
    have hj := IsAdicComplete.le_jacobson_bot (span {π}) (mem_span_singleton_self π)
    exact hj
  obtain ⟨w, hw⟩ := PreTilt.coeff_zero_surjective (frobenius_surjective (p := p) (A := A))
    (Ideal.Quotient.mk (span {(p : A)}) π)
  have hw_jac : w ∈ Ideal.jacobson ⊥ := PreTilt.mem_jacobson_of_coeff_zero_mem hπjac hw
  have hpdvd : (p : A) ∣ w.untilt - π := by
    rw [← mem_span_singleton, ← Ideal.Quotient.eq, PreTilt.mk_untilt_eq_coeff_zero, hw]
  have hassoc : Associated π w.untilt :=
    TauCeti.associated_of_mul_dvd_sub_of_mem_jacobson
      (Ideal.pow_mem_of_mem _ hπjac (p - 1) (Nat.sub_pos_of_lt hp.one_lt))
      (by rw [← pow_succ', Nat.sub_add_cancel hp.one_le]; exact hπp.trans hpdvd)
  obtain ⟨c, hc⟩ := hassoc.pow_pow.dvd_iff_dvd_left.mp hπp
  obtain ⟨γ, rfl⟩ := surjective_fontaineTheta (p := p) (A := A) c
  let α : WittVector p (PreTilt A p) := -(WittVector.teichmuller p (w ^ (p - 1)) * γ)
  let η : WittVector p (PreTilt A p) :=
    (p : WittVector p (PreTilt A p)) + WittVector.teichmuller p w * α
  have hη_mem : η ∈ RingHom.ker (WittVector.fontaineTheta A p) := by
    rw [RingHom.mem_ker]
    have hmul : WittVector.teichmuller p w * α = -(WittVector.teichmuller p (w ^ p) * γ) := by
      simp only [α, mul_neg, ← mul_assoc, ← map_mul, ← pow_succ', Nat.sub_add_cancel hp.one_le]
    rw [show η = p + WittVector.teichmuller p w * α from rfl, hmul, map_add, map_natCast, map_neg,
      map_mul, WittVector.fontaineTheta_teichmuller, map_pow, hc]
    ring
  rw [hξ, mem_span_singleton] at hη_mem
  obtain ⟨y, hy⟩ := hη_mem
  have hη_dist : η.IsDistinguished :=
    isDistinguished_p_add_teichmuller_mul_of_mem_jacobson hw_jac α
  have hξ_mem : WittVector.fontaineTheta A p ξ = 0 :=
    RingHom.mem_ker.mp (hξ ▸ mem_span_singleton_self ξ)
  have hξ0_coeff : PreTilt.coeff 0 (ξ.coeff 0) = 0 := by
    rw [← WittVector.mk_fontaineTheta, hξ_mem, map_zero]
  have hξ0_jac : ξ.coeff 0 ∈ Ideal.jacobson ⊥ :=
    PreTilt.mem_jacobson_of_coeff_zero_eq_zero hξ0_coeff
  have hξ0p_mul_jac : ξ.coeff 0 ^ p * y.coeff 1 ∈ Ring.jacobson (PreTilt A p) := by
    simpa only [Ideal.jacobson_bot] using
      Ideal.mul_mem_right (y.coeff 1) _ (Ideal.pow_mem_of_mem _ hξ0_jac p hp.pos)
  rw [WittVector.isDistinguished_iff, hy, WittVector.mul_coeff_one_charP] at hη_dist
  exact WittVector.isDistinguished_iff.mpr
    (isUnit_of_mul_isUnit_right (isUnit_of_add_isUnit_of_mem_jacobson hξ0p_mul_jac hη_dist))
end Kernel
end IsIntegralPerfectoid
end TauCeti.Perfectoid
end

section
-- mapEquiv
namespace WittVector

section Functoriality
variable {p : ℕ} [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

theorem map_comp (g : S →+* T) (f : R →+* S) :
    (map (p := p) g).comp (map f) = map (g.comp f) := by
  ext x n; simp only [RingHom.comp_apply, map_coeff]

 noncomputable def mapEquiv (e : R ≃+* S) : WittVector p R ≃+* WittVector p S :=
  { map (p := p) e.toRingHom with
    toFun := map e.toRingHom
    invFun := map e.symm.toRingHom
    left_inv x := by
      rw [← RingHom.comp_apply, map_comp, e.symm_toRingHom_comp_toRingHom, map_id, RingHom.id_apply]
    right_inv y := by
      rw [← RingHom.comp_apply, map_comp, e.toRingHom_comp_symm_toRingHom, map_id,
        RingHom.id_apply] }

theorem mapEquiv_def (e : R ≃+* S) : (mapEquiv (p := p) e).toRingHom = map e.toRingHom := rfl

@[simp] theorem mapEquiv_apply (e : R ≃+* S) (x : WittVector p R) :
    mapEquiv (p := p) e x = map e.toRingHom x := rfl

@[simp] theorem mapEquiv_symm_apply (e : R ≃+* S) (y : WittVector p S) :
    (mapEquiv (p := p) e).symm y = map e.symm.toRingHom y := rfl

theorem coeff_mapEquiv (e : R ≃+* S) (x : WittVector p R) (n : ℕ) :
    (mapEquiv (p := p) e x).coeff n = e (x.coeff n) := rfl

@[simp] theorem mapEquiv_refl :
    mapEquiv (p := p) (RingEquiv.refl R) = RingEquiv.refl (WittVector p R) := by ext x n; rfl

@[simp] theorem mapEquiv_symm (e : R ≃+* S) :
    (mapEquiv (p := p) e).symm = mapEquiv (p := p) e.symm := rfl

theorem mapEquiv_trans (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    (mapEquiv (p := p) e₁).trans (mapEquiv e₂) = mapEquiv (e₁.trans e₂) := by ext x n; rfl
end Functoriality

end WittVector
end

section
-- untilt
open Ideal

theorem IsAdicComplete.span_singleton_of_mem_radical {R : Type*} [CommRing R] {ϖ a : R}
    [IsAdicComplete (span {ϖ}) R] (ha : a ∈ (span {ϖ}).radical) :
    IsAdicComplete (span {a}) R := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact IsAdicComplete.of_subsingleton _ _
  obtain ⟨m, hm⟩ := ha
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [pow_zero] at hm
    obtain ⟨c, hc⟩ := mem_span_singleton.mp hm
    exact (IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self ϖ)
      (isUnit_iff_exists_inv.mpr ⟨c, hc.symm⟩)).elim
  · have : IsAdicComplete (span {a ^ m}) R := IsAdicComplete.span_singleton_of_mem hm
    rw [← span_singleton_pow] at this
    exact IsAdicComplete.of_pow_le_of_pow_le (I := span {a} ^ m) (k := m) (l := 1) le_rfl
      ((pow_one _).trans_le (Ideal.pow_le_self hm0))

namespace Perfection

section QuotientRingEquiv

variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] (I : Ideal R)
  [CharP (R ⧸ I) p] [IsAdicComplete I R]

noncomputable def modIdealRingEquiv : Perfection R p ≃+* Perfection (R ⧸ I) p :=
  { quotientMulEquiv p I with
    map_add' := (map p (Ideal.Quotient.mk I)).map_add }

theorem modIdealRingEquiv_def :
    (modIdealRingEquiv p I).toRingHom = map p (Ideal.Quotient.mk I) := by rfl

@[simp]
theorem toMulEquiv_modIdealRingEquiv :
    (modIdealRingEquiv p I : Perfection R p ≃* Perfection (R ⧸ I) p) =
      quotientMulEquiv p I := by rfl

variable {p I}

@[simp]
theorem coeff_modIdealRingEquiv (x : Perfection R p) (n : ℕ) :
    coeff (R ⧸ I) p n (modIdealRingEquiv p I x) = Ideal.Quotient.mk I (coeff R p n x) := by rfl

theorem coeff_zero_modIdealRingEquiv_symm (x : Perfection (R ⧸ I) p) :
    coeff R p 0 ((modIdealRingEquiv p I).symm x) = teichmuller₀ p I x :=
  coeff_zero_symm_quotientMulEquiv x

@[simp]
theorem coeff_modIdealRingEquiv_symm (x : Perfection (R ⧸ I) p) (n : ℕ) :
    coeff R p n ((modIdealRingEquiv p I).symm x) =
      teichmuller₀ p I ((pthRootMonoidHom (R ⧸ I) p)^[n] x) :=
  coeffMonoidHom_symm_quotientMulEquiv x n

end QuotientRingEquiv

end Perfection

namespace WittVector.IsDistinguished

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  {ϖ : S} {ξ : WittVector p S}


theorem span_pair_p_eq (hξ : ξ.IsDistinguished) :
    span {ξ, (p : WittVector p S)} = span {(p : WittVector p S), teichmuller p (ξ.coeff 0)} := by
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ
  ext w
  simp only [mem_span_pair]
  exact ⟨fun ⟨a, b, hw⟩ ↦ ⟨a * u + b, a, by linear_combination hw - a * hu⟩,
    fun ⟨a, b, hw⟩ ↦ ⟨b, a - b * u, by linear_combination hw + b * hu⟩⟩

theorem map_span_p_teichmuller_coeff_zero (hξ : ξ.IsDistinguished) :
    (span {(p : WittVector p S), teichmuller p (ξ.coeff 0)}).map (Ideal.Quotient.mk (span {ξ})) =
      span {(p : WittVector p S ⧸ span {ξ})} := by
  rw [← hξ.span_pair_p_eq, map_span, Set.image_pair, Ideal.Quotient.mk_singleton_self,
    span_insert_zero, map_natCast]

noncomputable def modPQuotientEquiv (hξ : ξ.IsDistinguished) :
    ModP (WittVector p S ⧸ span {ξ}) p ≃+* S ⧸ span {ξ.coeff 0} :=
  (quotEquivOfEq (hξ.map_span_p_teichmuller_coeff_zero.symm.trans
      (hξ.map_span_p_teichmuller (dvd_refl _)))).trans
    (hξ.quotientTeichmullerEquiv (dvd_refl _))

theorem modPQuotientEquiv_def (hξ : ξ.IsDistinguished) :
    (hξ.modPQuotientEquiv.toRingHom.comp
        (Ideal.Quotient.mk (span {(p : WittVector p S ⧸ span {ξ})}))).comp (Ideal.Quotient.mk (span {ξ})) =
      (Ideal.Quotient.mk (span {ξ.coeff 0})).comp constantCoeff := by
  ext w
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, modPQuotientEquiv, RingEquiv.trans_apply, quotEquivOfEq_mk,
    quotientTeichmullerEquiv_mk_mk, constantCoeff_apply]

@[simp]
theorem modPQuotientEquiv_mk_mk (hξ : ξ.IsDistinguished) (w : WittVector p S) :
    hξ.modPQuotientEquiv
        (Ideal.Quotient.mk (span {(p : WittVector p S ⧸ span {ξ})}) (Ideal.Quotient.mk (span {ξ}) w)) =
      Ideal.Quotient.mk (span {ξ.coeff 0}) (w.coeff 0) :=
  RingHom.congr_fun hξ.modPQuotientEquiv_def w

@[simp]
theorem modPQuotientEquiv_symm_mk (hξ : ξ.IsDistinguished) (s : S) :
    hξ.modPQuotientEquiv.symm (Ideal.Quotient.mk (span {ξ.coeff 0}) s) =
      Ideal.Quotient.mk (span {(p : WittVector p S ⧸ span {ξ})})
        (Ideal.Quotient.mk (span {ξ}) (teichmuller p s)) := by
  rw [RingEquiv.symm_apply_eq, modPQuotientEquiv_mk_mk, teichmuller_coeff_zero]

theorem isUnit_natCast_quotient_iff (hξ : ξ.IsDistinguished) (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical)
    [IsAdicComplete (span {ϖ}) S] :
    IsUnit (p : WittVector p S ⧸ span {ξ}) ↔ IsUnit ϖ := by
  constructor
  · intro hp
    have hsubA : Subsingleton (ModP (WittVector p S ⧸ span {ξ}) p) :=
      Ideal.Quotient.subsingleton_iff.mpr
        (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton_self _) hp)
    have hsubS : Subsingleton (S ⧸ span {ξ.coeff 0}) :=
      hξ.modPQuotientEquiv.symm.injective.subsingleton
    have hu0 : IsUnit (ξ.coeff 0) :=
      span_singleton_eq_top.mp (Ideal.Quotient.subsingleton_iff.mp hsubS)
    obtain ⟨m, hm⟩ := hξ₀
    exact isUnit_of_dvd_unit (mem_span_singleton.mp hm) (hu0.pow m)
  · intro hϖ
    have : Subsingleton S := by
      by_contra hnt
      rw [not_subsingleton_iff_nontrivial] at hnt
      exact IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self ϖ) hϖ
    have : Subsingleton (WittVector p S) :=
      (WittVector.teichmullerCoeff_injective (p := p) (R := S)).subsingleton
    have : Subsingleton (WittVector p S ⧸ span {ξ}) :=
      Ideal.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)
    exact isUnit_of_subsingleton _

theorem not_isUnit_natCast_quotient_iff (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S] :
    ¬IsUnit (p : WittVector p S ⧸ span {ξ}) ↔ ¬IsUnit ϖ :=
  (hξ.isUnit_natCast_quotient_iff hξ₀).not

theorem not_isUnit_natCast_quotient (hξ : ξ.IsDistinguished) (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical)
    [IsAdicComplete (span {ϖ}) S] [Nontrivial S] :
    ¬IsUnit (p : WittVector p S ⧸ span {ξ}) :=
  (hξ.not_isUnit_natCast_quotient_iff hξ₀).mpr
    (IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self ϖ))

theorem fact_not_isUnit_natCast_quotient (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S] [Nontrivial S] :
    Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ}) :=
  ⟨hξ.not_isUnit_natCast_quotient hξ₀⟩

theorem charP_quotient_coeff_zero (hξ : ξ.IsDistinguished)
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] :
    CharP (S ⧸ span {ξ.coeff 0}) p := by
  have : Nontrivial (ModP (WittVector p S ⧸ span {ξ}) p) := inferInstance
  have : Nontrivial (S ⧸ span {ξ.coeff 0}) := hξ.modPQuotientEquiv.symm.toEquiv.nontrivial
  exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by rw [← map_natCast (Ideal.Quotient.mk _), CharP.cast_eq_zero S p, map_zero])

noncomputable def preTiltQuotientEquiv (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] :
    S ≃+* PreTilt (WittVector p S ⧸ span {ξ}) p :=
  let : CharP (S ⧸ span {ξ.coeff 0}) p := hξ.charP_quotient_coeff_zero
  let : IsAdicComplete (span {ξ.coeff 0}) S := IsAdicComplete.span_singleton_of_mem_radical hξ₀
  ((PerfectionMap.id p S).equiv.trans (Perfection.modIdealRingEquiv p (span {ξ.coeff 0}))).trans
    (Perfection.mapEquiv p hξ.modPQuotientEquiv.symm)

theorem preTiltQuotientEquiv_def (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] :
    let : CharP (S ⧸ span {ξ.coeff 0}) p := hξ.charP_quotient_coeff_zero
    let : IsAdicComplete (span {ξ.coeff 0}) S := IsAdicComplete.span_singleton_of_mem_radical hξ₀
    (hξ.preTiltQuotientEquiv hξ₀).toRingHom =
      (Perfection.map p hξ.modPQuotientEquiv.symm.toRingHom).comp
        ((Perfection.modIdealRingEquiv p (span {ξ.coeff 0})).toRingHom.comp
          (PerfectionMap.id p S).equiv.toRingHom) := by
  let : CharP (S ⧸ span {ξ.coeff 0}) p := hξ.charP_quotient_coeff_zero
  let : IsAdicComplete (span {ξ.coeff 0}) S := IsAdicComplete.span_singleton_of_mem_radical hξ₀
  exact RingHom.ext fun s ↦
    RingHom.congr_fun (Perfection.mapEquiv_toRingHom p hξ.modPQuotientEquiv.symm) _

@[simp]
theorem coeff_preTiltQuotientEquiv (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] (s : S) (n : ℕ) :
    PreTilt.coeff n (hξ.preTiltQuotientEquiv hξ₀ s) =
      Ideal.Quotient.mk (span {(p : WittVector p S ⧸ span {ξ})})
        (Ideal.Quotient.mk (span {ξ})
          (teichmuller p ((_root_.frobeniusEquiv S p).symm^[n] s))) := by
  let : CharP (S ⧸ span {ξ.coeff 0}) p := hξ.charP_quotient_coeff_zero
  let : IsAdicComplete (span {ξ.coeff 0}) S := IsAdicComplete.span_singleton_of_mem_radical hξ₀
  rw [PreTilt.coeff_def]
  exact (Perfection.coeff_mapEquiv hξ.modPQuotientEquiv.symm
      (Perfection.modIdealRingEquiv p (span {ξ.coeff 0}) ((PerfectionMap.id p S).equiv s)) n).trans
    (by rw [Perfection.coeff_modIdealRingEquiv, hξ.modPQuotientEquiv_symm_mk]; rfl)

@[simp]
theorem mk_preTiltQuotientEquiv_symm (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] (x : PreTilt (WittVector p S ⧸ span {ξ}) p) :
    Ideal.Quotient.mk (span {ξ.coeff 0}) ((hξ.preTiltQuotientEquiv hξ₀).symm x) =
      hξ.modPQuotientEquiv (PreTilt.coeff 0 x) := by
  apply hξ.modPQuotientEquiv.symm.injective
  rw [hξ.modPQuotientEquiv_symm_mk, hξ.modPQuotientEquiv.symm_apply_apply]
  have h := hξ.coeff_preTiltQuotientEquiv hξ₀ ((hξ.preTiltQuotientEquiv hξ₀).symm x) 0
  rw [Function.iterate_zero_apply, RingEquiv.apply_symm_apply] at h
  exact h.symm

@[simp]
theorem untilt_preTiltQuotientEquiv (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})]
    [IsAdicComplete (span {(p : WittVector p S ⧸ span {ξ})}) (WittVector p S ⧸ span {ξ})] (s : S) :
    (hξ.preTiltQuotientEquiv hξ₀ s).untilt =
      Ideal.Quotient.mk (span {ξ}) (teichmuller p s) := by
  have : ExpChar S p := .prime (Fact.out : p.Prime)
  refine Perfection.teichmuller_spec (p := p) (I := span {(p : WittVector p S ⧸ span {ξ})}) fun n ↦ ?_
  let rn : S := (_root_.frobeniusEquiv S p).symm^[n] s
  refine ⟨Ideal.Quotient.mk (span {ξ}) (teichmuller p rn), ?_, ?_⟩
  · rw [← PreTilt.coeff_def, hξ.coeff_preTiltQuotientEquiv hξ₀ s n]
  · rw [← map_pow, ← map_pow, iterate_frobeniusEquiv_symm_pow_p_pow S p s n]
    exact SModEq.refl _

noncomputable def wittPreTiltQuotientEquiv (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] :
    WittVector p S ≃+* WittVector p (PreTilt (WittVector p S ⧸ span {ξ}) p) :=
  WittVector.mapEquiv (hξ.preTiltQuotientEquiv hξ₀)

theorem wittPreTiltQuotientEquiv_def (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] :
    (hξ.wittPreTiltQuotientEquiv hξ₀).toRingHom =
      WittVector.map (hξ.preTiltQuotientEquiv hξ₀).toRingHom := by rfl

@[simp]
theorem coeff_wittPreTiltQuotientEquiv (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] (w : WittVector p S) (n : ℕ) :
    (hξ.wittPreTiltQuotientEquiv hξ₀ w).coeff n = hξ.preTiltQuotientEquiv hξ₀ (w.coeff n) := by rfl

@[simp]
theorem coeff_wittPreTiltQuotientEquiv_symm (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})] (y : WittVector p (PreTilt (WittVector p S ⧸ span {ξ}) p)) (n : ℕ) :
    ((hξ.wittPreTiltQuotientEquiv hξ₀).symm y).coeff n =
      (hξ.preTiltQuotientEquiv hξ₀).symm (y.coeff n) := by rfl

@[simp]
theorem fontaineTheta_wittPreTiltQuotientEquiv (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})]
    [IsAdicComplete (span {(p : WittVector p S ⧸ span {ξ})}) (WittVector p S ⧸ span {ξ})] (w : WittVector p S) :
    WittVector.fontaineTheta (WittVector p S ⧸ span {ξ}) p (hξ.wittPreTiltQuotientEquiv hξ₀ w) =
      Ideal.Quotient.mk (span {ξ}) w := by
  apply (IsHausdorff.eq_iff_smodEq (I := span {(p : WittVector p S ⧸ span {ξ})})).mpr fun n ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top]
  let qA := Ideal.Quotient.mk (span {(p : WittVector p S ⧸ span {ξ})} ^ n)
  suffices hq : qA.comp ((WittVector.fontaineTheta (WittVector p S ⧸ span {ξ}) p).comp
      (hξ.wittPreTiltQuotientEquiv hξ₀).toRingHom) = qA.comp (Ideal.Quotient.mk (span {ξ})) by
    exact SModEq.idealQuotientMk.mpr (RingHom.congr_fun hq w)
  refine WittVector.eq_of_apply_teichmuller_eq _ _ ⟨n, ?_⟩ fun s ↦ ?_
  · rw [← map_natCast qA, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (mem_span_singleton_self _) n
  · change qA (WittVector.fontaineTheta (WittVector p S ⧸ span {ξ}) p
        (WittVector.map (hξ.preTiltQuotientEquiv hξ₀ : S →+* _) (teichmuller p s))) =
      qA (Ideal.Quotient.mk (span {ξ}) (teichmuller p s))
    rw [WittVector.map_teichmuller, RingEquiv.coe_toRingHom, WittVector.fontaineTheta_teichmuller,
      hξ.untilt_preTiltQuotientEquiv hξ₀ s]

theorem fontaineTheta_comp_wittPreTiltQuotientEquiv (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})]
    [IsAdicComplete (span {(p : WittVector p S ⧸ span {ξ})}) (WittVector p S ⧸ span {ξ})] :
    (WittVector.fontaineTheta (WittVector p S ⧸ span {ξ}) p).comp
        (hξ.wittPreTiltQuotientEquiv hξ₀).toRingHom =
      Ideal.Quotient.mk (span {ξ}) :=
  RingHom.ext (hξ.fontaineTheta_wittPreTiltQuotientEquiv hξ₀)

theorem ker_fontaineTheta_quotient (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ})]
    [IsAdicComplete (span {(p : WittVector p S ⧸ span {ξ})}) (WittVector p S ⧸ span {ξ})] :
    RingHom.ker (WittVector.fontaineTheta (WittVector p S ⧸ span {ξ}) p) =
      span {hξ.wittPreTiltQuotientEquiv hξ₀ ξ} := by
  ext y
  rw [RingHom.mem_ker, mem_span_singleton]
  let e := hξ.wittPreTiltQuotientEquiv hξ₀
  have hy : WittVector.fontaineTheta (WittVector p S ⧸ span {ξ}) p y =
      Ideal.Quotient.mk (span {ξ}) (e.symm y) := by
    rw [← hξ.fontaineTheta_wittPreTiltQuotientEquiv hξ₀ (e.symm y), e.apply_symm_apply]
  rw [hy, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨e c, e.symm.injective (by
      rw [map_mul, e.symm_apply_apply, e.symm_apply_apply]; exact hc)⟩,
    fun ⟨c, hc⟩ ↦ ⟨e.symm c, by
      have hc' := congrArg e.symm hc
      rwa [map_mul, e.symm_apply_apply] at hc'⟩⟩

theorem isIntegralPerfectoid_quotient (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S] :
    TauCeti.Perfectoid.IsIntegralPerfectoid p (WittVector p S ⧸ span {ξ}) := by
  let a : S := (_root_.frobeniusEquiv S p).symm (ξ.coeff 0)
  have hap : a ^ p = ξ.coeff 0 := frobeniusEquiv_symm_pow_p S p (ξ.coeff 0)
  have ha_rad : a ∈ (span {ϖ}).radical := by
    obtain ⟨m, hm⟩ := hξ₀
    exact ⟨p * m, by rw [pow_mul, hap]; exact hm⟩
  have : IsAdicComplete (span {a}) S := IsAdicComplete.span_singleton_of_mem_radical ha_rad
  let πA : WittVector p S ⧸ span {ξ} := Ideal.Quotient.mk (span {ξ}) (teichmuller p a)
  have ha_mem : ξ.coeff 0 ∈ (span {a}).radical :=
    ⟨1, by
      rw [pow_one, ← hap]
      exact (span {a}).pow_mem_of_mem (mem_span_singleton_self a) p (Fact.out : p.Prime).pos⟩
  have hπA_comp : IsAdicComplete (span {πA}) (WittVector p S ⧸ span {ξ}) :=
    hξ.isAdicComplete_quotient ha_mem
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ
  have hπA_dvd : πA ^ p ∣ (p : WittVector p S ⧸ span {ξ}) := by
    refine ⟨-Ideal.Quotient.mk (span {ξ}) (↑u⁻¹ : WittVector p S), ?_⟩
    have hq : Ideal.Quotient.mk (span {ξ}) (teichmuller p (ξ.coeff 0)) +
        (p : WittVector p S ⧸ span {ξ}) * Ideal.Quotient.mk (span {ξ}) (u : WittVector p S) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (span {ξ})), ← map_mul, ← map_add, ← hu,
        Ideal.Quotient.mk_singleton_self]
    have hu' : Ideal.Quotient.mk (span {ξ}) (u : WittVector p S) *
        Ideal.Quotient.mk (span {ξ}) (↑u⁻¹ : WittVector p S) = 1 := by
      rw [← map_mul, u.mul_inv, map_one]
    have hπp : πA ^ p = Ideal.Quotient.mk (span {ξ}) (teichmuller p (ξ.coeff 0)) := by
      rw [← map_pow, ← map_pow, hap]
    rw [hπp]
    linear_combination hq * Ideal.Quotient.mk (span {ξ}) (↑u⁻¹ : WittVector p S) -
      (p : WittVector p S ⧸ span {ξ}) * hu'
  refine {
    exists_adic_element := ⟨πA, hπA_dvd, hπA_comp⟩
    frobenius_surjective := fun z ↦ ?_
    theta_kernel_principal := fun hpA hcA ↦ ?_
  }
  · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (hξ.modPQuotientEquiv z)
    let r : S := (_root_.frobeniusEquiv S p).symm s
    refine ⟨hξ.modPQuotientEquiv.symm (Ideal.Quotient.mk (span {ξ.coeff 0}) r), ?_⟩
    dsimp only
    rw [← map_pow, ← map_pow, frobeniusEquiv_symm_pow_p, hs, hξ.modPQuotientEquiv.symm_apply_apply]
  · let : Fact (¬IsUnit (p : WittVector p S ⧸ span {ξ})) := ⟨hpA⟩
    let := hcA
    exact ⟨⟨hξ.wittPreTiltQuotientEquiv hξ₀ ξ, hξ.ker_fontaineTheta_quotient hξ₀⟩⟩

end WittVector.IsDistinguished

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

section Converse

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [IsIntegralPerfectoid p B]
  [Fact ¬IsUnit (p : B)]

noncomputable def quotientKerFontaineThetaEquiv :
    WittVector p (PreTilt B p) ⧸ RingHom.ker (WittVector.fontaineTheta B p) ≃+* B :=
  RingHom.quotientKerEquivOfSurjective (surjective_fontaineTheta (p := p) (A := B))

theorem quotientKerFontaineThetaEquiv_def :
    quotientKerFontaineThetaEquiv (p := p) (B := B) =
      RingHom.quotientKerEquivOfSurjective (surjective_fontaineTheta (p := p) (A := B)) := by rfl

@[simp]
theorem quotientKerFontaineThetaEquiv_mk (w : WittVector p (PreTilt B p)) :
    quotientKerFontaineThetaEquiv (p := p) (B := B)
        (Ideal.Quotient.mk (RingHom.ker (WittVector.fontaineTheta B p)) w) =
      WittVector.fontaineTheta B p w := by rfl

theorem isAdicComplete_preTilt_of_ker_fontaineTheta_eq_span {η : WittVector p (PreTilt B p)}
    (hη : RingHom.ker (WittVector.fontaineTheta B p) = span {η}) :
    IsAdicComplete (span {η.coeff 0}) (PreTilt B p) := by
  have hθ0 : WittVector.fontaineTheta B p η = 0 :=
    RingHom.mem_ker.mp (hη ▸ mem_span_singleton_self η)
  refine PreTilt.isAdicComplete_of_coeff_zero_eq_zero ?_
  rw [← WittVector.mk_fontaineTheta, hθ0, map_zero]

noncomputable def quotientSpanFontaineThetaEquiv {η : WittVector p (PreTilt B p)}
    (hη : RingHom.ker (WittVector.fontaineTheta B p) = span {η}) :
    WittVector p (PreTilt B p) ⧸ span {η} ≃+* B :=
  (quotEquivOfEq hη.symm).trans (quotientKerFontaineThetaEquiv (p := p) (B := B))

theorem quotientSpanFontaineThetaEquiv_def {η : WittVector p (PreTilt B p)}
    (hη : RingHom.ker (WittVector.fontaineTheta B p) = span {η}) :
    quotientSpanFontaineThetaEquiv hη =
      (quotEquivOfEq hη.symm).trans (quotientKerFontaineThetaEquiv (p := p) (B := B)) := by rfl

@[simp]
theorem quotientSpanFontaineThetaEquiv_mk {η : WittVector p (PreTilt B p)}
    (hη : RingHom.ker (WittVector.fontaineTheta B p) = span {η})
    (w : WittVector p (PreTilt B p)) :
    quotientSpanFontaineThetaEquiv hη (Ideal.Quotient.mk (span {η}) w) =
      WittVector.fontaineTheta B p w := by
  rw [quotientSpanFontaineThetaEquiv_def, RingEquiv.trans_apply, quotEquivOfEq_mk,
    quotientKerFontaineThetaEquiv_mk]

theorem untilt_converse_of_ker_fontaineTheta_eq_span {η : WittVector p (PreTilt B p)}
    (hη : RingHom.ker (WittVector.fontaineTheta B p) = span {η}) :
    IsAdicComplete (span {η.coeff 0}) (PreTilt B p) ∧
      η.IsDistinguished ∧
      ∃ e : WittVector p (PreTilt B p) ⧸ span {η} ≃+* B,
        ∀ w, e (Ideal.Quotient.mk (span {η}) w) = WittVector.fontaineTheta B p w :=
  ⟨isAdicComplete_preTilt_of_ker_fontaineTheta_eq_span hη,
    isDistinguished_of_ker_fontaineTheta_eq_span hη,
    quotientSpanFontaineThetaEquiv hη, quotientSpanFontaineThetaEquiv_mk hη⟩

end Converse

end TauCeti.Perfectoid.IsIntegralPerfectoid
end

section
-- prelim
universe u
namespace DirectSummand
variable {p : ℕ} [hp : Fact p.Prime] {A : Type u} [CommRing A]

lemma PreTilt.coeff_frobeniusEquiv_symm [Fact ¬IsUnit (p : A)] (x : PreTilt A p) (n : ℕ) :
    PreTilt.coeff n ((frobeniusEquiv (PreTilt A p) p).symm x) = PreTilt.coeff (n + 1) x := by
  let sx : PreTilt A p := ⟨fun k ↦ PreTilt.coeff (k + 1) x, fun k ↦ PreTilt.coeff_pow_p x (k + 1)⟩
  have hsx : frobeniusEquiv (PreTilt A p) p sx = x := by
    apply PreTilt.ext
    intro k
    change PreTilt.coeff k (sx ^ p) = PreTilt.coeff k x
    rw [map_pow]
    exact PreTilt.coeff_pow_p x k
  have heq : (frobeniusEquiv (PreTilt A p) p).symm x = sx :=
    (frobeniusEquiv (PreTilt A p) p).injective (by rw [RingEquiv.apply_symm_apply, hsx])
  rw [heq]
  rfl

lemma PreTilt.coeff_zero_iterate_frobeniusEquiv_symm [Fact ¬IsUnit (p : A)] (x : PreTilt A p)
    (k : ℕ) :
    PreTilt.coeff 0 ((frobeniusEquiv (PreTilt A p) p).symm^[k] x) = PreTilt.coeff k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, PreTilt.coeff_frobeniusEquiv_symm]

end DirectSummand
end

section
-- regularity
open Ideal MvPolynomial
open scoped nonZeroDivisors

universe u

namespace DirectSummand

section AndreLemmaMain

variable {p : ℕ} [Fact p.Prime]

lemma isSMulRegular_coeff_zero_of_ker_fontaineTheta {A : Type u} [CommRing A]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]
    (hAp : IsSMulRegular A (p : A)) {ξ : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A p) = Ideal.span {ξ}) :
    IsSMulRegular (PreTilt A p) (ξ.coeff 0) := by
  let S₀ := PreTilt A p
  have hξ_dist : ξ.IsDistinguished :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hξ
  obtain ⟨u, hu⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ_dist
  have hθξ : WittVector.fontaineTheta A p ξ = 0 :=
    RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
  have hξ₀_untilt : (ξ.coeff 0).untilt =
      -(WittVector.fontaineTheta A p (u : WittVector p S₀)) * (p : A) := by
    have h1 := congrArg (WittVector.fontaineTheta A p) hu
    rw [hθξ, map_add, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at h1
    linear_combination -h1
  have huA : IsUnit (-(WittVector.fontaineTheta A p (u : WittVector p S₀))) :=
    (u.isUnit.map (WittVector.fontaineTheta A p)).neg
  intro x y hxy
  have h0 : ξ.coeff 0 * (x - y) = 0 := by
    rw [mul_sub, sub_eq_zero]
    simpa only [smul_eq_mul] using hxy
  suffices x - y = 0 from sub_eq_zero.mp this
  let s : S₀ := x - y
  have hiter : ∀ n : ℕ, ξ.coeff 0 * ((_root_.frobeniusEquiv S₀ p).symm^[n] s) = 0 := by
    intro n
    induction n with
    | zero => simpa only [Function.iterate_zero_apply] using h0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set t : S₀ :=
        (_root_.frobeniusEquiv S₀ p).symm ((_root_.frobeniusEquiv S₀ p).symm^[n] s)
      have htp : t ^ p = (_root_.frobeniusEquiv S₀ p).symm^[n] s :=
        frobeniusEquiv_symm_pow_p S₀ p _
      have hpow : (ξ.coeff 0 * t) ^ p = 0 := by
        rw [mul_pow, htp]
        have hpos : 1 ≤ p := (Fact.out : p.Prime).pos
        have hξp : ξ.coeff 0 ^ p = ξ.coeff 0 ^ (p - 1) * ξ.coeff 0 := by
          rw [← pow_succ, Nat.sub_add_cancel hpos]
        rw [hξp, mul_assoc, ih, mul_zero]
      exact injective_frobenius S₀ p (by rw [frobenius_def, frobenius_def, hpow,
        zero_pow (Fact.out : p.Prime).ne_zero])
  have huntilt_zero : (0 : S₀).untilt = 0 := by
    rw [← WittVector.fontaineTheta_teichmuller, WittVector.teichmuller_zero, map_zero]
  apply PreTilt.ext; intro n
  have huntilt0 : ((_root_.frobeniusEquiv S₀ p).symm^[n] s).untilt = 0 := by
    have hmul : (ξ.coeff 0).untilt * ((_root_.frobeniusEquiv S₀ p).symm^[n] s).untilt = 0 := by
      rw [← map_mul, hiter n, huntilt_zero]
    rw [hξ₀_untilt, mul_assoc] at hmul
    have hp0 : (p : A) * ((_root_.frobeniusEquiv S₀ p).symm^[n] s).untilt = 0 :=
      huA.mul_right_eq_zero.mp hmul
    exact hAp (by simpa only [smul_eq_mul, mul_zero] using hp0)
  have hcoeff : PreTilt.coeff n s = Ideal.Quotient.mk (Ideal.span {(p : A)})
      ((_root_.frobeniusEquiv S₀ p).symm^[n] s).untilt := by
    have h1 : PreTilt.coeff 0 ((_root_.frobeniusEquiv S₀ p).symm^[n] s) =
        Ideal.Quotient.mk (Ideal.span {(p : A)})
          ((_root_.frobeniusEquiv S₀ p).symm^[n] s).untilt :=
      (PreTilt.mk_untilt_eq_coeff_zero _).symm
    rw [← h1]
    exact (PreTilt.coeff_zero_iterate_frobeniusEquiv_symm s n).symm
  change PreTilt.coeff n s = PreTilt.coeff n 0
  rw [hcoeff, huntilt0, map_zero, map_zero]


end AndreLemmaMain
end DirectSummand
end

section
-- flatness
open Ideal MvPolynomial
open scoped TensorProduct

universe u

namespace DirectSummand
section LiftFaithfullyFlat

variable {p : ℕ} [Fact p.Prime]




end LiftFaithfullyFlat

end DirectSummand
end

section
-- untilting flat maps
open Ideal MvPolynomial
open scoped nonZeroDivisors

universe u

namespace DirectSummand

section AndreLemmaMain

variable {p : ℕ} [Fact p.Prime]
theorem exists_perfectoid_of_perfect_complete {A S : Type u} [CommRing A]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]
    (hAp : IsSMulRegular A (p : A)) {ξ : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A p) = Ideal.span {ξ})
    [CommRing S] [Nontrivial S] [CharP S p] [PerfectRing S p] [Algebra (PreTilt A p) S]
    (hS_reg : IsSMulRegular S (algebraMap (PreTilt A p) S (ξ.coeff 0)))
    (hS_comp : IsAdicComplete (Ideal.span {algebraMap (PreTilt A p) S (ξ.coeff 0)}) S)
    (hS_ff : Module.FaithfullyFlat (PreTilt A p ⧸ Ideal.span {ξ.coeff 0})
      (S ⧸ (Ideal.span {ξ.coeff 0}).map (algebraMap (PreTilt A p) S))) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Nontrivial A') (_ : Algebra A A')
      (_ : TauCeti.Perfectoid.IsIntegralPerfectoid p A') (_ : Fact ¬IsUnit (p : A'))
      (mkS : WittVector p S →+* A') (τ : S ≃+* PreTilt A' p),
      IsSMulRegular A' (p : A') ∧
      mkS (WittVector.map (algebraMap (PreTilt A p) S) ξ) = 0 ∧
      (∀ w : WittVector p (PreTilt A p),
        mkS (WittVector.map (algebraMap (PreTilt A p) S) w) =
          algebraMap A A' (WittVector.fontaineTheta A p w)) ∧
      (∀ s : S, (τ s).untilt = mkS (WittVector.teichmuller p s)) ∧
      (∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
        (A' ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A A'))) := by
  let S₀ := PreTilt A p
  let ξ₀ : S₀ := ξ.coeff 0
  let ι_S : S₀ →+* S := algebraMap S₀ S
  let tS : S := ι_S ξ₀
  obtain ⟨_, hξ_dist, eA, heA_mk⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span hξ
  let ξ' : WittVector p S := WittVector.map ι_S ξ
  have hξ'_coeff0 : ξ'.coeff 0 = tS := WittVector.map_coeff ι_S ξ 0
  have hξ'_dist : ξ'.IsDistinguished := by
    rw [WittVector.isDistinguished_iff, WittVector.map_coeff]
    exact (WittVector.isDistinguished_iff.mp hξ_dist).map ι_S
  have hξ'_rad : ξ'.coeff 0 ∈ (Ideal.span {tS}).radical := by
    rw [hξ'_coeff0]; exact Ideal.le_radical (Ideal.subset_span rfl)
  let A' := WittVector p S ⧸ Ideal.span {ξ'}
  have hA'_perf : TauCeti.Perfectoid.IsIntegralPerfectoid p A' :=
    hξ'_dist.isIntegralPerfectoid_quotient hξ'_rad
  have hA'_notUnit : Fact ¬IsUnit (p : A') :=
    hξ'_dist.fact_not_isUnit_natCast_quotient hξ'_rad
  have hA'_nt : Nontrivial A' := by
    have : Nontrivial (ModP A' p) := inferInstance
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (ModP A' p)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨⟨a, b, fun hab ↦ hxy (by rw [hab])⟩⟩
  have hA'_reg : IsSMulRegular A' (p : A') := by
    have hteich_nzd :
        Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.teichmuller p tS) ∈ A'⁰ :=
      hξ'_dist.mk_teichmuller_mem_nonZeroDivisors hξ'_rad
        (nonZeroDivisorsLeft_eq_nonZeroDivisors (M₀ := S) ▸
          hS_reg.isLeftRegular.mem_nonZeroDivisorsLeft)
    obtain ⟨u', hu'⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ'_dist
    have hrel : Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.teichmuller p tS) =
        -(Ideal.Quotient.mk (Ideal.span {ξ'}) (u' : WittVector p S)) * (p : A') := by
      have h0 : Ideal.Quotient.mk (Ideal.span {ξ'})
          (WittVector.teichmuller p tS + (p : WittVector p S) * (u' : WittVector p S)) = 0 := by
        rw [← hξ'_coeff0, ← hu']
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [map_add, map_mul, map_natCast, add_eq_zero_iff_eq_neg] at h0
      rw [h0, neg_mul, mul_comm]
    intro x y hxy
    have hp0 : (p : A') * (x - y) = 0 := by
      rw [mul_sub, sub_eq_zero]
      simpa only [smul_eq_mul] using hxy
    suffices x - y = 0 from sub_eq_zero.mp this
    refine mem_nonZeroDivisors_iff_left.mp hteich_nzd (x - y) ?_
    rw [hrel, mul_assoc, hp0, mul_zero]
  let mapAA' : A →+* A' :=
    (Ideal.Quotient.lift (Ideal.span {ξ})
      ((Ideal.Quotient.mk (Ideal.span {ξ'})).comp (WittVector.map ι_S))
      fun w hw ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hw
        rw [RingHom.comp_apply, map_mul, map_mul]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl :
          ξ' ∈ Ideal.span {ξ'})).symm ▸ by rw [zero_mul]).comp eA.symm.toRingHom
  let _ : Algebra A A' := mapAA'.toAlgebra
  have hmapAA'_theta (w : WittVector p S₀) :
      algebraMap A A' (WittVector.fontaineTheta A p w) =
        Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.map ι_S w) := by
    change mapAA' (WittVector.fontaineTheta A p w) = _
    rw [← heA_mk w]
    simp only [mapAA', RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.symm_apply_apply]
    rfl
  have hff1 : Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A)})
      (A' ⧸ (Ideal.span {(p : A)}).map (algebraMap A A')) := by
    have hmap_p : (Ideal.span {(p : A)}).map (algebraMap A A') = Ideal.span {(p : A')} := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    have hmap_ξ₀ : Ideal.span {ξ'.coeff 0} = (Ideal.span {ξ₀}).map ι_S := by
      rw [Ideal.map_span, Set.image_singleton, hξ'_coeff0]
    let eModA : (A ⧸ Ideal.span {(p : A)}) ≃+* (S₀ ⧸ Ideal.span {ξ₀}) :=
      (Ideal.quotientEquiv _ _ eA.symm (by
        rw [Ideal.map_span, Set.image_singleton, map_natCast])).trans hξ_dist.modPQuotientEquiv
    let eModA' : (A' ⧸ (Ideal.span {(p : A)}).map (algebraMap A A')) ≃+*
        (S ⧸ (Ideal.span {ξ₀}).map ι_S) :=
      (Ideal.quotEquivOfEq hmap_p).trans
        (hξ'_dist.modPQuotientEquiv.trans (Ideal.quotEquivOfEq hmap_ξ₀))
    refine faithfullyFlat_of_ringEquiv eModA.symm eModA'.symm (fun r₀ ↦ ?_) hS_ff
    apply eModA'.injective
    rw [eModA'.apply_symm_apply]
    obtain ⟨r, rfl⟩ := eModA.surjective r₀
    rw [eModA.symm_apply_apply]
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨w, rfl⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
      (p := p) (A := A) a
    have hL : eModA' (algebraMap (A ⧸ Ideal.span {(p : A)}) _
        (Ideal.Quotient.mk (Ideal.span {(p : A)}) (WittVector.fontaineTheta A p w))) =
        Ideal.Quotient.mk ((Ideal.span {ξ₀}).map ι_S) (ι_S (w.coeff 0)) := by
      have h1 : algebraMap (A ⧸ Ideal.span {(p : A)})
          (A' ⧸ (Ideal.span {(p : A)}).map (algebraMap A A'))
          (Ideal.Quotient.mk (Ideal.span {(p : A)}) (WittVector.fontaineTheta A p w)) =
          Ideal.Quotient.mk _ (Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.map ι_S w)) := by
        rw [← hmapAA'_theta w]; rfl
      rw [h1]
      change Ideal.quotEquivOfEq hmap_ξ₀ (hξ'_dist.modPQuotientEquiv
        (Ideal.Quotient.mk (Ideal.span {(p : A')})
          (Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.map ι_S w)))) = _
      rw [hξ'_dist.modPQuotientEquiv_mk_mk]
      change Ideal.Quotient.mk ((Ideal.span {ξ₀}).map ι_S) ((WittVector.map ι_S w).coeff 0) = _
      rw [WittVector.map_coeff]
    have hR : eModA (Ideal.Quotient.mk (Ideal.span {(p : A)}) (WittVector.fontaineTheta A p w)) =
        Ideal.Quotient.mk (Ideal.span {ξ₀}) (w.coeff 0) := by
      have heA_symm : eA.symm (WittVector.fontaineTheta A p w) =
          Ideal.Quotient.mk (Ideal.span {ξ}) w := by
        rw [← heA_mk w, RingEquiv.symm_apply_apply]
      change hξ_dist.modPQuotientEquiv
        (Ideal.Quotient.mk (Ideal.span {(p : WittVector p S₀ ⧸ Ideal.span {ξ})})
          (eA.symm (WittVector.fontaineTheta A p w))) = _
      rw [heA_symm, hξ_dist.modPQuotientEquiv_mk_mk]
    rw [hL, hR]
    rfl
  have hff_all : ∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
      (A' ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A A')) :=
    faithfullyFlat_mod_pow_of_faithfullyFlat_mod_one hAp
      (by simpa only [map_natCast] using hA'_reg) hff1
  let τ : S ≃+* PreTilt A' p := hξ'_dist.preTiltQuotientEquiv hξ'_rad
  exact ⟨A', inferInstance, hA'_nt, inferInstance, hA'_perf, hA'_notUnit,
    Ideal.Quotient.mk (Ideal.span {ξ'}), τ, hA'_reg,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
    fun w ↦ (hmapAA'_theta w).symm,
    fun s ↦ hξ'_dist.untilt_preTiltQuotientEquiv hξ'_rad s,
    hff_all⟩

end AndreLemmaMain
end DirectSummand
end

namespace DirectSummand
set_option maxHeartbeats 1200000 in
theorem untiltFlat : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [Nontrivial A] [Fact ¬ IsUnit (p : A)]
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
      (B ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A B)) := by
  intro p _ A _ _ _ _ hAp hp S₀ h
  have : TauCeti.Perfectoid.IsIntegralPerfectoid p A :=
    ⟨hp.1,hp.2.1,fun _ _ ↦ hp.2.2⟩
  obtain ⟨ξ, hξ⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta
    (p := p) (A := A)
  obtain ⟨_, hξ_dist, eA, _⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span hξ
  have hξ₀_reg : IsSMulRegular S₀ (ξ.coeff 0) :=
    isSMulRegular_coeff_zero_of_ker_fontaineTheta hAp hξ
  let ξ₀ : S₀ := ξ.coeff 0
  let R₀ := S₀ ⧸ Ideal.span {ξ₀}
  have hR₀_nt : Nontrivial R₀ := by
    have : Nontrivial (ModP A p) := inferInstance
    let eMod : ModP (WittVector p S₀ ⧸ Ideal.span {ξ}) p ≃+* R₀ :=
      hξ_dist.modPQuotientEquiv
    let hModA : ModP (WittVector p S₀ ⧸ Ideal.span {ξ}) p ≃+* ModP A p :=
      Ideal.quotientEquiv _ _ eA (by rw [Ideal.map_span, Set.image_singleton, map_natCast])
    exact (hModA.symm.trans eMod).symm.toEquiv.nontrivial

  refine ⟨ξ,hξ_dist,hξ₀_reg,hR₀_nt,
    TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta,?_⟩
  intro S _ _ _ _ _ ι hreg hcomp hff
  obtain ⟨B,_,_,_,hB,_,mk,τ,hr,h0,hh,he,hf⟩ :=
    exists_perfectoid_of_perfect_complete hAp hξ hreg hcomp hff
  exact ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,mk,τ,hr,
    ⟨hB.exists_adic_element,hB.frobenius_surjective,hB.theta_kernel_principal Fact.out inferInstance⟩,
    h0,hh,he,hf⟩
end DirectSummand

private theorem monomialPerfectoid_H3 : MonomialPerfectoid.H3 := DirectSummand.untiltFlat

theorem OMA.solution : OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4_H3_R1_H2_R1.H2 :=
  MonomialPerfectoid.main monomialPerfectoid_H1 monomialPerfectoid_H2 monomialPerfectoid_H3
