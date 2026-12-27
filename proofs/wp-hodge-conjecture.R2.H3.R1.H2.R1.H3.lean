import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R1
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

-- Step wp-hodge-conjecture.R2.H3.R1.H2.R1.H3: hypothesis H3 of reduction wp-hodge-conjecture.R2.H3.R1.H2.R1
-- Credit: @ebastos

noncomputable section

namespace OMA.HodgeH3Aux

open OMA.S_wp_hodge_conjecture MvPolynomial Finset Set

private lemma eval_smul_of_isHomogeneous {σ : Type*} [Fintype σ] {f : MvPolynomial σ ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) (c : ℂ) (z : σ → ℂ) :
    MvPolynomial.eval (c • z) f = c ^ d * MvPolynomial.eval z f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : ∑ i : σ, m i = d := by
    have h1 := hf (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
  have hprod : (∏ i : σ, (c • z) i ^ m i) = c ^ d * ∏ i : σ, z i ^ m i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

private lemma norm_sum_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  intro hsum
  have hre : (∑ j : Fin (n + 1), z j * star (z j)).re = 0 := by rw [hsum]; simp
  rw [show (∑ j : Fin (n + 1), z j * star (z j)).re =
      ∑ j : Fin (n + 1), (z j * star (z j)).re from
      map_sum Complex.reAddGroupHom _ _] at hre
  have hnn : ∀ j : Fin (n + 1), 0 ≤ (z j * star (z j)).re := by
    intro j
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add]
    nlinarith
  have hpos : 0 < (z i₀ * star (z i₀)).re := by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add]
    by_contra hle
    push Not at hle
    have hre0 : (z i₀).re = 0 := by nlinarith
    have him0 : (z i₀).im = 0 := by nlinarith
    exact hi₀ (Complex.ext hre0 him0)
  have hgt : 0 < ∑ j : Fin (n + 1), (z j * star (z j)).re :=
    Finset.sum_pos' (fun j _ => hnn j) ⟨i₀, Finset.mem_univ i₀, hpos⟩
  linarith

private lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (heq : projPt z = projPt w) : ∃ c : ℂ, c ≠ 0 ∧ w = c • z := by
  have hNz : (∑ j, z j * star (z j)) ≠ 0 := norm_sum_ne_zero hz
  have hNw : (∑ j, w j * star (w j)) ≠ 0 := norm_sum_ne_zero hw
  obtain ⟨i₀, hi₀⟩ : ∃ i, z i ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  have hdiag := congrFun heq (i₀, i₀)
  simp only [projPt] at hdiag
  have hw0 : w i₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_div] at hdiag
    have hnum : z i₀ * star (z i₀) ≠ 0 := mul_ne_zero hi₀ (star_ne_zero.mpr hi₀)
    exact div_ne_zero hnum hNz hdiag
  have hsw0 : star (w i₀) ≠ 0 := star_ne_zero.mpr hw0
  have hsz0 : star (z i₀) ≠ 0 := star_ne_zero.mpr hi₀
  refine ⟨star (z i₀) * (∑ j, w j * star (w j)) / (star (w i₀) * (∑ j, z j * star (z j))),
    div_ne_zero (mul_ne_zero hsz0 hNw) (mul_ne_zero hsw0 hNz), ?_⟩
  funext i
  have hij := congrFun heq (i, i₀)
  simp only [projPt] at hij
  simp only [Pi.smul_apply, smul_eq_mul]
  have h1 : z i * star (z i₀) * (∑ j, w j * star (w j)) =
      w i * star (w i₀) * (∑ j, z j * star (z j)) :=
    (div_eq_div_iff hNz hNw).mp hij
  field_simp [hsw0, hNz]
  linear_combination -h1

private lemma projAlg_inter_zeroLocus {n k : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X)
    (p : (Fin (k + 2) ↪ Fin (n + 1)) → MvPolynomial (Fin (k + 2)) ℂ)
    (hp : ∀ e, p e ≠ 0 ∧ ∃ d, (p e).IsHomogeneous d) :
    ProjAlg n (X ∩ projPt '' {z : Fin (n + 1) → ℂ |
      z ≠ 0 ∧ ∀ e : Fin (k + 2) ↪ Fin (n + 1), MvPolynomial.eval (z ∘ e) (p e) = 0}) := by
  obtain ⟨E, hEhom, hXeq⟩ := hX
  refine ⟨E ∪ Set.range (fun e : Fin (k + 2) ↪ Fin (n + 1) => MvPolynomial.rename e (p e)),
    ?_, ?_⟩
  · intro f hf
    rcases hf with hfE | ⟨e, rfl⟩
    · exact hEhom f hfE
    · obtain ⟨d, hd⟩ := (hp e).2
      exact ⟨d, (MvPolynomial.IsHomogeneous.rename_isHomogeneous_iff e.injective).mpr hd⟩
  · intro x
    constructor
    · rintro ⟨hxX, w, ⟨hw0, hwe⟩, rfl⟩
      obtain ⟨z, hz0, hzw, hzE⟩ := (hXeq _).mp hxX
      obtain ⟨c, hc0, rfl⟩ := projPt_eq_iff hz0 hw0 hzw
      refine ⟨c • z, hw0, rfl, ?_⟩
      intro f hf
      rcases hf with hfE | ⟨e, rfl⟩
      · obtain ⟨d, hd⟩ := hEhom f hfE
        rw [eval_smul_of_isHomogeneous hd, hzE f hfE, mul_zero]
      · rw [MvPolynomial.eval_rename]
        exact hwe e
    · rintro ⟨z, hz0, rfl, hz⟩
      refine ⟨(hXeq _).mpr ⟨z, hz0, rfl, fun f hf => hz f (Or.inl hf)⟩,
        z, ⟨hz0, fun e => ?_⟩, rfl⟩
      have := hz (MvPolynomial.rename e (p e)) (Or.inr ⟨e, rfl⟩)
      rwa [MvPolynomial.eval_rename] at this

private def IsHomogIdeal {n : ℕ} (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) : Prop :=
  ∀ f ∈ J, ∀ m : ℕ, MvPolynomial.homogeneousComponent m f ∈ J

private lemma homogeneousComponent_mul_eq {n : ℕ} (m : ℕ) (f g : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial.homogeneousComponent m (f * g) =
      ∑ i ∈ Finset.range (f.totalDegree + 1),
        ∑ j ∈ Finset.range (g.totalDegree + 1),
          if i + j = m then
            MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g
          else 0 := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f,
    ← MvPolynomial.sum_homogeneousComponent g]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hhom : (MvPolynomial.homogeneousComponent i f *
      MvPolynomial.homogeneousComponent j g).IsHomogeneous (i + j) :=
    (MvPolynomial.homogeneousComponent_isHomogeneous i f).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous j g)
  rw [MvPolynomial.homogeneousComponent_of_mem hhom]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · rfl

private lemma isHomogIdeal_span {n : ℕ} (S : Set (MvPolynomial (Fin (n + 1)) ℂ))
    (hS : ∀ g ∈ S, ∃ d, g.IsHomogeneous d) :
    IsHomogIdeal (Ideal.span S) := by
  let H : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
    { carrier := {f | f ∈ Ideal.span S ∧ ∀ m, MvPolynomial.homogeneousComponent m f ∈ Ideal.span S}
      zero_mem' := ⟨Ideal.zero_mem _, fun m => by simp⟩
      add_mem' := fun {a b} ha hb => ⟨Ideal.add_mem _ ha.1 hb.1, fun m => by
        rw [map_add]; exact Ideal.add_mem _ (ha.2 m) (hb.2 m)⟩
      smul_mem' := fun r {f} hf => ⟨Ideal.mul_mem_left _ r hf.1, fun m => by
        rw [smul_eq_mul, homogeneousComponent_mul_eq]
        apply Ideal.sum_mem
        intro i _
        apply Ideal.sum_mem
        intro j _
        split_ifs
        · exact Ideal.mul_mem_left _ _ (hf.2 j)
        · exact Ideal.zero_mem _⟩ }
  have hle : Ideal.span S ≤ H := by
    rw [Ideal.span_le]
    intro g hg
    refine ⟨Ideal.subset_span hg, fun m => ?_⟩
    obtain ⟨d, hd⟩ := hS g hg
    rw [MvPolynomial.homogeneousComponent_of_mem hd]
    split_ifs
    · exact Ideal.subset_span hg
    · exact Ideal.zero_mem _
  intro f hf m
  exact (hle hf).2 m

private lemma isHomogIdeal_sup {n : ℕ} {J K : Ideal (MvPolynomial (Fin (n + 1)) ℂ)}
    (hJ : IsHomogIdeal J) (hK : IsHomogIdeal K) : IsHomogIdeal (J ⊔ K) := by
  intro f hf m
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (hJ a ha m)) (Ideal.mem_sup_right (hK b hb m))

private lemma minimalPrime_isHomog {n : ℕ} {J P : Ideal (MvPolynomial (Fin (n + 1)) ℂ)}
    (hJ : IsHomogIdeal J) (hP : P ∈ J.minimalPrimes) : IsHomogIdeal P := by
  classical
  have hPprime : P.IsPrime := hP.1.1
  have hJP : J ≤ P := hP.1.2
  let Pstar : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
    { carrier := {f | ∀ m, MvPolynomial.homogeneousComponent m f ∈ P}
      zero_mem' := fun m => by simp
      add_mem' := fun {a b} ha hb m => by rw [map_add]; exact P.add_mem (ha m) (hb m)
      smul_mem' := fun r {f} hf m => by
        rw [smul_eq_mul, homogeneousComponent_mul_eq]
        apply P.sum_mem
        intro i _
        apply P.sum_mem
        intro j _
        split_ifs
        · exact P.mul_mem_left _ (hf j)
        · exact P.zero_mem }
  have hJPstar : J ≤ Pstar := fun f hf m => hJP (hJ f hf m)
  have hPstarP : Pstar ≤ P := fun f hf => by
    rw [← MvPolynomial.sum_homogeneousComponent f]
    exact P.sum_mem (fun m _ => hf m)
  have hPstar_prime : Pstar.IsPrime := by
    refine ⟨fun htop => hPprime.ne_top (eq_top_iff.mpr (htop ▸ hPstarP)), ?_⟩
    intro f g hfg
    by_contra hnot
    push Not at hnot
    obtain ⟨hfnot, hgnot⟩ := hnot
    have hfex : ∃ m ∈ Finset.range (f.totalDegree + 1),
        MvPolynomial.homogeneousComponent m f ∉ P := by
      have : ∃ m, MvPolynomial.homogeneousComponent m f ∉ P := by
        by_contra h; push Not at h; exact hfnot h
      obtain ⟨m, hm⟩ := this
      refine ⟨m, Finset.mem_range.mpr ?_, hm⟩
      by_contra hge
      have hgt : f.totalDegree < m := by omega
      rw [MvPolynomial.homogeneousComponent_eq_zero m f hgt] at hm
      exact hm P.zero_mem
    have hgex : ∃ m ∈ Finset.range (g.totalDegree + 1),
        MvPolynomial.homogeneousComponent m g ∉ P := by
      have : ∃ m, MvPolynomial.homogeneousComponent m g ∉ P := by
        by_contra h; push Not at h; exact hgnot h
      obtain ⟨m, hm⟩ := this
      refine ⟨m, Finset.mem_range.mpr ?_, hm⟩
      by_contra hge
      have hgt : g.totalDegree < m := by omega
      rw [MvPolynomial.homogeneousComponent_eq_zero m g hgt] at hm
      exact hm P.zero_mem
    let Sf := (Finset.range (f.totalDegree + 1)).filter
      (fun m => MvPolynomial.homogeneousComponent m f ∉ P)
    let Sg := (Finset.range (g.totalDegree + 1)).filter
      (fun m => MvPolynomial.homogeneousComponent m g ∉ P)
    have hSfne : Sf.Nonempty := by
      obtain ⟨m, hm1, hm2⟩ := hfex
      exact ⟨m, Finset.mem_filter.mpr ⟨hm1, hm2⟩⟩
    have hSgne : Sg.Nonempty := by
      obtain ⟨m, hm1, hm2⟩ := hgex
      exact ⟨m, Finset.mem_filter.mpr ⟨hm1, hm2⟩⟩
    let a := Sf.max' hSfne
    let b := Sg.max' hSgne
    have ha_mem := Finset.mem_filter.mp (Finset.max'_mem Sf hSfne)
    have hb_mem := Finset.mem_filter.mp (Finset.max'_mem Sg hSgne)
    have ha_gt : ∀ i ∈ Finset.range (f.totalDegree + 1), a < i →
        MvPolynomial.homogeneousComponent i f ∈ P := by
      intro i hi hlt
      by_contra hni
      have hle := Finset.le_max' Sf i (Finset.mem_filter.mpr ⟨hi, hni⟩)
      omega
    have hb_gt : ∀ j ∈ Finset.range (g.totalDegree + 1), b < j →
        MvPolynomial.homogeneousComponent j g ∈ P := by
      intro j hj hlt
      by_contra hnj
      have hle := Finset.le_max' Sg j (Finset.mem_filter.mpr ⟨hj, hnj⟩)
      omega
    have hcomp : MvPolynomial.homogeneousComponent (a + b) (f * g) ∈ P := hfg (a + b)
    rw [homogeneousComponent_mul_eq] at hcomp
    have hdiff : (∑ i ∈ Finset.range (f.totalDegree + 1),
        ∑ j ∈ Finset.range (g.totalDegree + 1),
          if i + j = a + b then
            MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g
          else 0) -
        MvPolynomial.homogeneousComponent a f * MvPolynomial.homogeneousComponent b g ∈ P := by
      rw [← Finset.add_sum_erase _ _ ha_mem.1]
      rw [← Finset.add_sum_erase _ _ hb_mem.1]
      rw [if_pos rfl]
      have hsub : (MvPolynomial.homogeneousComponent a f * MvPolynomial.homogeneousComponent b g +
          ∑ j ∈ (Finset.range (g.totalDegree + 1)).erase b,
            if a + j = a + b then
              MvPolynomial.homogeneousComponent a f * MvPolynomial.homogeneousComponent j g
            else 0) +
          (∑ i ∈ (Finset.range (f.totalDegree + 1)).erase a,
            ∑ j ∈ Finset.range (g.totalDegree + 1),
              if i + j = a + b then
                MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g
              else 0) -
          MvPolynomial.homogeneousComponent a f * MvPolynomial.homogeneousComponent b g =
          (∑ j ∈ (Finset.range (g.totalDegree + 1)).erase b,
            if a + j = a + b then
              MvPolynomial.homogeneousComponent a f * MvPolynomial.homogeneousComponent j g
            else 0) +
          (∑ i ∈ (Finset.range (f.totalDegree + 1)).erase a,
            ∑ j ∈ Finset.range (g.totalDegree + 1),
              if i + j = a + b then
                MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent j g
              else 0) := by ring
      rw [hsub]
      apply P.add_mem
      · apply P.sum_mem
        intro j hj
        have hne : j ≠ b := (Finset.mem_erase.mp hj).1
        split_ifs with h
        · omega
        · exact P.zero_mem
      · apply P.sum_mem
        intro i hi
        have hne : i ≠ a := (Finset.mem_erase.mp hi).1
        have hi_mem := (Finset.mem_erase.mp hi).2
        apply P.sum_mem
        intro j hj
        split_ifs with h
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact P.mul_mem_left _ (hb_gt j hj (by omega))
          · exact P.mul_mem_right _ (ha_gt i hi_mem hgt)
        · exact P.zero_mem
    have hprod_mem : MvPolynomial.homogeneousComponent a f *
        MvPolynomial.homogeneousComponent b g ∈ P := by
      have := P.sub_mem hcomp hdiff
      simpa using this
    rcases hPprime.mem_or_mem hprod_mem with h1 | h2
    · exact ha_mem.2 h1
    · exact hb_mem.2 h2
  have hle : P ≤ Pstar := hP.2 ⟨hPstar_prime, hJPstar⟩ hPstarP
  exact fun f hf m => hle hf m

private lemma X_mem_of_trdeg_zero {n : ℕ} {P : Ideal (MvPolynomial (Fin (n + 1)) ℂ)}
    [hPprime : P.IsPrime] (hPhom : IsHomogIdeal P)
    (htr : Algebra.trdeg ℂ (MvPolynomial (Fin (n + 1)) ℂ ⧸ P) = 0) :
    ∀ i : Fin (n + 1), MvPolynomial.X i ∈ P := by
  have : IsDomain (MvPolynomial (Fin (n + 1)) ℂ ⧸ P) := Ideal.Quotient.isDomain P
  have halg : Algebra.IsAlgebraic ℂ (MvPolynomial (Fin (n + 1)) ℂ ⧸ P) :=
    trdeg_eq_zero_iff.mp htr
  intro i
  obtain ⟨q, hq0, hqeval⟩ := halg.isAlgebraic (Ideal.Quotient.mk P (MvPolynomial.X i))
  have hmem : Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) q ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mkₐ ℂ P (Polynomial.aeval (MvPolynomial.X i) q) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact hqeval
  have hex : ∃ m : ℕ, q.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hq0 (Polynomial.ext fun m => by simp [h m])
  obtain ⟨m, hm⟩ := hex
  have hcomp : MvPolynomial.homogeneousComponent m
      (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) q) =
      MvPolynomial.C (q.coeff m) * (MvPolynomial.X i) ^ m := by
    rw [Polynomial.aeval_eq_sum_range, map_sum]
    have hterm (r : ℕ) : MvPolynomial.homogeneousComponent m
        (q.coeff r • (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) ^ r) =
        if m = r then MvPolynomial.C (q.coeff r) * (MvPolynomial.X i) ^ r else 0 := by
      rw [MvPolynomial.smul_eq_C_mul]
      have hh : (MvPolynomial.C (q.coeff r) *
          (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) ^ r).IsHomogeneous r := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin (n + 1)) (q.coeff r)).mul
          ((MvPolynomial.isHomogeneous_X ℂ i).pow r)
      exact MvPolynomial.homogeneousComponent_of_mem hh
    simp_rw [hterm]
    by_cases hmlt : m < q.natDegree + 1
    · rw [Finset.sum_ite_eq (Finset.range (q.natDegree + 1)) m]
      simp [Finset.mem_range.mpr hmlt]
    · have hgt : q.natDegree < m := by omega
      exfalso
      exact hm (Polynomial.coeff_eq_zero_of_natDegree_lt hgt)
  have hcmem : MvPolynomial.C (q.coeff m) * (MvPolynomial.X i) ^ m ∈ P := by
    rw [← hcomp]
    exact hPhom _ hmem m
  have hpow : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) ^ m ∈ P := by
    have h1 := P.mul_mem_left (MvPolynomial.C (q.coeff m)⁻¹) hcmem
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hm, map_one, one_mul] at h1
    exact h1
  by_cases hm0 : m = 0
  · subst hm0
    simp only [pow_zero] at hpow
    exact (hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P hpow isUnit_one)).elim
  · exact hPprime.mem_of_pow_mem m hpow

private lemma trdeg_quotient_lt {n : ℕ} {P Q : Ideal (MvPolynomial (Fin (n + 1)) ℂ)}
    [hPp : P.IsPrime] [hQp : Q.IsPrime] (hPQ : P < Q)
    (hfin : Algebra.trdeg ℂ (MvPolynomial (Fin (n + 1)) ℂ ⧸ P) < Cardinal.aleph0) :
    Algebra.trdeg ℂ (MvPolynomial (Fin (n + 1)) ℂ ⧸ Q) <
      Algebra.trdeg ℂ (MvPolynomial (Fin (n + 1)) ℂ ⧸ P) := by
  let R := MvPolynomial (Fin (n + 1)) ℂ
  have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  have : IsDomain (R ⧸ Q) := Ideal.Quotient.isDomain Q
  have : FaithfulSMul ℂ (R ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective ℂ (R ⧸ P)).mpr (algebraMap ℂ (R ⧸ P)).injective
  have : FaithfulSMul ℂ (R ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective ℂ (R ⧸ Q)).mpr (algebraMap ℂ (R ⧸ Q)).injective
  by_contra hnot
  push Not at hnot
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℂ (R ⧸ Q)
  let π : R ⧸ P →ₐ[ℂ] R ⧸ Q := Ideal.Quotient.factorₐ ℂ hPQ.le
  have hπ_surj : Function.Surjective π := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk P r, rfl⟩
  choose z hz using fun i : s => hπ_surj i.1
  have hπ_comp : π.comp (MvPolynomial.aeval z) = MvPolynomial.aeval (fun i : s => (i : R ⧸ Q)) := by
    ext i
    simp [hz]
  have hz_indep : AlgebraicIndependent ℂ z := by
    rw [algebraicIndependent_iff]
    intro f hf
    have h0 : MvPolynomial.aeval (fun i : s => (i : R ⧸ Q)) f = 0 := by
      rw [← hπ_comp, AlgHom.comp_apply, hf, map_zero]
    exact (algebraicIndependent_iff.mp hs.1) f h0
  have hle : Algebra.trdeg ℂ (R ⧸ P) ≤ Cardinal.mk s := by
    rw [hs.cardinalMk_eq_trdeg]
    exact hnot
  have hz_basis : IsTranscendenceBasis ℂ z :=
    hz_indep.isTranscendenceBasis_of_trdeg_le hfin hle
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range z)) (R ⧸ P) :=
    hz_basis.isAlgebraic
  obtain ⟨f, hfQ, hfP⟩ : ∃ f ∈ Q, f ∉ P := SetLike.exists_of_lt hPQ
  let a : R ⧸ P := Ideal.Quotient.mk P f
  have ha0 : a ≠ 0 := by
    intro h
    exact hfP (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hπa : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hfQ
  obtain ⟨q, hq0, hqeval⟩ := halg.isAlgebraic a
  have htr_ex : ∃ (r : Polynomial (Algebra.adjoin ℂ (Set.range z))),
      r.coeff 0 ≠ 0 ∧ Polynomial.aeval a r = 0 := by
    induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
    | h d ih =>
      by_cases hc0 : q.coeff 0 = 0
      · have hdiv : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr hc0
        obtain ⟨r, hr⟩ := hdiv
        have hr0 : r ≠ 0 := by
          intro h; rw [h, mul_zero] at hr; exact hq0 hr
        have hdeg : r.natDegree < d := by
          rw [← hn, hr, Polynomial.natDegree_X_mul hr0]
          omega
        have hreval : Polynomial.aeval a r = 0 := by
          rw [hr, map_mul, Polynomial.aeval_X] at hqeval
          exact (mul_eq_zero.mp hqeval).resolve_left ha0
        exact ih r.natDegree hdeg r hr0 hreval rfl
      · exact ⟨q, hc0, hqeval⟩
  obtain ⟨r, hr0, hreval⟩ := htr_ex
  have hπr0 : π (r.coeff 0 : R ⧸ P) = 0 := by
    have h0 := congrArg π hreval
    rw [map_zero, Polynomial.aeval_eq_sum_range, map_sum] at h0
    have hsum : (∑ i ∈ Finset.range (r.natDegree + 1),
        π ((r.coeff i : R ⧸ P) * a ^ i)) = π (r.coeff 0 : R ⧸ P) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0
        rw [map_mul, map_pow, hπa, zero_pow hi0, mul_zero]
      · intro h0mem
        exact (h0mem (Finset.mem_range.mpr (Nat.succ_pos _))).elim
    rw [← hsum]
    simpa [Algebra.smul_def] using h0
  have hπ_inj : ∀ u : Algebra.adjoin ℂ (Set.range z), π (u : R ⧸ P) = 0 → u = 0 := by
    intro u hu
    have hsurj : u.1 ∈ Set.range (MvPolynomial.aeval z : MvPolynomial s ℂ →ₐ[ℂ] R ⧸ P) := by
      rw [← AlgHom.coe_range, MvPolynomial.aeval_range]
      exact u.2
    obtain ⟨g, hg⟩ := hsurj
    have hg0 : MvPolynomial.aeval (fun i : s => (i : R ⧸ Q)) g = 0 := by
      rw [← hπ_comp, AlgHom.comp_apply, hg, hu]
    have hgeq : g = 0 := (algebraicIndependent_iff.mp hs.1) g hg0
    apply Subtype.ext
    rw [← hg, hgeq, map_zero]
    rfl
  exact hr0 (hπ_inj (r.coeff 0) hπr0)

private lemma trdeg_le_of_proj_eqs {n k : ℕ}
    (p : (Fin (k + 2) ↪ Fin (n + 1)) → MvPolynomial (Fin (k + 2)) ℂ)
    (hp : ∀ e, p e ≠ 0)
    {P : Ideal (MvPolynomial (Fin (n + 1)) ℂ)} [hPp : P.IsPrime]
    (hI : ∀ e : Fin (k + 2) ↪ Fin (n + 1), MvPolynomial.rename e (p e) ∈ P) :
    Algebra.trdeg ℂ (MvPolynomial (Fin (n + 1)) ℂ ⧸ P) ≤ ((k + 1 : ℕ) : Cardinal) := by
  let R := MvPolynomial (Fin (n + 1)) ℂ
  have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  have : FaithfulSMul ℂ (R ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective ℂ (R ⧸ P)).mpr (algebraMap ℂ (R ⧸ P)).injective
  let x : Fin (n + 1) → (R ⧸ P) := fun i => Ideal.Quotient.mk P (MvPolynomial.X i)
  have hadj : Algebra.adjoin ℂ (Set.range x) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hmem : f ∈ Algebra.adjoin ℂ (Set.range (MvPolynomial.X : Fin (n + 1) → R)) := by
      rw [MvPolynomial.adjoin_range_X]; trivial
    have hmap : Ideal.Quotient.mkₐ ℂ P f ∈
        (Algebra.adjoin ℂ (Set.range (MvPolynomial.X : Fin (n + 1) → R))).map
          (Ideal.Quotient.mkₐ ℂ P) := Subalgebra.mem_map.mpr ⟨f, hmem, rfl⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp] at hmap
    exact hmap
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) (R ⧸ P) := by
    constructor
    intro a
    have ha : a ∈ Algebra.adjoin ℂ (Set.range x) := by rw [hadj]; trivial
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin ℂ (Set.range x))
  obtain ⟨t, ht_sub, ht_basis⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range x)
  rw [← ht_basis.cardinalMk_eq_trdeg]
  have ht_fin : t.Finite := (Set.finite_range x).subset ht_sub
  let : Fintype t := ht_fin.fintype
  rw [Cardinal.mk_fintype]
  exact_mod_cast (by
    by_contra hgt
    push Not at hgt
    have hge : k + 2 ≤ Fintype.card t := by omega
    have heq : Fintype.card (Fin (k + 2)) ≤ Fintype.card t := by simpa using hge
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le heq
    choose e he using fun j : Fin (k + 2) => ht_sub (g j).2
    have he_inj : Function.Injective e := by
      intro j₁ j₂ h
      have h1 : (g j₁ : R ⧸ P) = (g j₂ : R ⧸ P) := by rw [← he j₁, ← he j₂, h]
      exact g.injective (Subtype.ext h1)
    let emb : Fin (k + 2) ↪ Fin (n + 1) := ⟨e, he_inj⟩
    have hind : AlgebraicIndependent ℂ (x ∘ emb) := by
      have hcomp : x ∘ emb = (fun y : t => (y : R ⧸ P)) ∘ g := by
        funext j; exact he j
      rw [hcomp]
      exact ht_basis.1.comp g g.injective
    have heval0 : MvPolynomial.aeval (x ∘ emb) (p emb) = 0 := by
      have hcomp : (Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.rename emb) =
          MvPolynomial.aeval (x ∘ emb) := by
        ext j
        simp [x]
      rw [← hcomp, AlgHom.comp_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI emb)
    exact hp emb ((algebraicIndependent_iff.mp hind) (p emb) heval0) : Fintype.card t ≤ k + 1)

private lemma avoid_finset_submodules {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Finset (Submodule ℂ V)) (hS : ∀ M ∈ S, M ≠ ⊤) :
    ∃ v : V, ∀ M ∈ S, v ∉ M := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert M S hMS ih =>
    have hM : M ≠ ⊤ := hS M (Finset.mem_insert_self M S)
    have hS' : ∀ N ∈ S, N ≠ ⊤ := fun N hN => hS N (Finset.mem_insert_of_mem hN)
    obtain ⟨v, hv⟩ := ih hS'
    by_cases hvM : v ∈ M
    · obtain ⟨w, hwM⟩ : ∃ w : V, w ∉ M := by
        by_contra h
        push Not at h
        exact hM (eq_top_iff.mpr fun x _ => h x)
      have hbad (N : Submodule ℂ V) (hN : N ∈ S) :
          Set.Subsingleton {c : ℂ | c • v + w ∈ N} := by
        intro c₁ hc₁ c₂ hc₂
        by_contra hne
        have hsub : (c₁ - c₂) • v ∈ N := by
          have h1 := N.sub_mem hc₁ hc₂
          rwa [show (c₁ • v + w) - (c₂ • v + w) = (c₁ - c₂) • v by
            rw [sub_smul]; abel] at h1
        have hvN : v ∈ N := by
          have h2 := N.smul_mem (c₁ - c₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h2
        exact hv N hN hvN
      have hfin : (⋃ N ∈ S, {c : ℂ | c • v + w ∈ N}).Finite :=
        S.finite_toSet.biUnion fun N hN => (hbad N hN).finite
      have hinf : (Set.range (fun n : ℕ => (n : ℂ))).Infinite :=
        Set.infinite_range_of_injective Nat.cast_injective
      obtain ⟨c, hc⟩ := (hinf.sdiff hfin).nonempty
      refine ⟨c • v + w, ?_⟩
      intro N hN
      rcases Finset.mem_insert.mp hN with rfl | hNS
      · intro hmem
        have hw : w ∈ N := by
          have h1 := N.sub_mem hmem (N.smul_mem c hvM)
          simpa using h1
        exact hwM hw
      · intro hmem
        exact hc.2 (Set.mem_biUnion hNS hmem)
    · refine ⟨v, ?_⟩
      intro N hN
      rcases Finset.mem_insert.mp hN with rfl | hNS
      · exact hvM
      · exact hv N hNS

private lemma trdeg_eq_zero_of_all_X_mem {n : ℕ} {Q : Ideal (MvPolynomial (Fin (n + 1)) ℂ)}
    [Q.IsPrime] (hXQ : ∀ i : Fin (n + 1), MvPolynomial.X i ∈ Q) :
    Algebra.trdeg ℂ (MvPolynomial (Fin (n + 1)) ℂ ⧸ Q) = 0 := by
  let R := MvPolynomial (Fin (n + 1)) ℂ
  have hsurj : ∀ f : R, ∃ c : ℂ, Ideal.Quotient.mk Q f = algebraMap ℂ (R ⧸ Q) c := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨c, rfl⟩
    | add f g hf hg =>
      obtain ⟨c₁, h₁⟩ := hf
      obtain ⟨c₂, h₂⟩ := hg
      exact ⟨c₁ + c₂, by rw [map_add, map_add, h₁, h₂]⟩
    | mul_X f i _ =>
      refine ⟨0, ?_⟩
      rw [map_mul, map_zero, Ideal.Quotient.eq_zero_iff_mem.mpr (hXQ i), mul_zero]
  have : Algebra.IsAlgebraic ℂ (R ⧸ Q) := by
    constructor
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨c, hc⟩ := hsurj f
    rw [hc]
    exact isAlgebraic_algebraMap c
  exact trdeg_eq_zero (R := ℂ) (A := R ⧸ Q)

private lemma choose_avoiding_linear_form {n : ℕ} (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    ∃ c₀ : Fin (n + 1) → ℂ,
      ∀ P ∈ J.minimalPrimes, (∃ i : Fin (n + 1), MvPolynomial.X i ∉ P) →
        (∑ i : Fin (n + 1), MvPolynomial.C (c₀ i) * MvPolynomial.X i) ∉ P := by
  classical
  let R := MvPolynomial (Fin (n + 1)) ℂ
  have hfin : J.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing R J
  let allMin : Finset (Ideal R) := hfin.toFinset
  let badMin : Finset (Ideal R) := allMin.filter (fun P => ∃ i : Fin (n + 1), MvPolynomial.X i ∉ P)
  let linForm : (Fin (n + 1) → ℂ) →ₗ[ℂ] R :=
    { toFun := fun c => ∑ i : Fin (n + 1), MvPolynomial.C (c i) * MvPolynomial.X i
      map_add' := fun a b => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
        exact (MvPolynomial.smul_eq_C_mul (MvPolynomial.C (a i) * MvPolynomial.X i) r).symm }
  let subOf (P : Ideal R) : Submodule ℂ (Fin (n + 1) → ℂ) :=
    (P.restrictScalars ℂ).comap linForm
  have hproper : ∀ P ∈ badMin, subOf P ≠ ⊤ := by
    intro P hP htop
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hP).2
    let ei : Fin (n + 1) → ℂ := fun j => if j = i then 1 else 0
    have hmem : ei ∈ subOf P := htop ▸ Submodule.mem_top
    have hli : linForm ei = MvPolynomial.X i := by simp [linForm, ei]
    change linForm ei ∈ P at hmem
    rw [hli] at hmem
    exact hi hmem
  obtain ⟨c₀, hc₀⟩ := avoid_finset_submodules (badMin.image subOf) (by
    intro M hM
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hM
    exact hproper P hP)
  refine ⟨c₀, fun P hPmin hbad hmem => ?_⟩
  have hPin : P ∈ badMin := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hPmin, hbad⟩
  exact hc₀ (subOf P) (Finset.mem_image_of_mem subOf hPin) hmem

private lemma exists_linear_forms {n : ℕ} :
    ∀ (d : ℕ) (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ)),
      IsHomogIdeal J →
      (∀ P ∈ J.minimalPrimes, Algebra.trdeg ℂ (MvPolynomial (Fin (n + 1)) ℂ ⧸ P) ≤ (d : Cardinal)) →
      ∃ L : Fin d → Fin (n + 1) → ℂ,
        ∀ z : Fin (n + 1) → ℂ,
          (∀ f ∈ J, MvPolynomial.eval z f = 0) →
          (∀ j : Fin d, (∑ i : Fin (n + 1), L j i * z i) = 0) →
          z = 0 := by
  classical
  let R := MvPolynomial (Fin (n + 1)) ℂ
  intro d
  induction d with
  | zero =>
    intro J hJhom htr
    refine ⟨Fin.elim0, fun z hzJ _ => ?_⟩
    let Mz : Ideal R := RingHom.ker (MvPolynomial.eval z)
    have : Mz.IsPrime := by
      rw [Ideal.isPrime_iff]
      refine ⟨?_, ?_⟩
      · intro htop
        have h1 : (1 : R) ∈ Mz := htop ▸ Submodule.mem_top
        simp [Mz] at h1
      · intro a b hab
        simp only [Mz, RingHom.mem_ker, map_mul, mul_eq_zero] at hab ⊢
        exact hab
    have hJM : J ≤ Mz := fun f hf => hzJ f hf
    obtain ⟨P, hPmin, hPM⟩ := Ideal.exists_minimalPrimes_le hJM
    have : P.IsPrime := hPmin.1.1
    have hPhom : IsHomogIdeal P := minimalPrime_isHomog hJhom hPmin
    have hP0 : Algebra.trdeg ℂ (R ⧸ P) = 0 :=
      le_antisymm (by simpa using htr P hPmin) zero_le
    have hX := X_mem_of_trdeg_zero hPhom hP0
    funext i
    have hi : MvPolynomial.X i ∈ Mz := hPM (hX i)
    simpa [Mz] using hi
  | succ d ih =>
    intro J hJhom htr
    obtain ⟨c₀, hc₀⟩ := choose_avoiding_linear_form J
    let ℓ : R := ∑ i : Fin (n + 1), MvPolynomial.C (c₀ i) * MvPolynomial.X i
    have hℓ_hom : ℓ.IsHomogeneous 1 := by
      apply MvPolynomial.IsHomogeneous.sum
      intro i _
      simpa using (MvPolynomial.isHomogeneous_C (Fin (n + 1)) (c₀ i)).mul
        (MvPolynomial.isHomogeneous_X ℂ i)
    let J' : Ideal R := J ⊔ Ideal.span {ℓ}
    have hJ'hom : IsHomogIdeal J' :=
      isHomogIdeal_sup hJhom (isHomogIdeal_span {ℓ} (fun g hg => by
        rw [Set.mem_singleton_iff.mp hg]; exact ⟨1, hℓ_hom⟩))
    have htr' : ∀ Q ∈ J'.minimalPrimes, Algebra.trdeg ℂ (R ⧸ Q) ≤ (d : Cardinal) := by
      intro Q hQmin
      have : Q.IsPrime := hQmin.1.1
      have hJQ : J ≤ Q := le_sup_left.trans hQmin.1.2
      have hℓQ : ℓ ∈ Q := (Ideal.span_singleton_le_iff_mem Q).mp (le_sup_right.trans hQmin.1.2)
      obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le hJQ
      have : P.IsPrime := hPmin.1.1
      by_cases hbad : ∃ i : Fin (n + 1), MvPolynomial.X i ∉ P
      · have hℓnotP : ℓ ∉ P := hc₀ P hPmin hbad
        have hPltQ : P < Q := lt_of_le_of_ne hPQ (fun heq => hℓnotP (heq ▸ hℓQ))
        have hPbound : Algebra.trdeg ℂ (R ⧸ P) ≤ ((d + 1 : ℕ) : Cardinal) := by
          simpa using htr P hPmin
        have hPfin : Algebra.trdeg ℂ (R ⧸ P) < Cardinal.aleph0 :=
          lt_of_le_of_lt hPbound Cardinal.natCast_lt_aleph0
        have hlt := trdeg_quotient_lt hPltQ hPfin
        have hlt' : Algebra.trdeg ℂ (R ⧸ Q) < ((d + 1 : ℕ) : Cardinal) :=
          lt_of_lt_of_le hlt hPbound
        obtain ⟨m, hm⟩ : ∃ m : ℕ, Algebra.trdeg ℂ (R ⧸ Q) = (m : Cardinal) :=
          Cardinal.lt_aleph0.mp (lt_trans hlt' Cardinal.natCast_lt_aleph0)
        rw [hm] at hlt' ⊢
        have hmlt : m < d + 1 := by exact_mod_cast hlt'
        exact_mod_cast (show m ≤ d by omega)
      · push Not at hbad
        rw [trdeg_eq_zero_of_all_X_mem (fun i => hPQ (hbad i))]
        exact zero_le
    obtain ⟨L', hL'⟩ := ih J' hJ'hom htr'
    refine ⟨Fin.cons c₀ L', ?_⟩
    intro z hzJ hzL
    apply hL' z
    · intro f hf
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
      rw [map_add, hzJ a ha, zero_add]
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hb
      rw [map_mul]
      have hℓ0 : MvPolynomial.eval z ℓ = 0 := by
        have h0 := hzL 0
        simp only [Fin.cons_zero] at h0
        simpa [ℓ, map_sum, map_mul] using h0
      rw [hℓ0, zero_mul]
    · intro j
      simpa using hzL j.succ

private theorem h3_proof : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R1.H3 := by
  intro n k X hX p hp
  refine ⟨projAlg_inter_zeroLocus hX p hp, ?_⟩
  let R := MvPolynomial (Fin (n + 1)) ℂ
  let S : Set R := Set.range (fun e : Fin (k + 2) ↪ Fin (n + 1) => MvPolynomial.rename e (p e))
  let J : Ideal R := Ideal.span S
  have hJhom : IsHomogIdeal J := isHomogIdeal_span S (by
    rintro _ ⟨e, rfl⟩
    obtain ⟨d, hd⟩ := (hp e).2
    exact ⟨d, (MvPolynomial.IsHomogeneous.rename_isHomogeneous_iff e.injective).mpr hd⟩)
  have htr : ∀ P ∈ J.minimalPrimes, Algebra.trdeg ℂ (R ⧸ P) ≤ ((k + 1 : ℕ) : Cardinal) := by
    intro P hPmin
    have : P.IsPrime := hPmin.1.1
    exact trdeg_le_of_proj_eqs p (fun e => (hp e).1)
      (fun e => hPmin.1.2 (Ideal.subset_span ⟨e, rfl⟩))
  obtain ⟨L, hL⟩ := exists_linear_forms (k + 1) J hJhom htr
  refine ⟨L, ?_⟩
  intro z hz0 hzY
  obtain ⟨_, w, ⟨hw0, hwe⟩, hzw⟩ := hzY
  obtain ⟨c, hc0, hwcz⟩ := projPt_eq_iff hz0 hw0 hzw.symm
  have hzJ : ∀ f ∈ J, MvPolynomial.eval z f = 0 := by
    have hle : J ≤ RingHom.ker (MvPolynomial.eval z) := by
      rw [Ideal.span_le]
      rintro _ ⟨e, rfl⟩
      show MvPolynomial.eval z (MvPolynomial.rename e (p e)) = 0
      rw [MvPolynomial.eval_rename]
      obtain ⟨d, hd⟩ := (hp e).2
      have h1 : MvPolynomial.eval (w ∘ e) (p e) = 0 := hwe e
      have h2 : w ∘ e = c • (z ∘ e) := by funext i; simp [hwcz]
      rw [h2, eval_smul_of_isHomogeneous hd] at h1
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero d hc0)
    exact fun f hf => hle hf
  by_contra hnot
  push Not at hnot
  exact hz0 (hL z hzJ hnot)

end OMA.HodgeH3Aux

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R1.H3 :=
  OMA.HodgeH3Aux.h3_proof
