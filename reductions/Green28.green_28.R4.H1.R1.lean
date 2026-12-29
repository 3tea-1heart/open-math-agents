import OMAReductions.R_Green28_green_28_R4

-- Credit: @qixingyiguan
/-!
A first collision in a flat finite convolution must consist of exactly the
two boundary representations. All cells below that diagonal have the full
mass. It remains to exclude a tie and a strict split on that one diagonal.
-/
open Green28
open scoped ENNReal
namespace OMA.R_Green28_green_28_R4_H1_R1

def H1 : Prop :=
  ∀ (P Q : PMF ℤ), P.support.Finite → Q.support.Finite →
    ∀ (c : ℝ≥0∞), c ≠ 0 → c ≠ ∞ →
    (∀ u ∈ P.support, ∀ v ∈ Q.support, (∑' i, P i * Q (u + v - i)) = c) →
    ∀ a b z : ℤ, IsLeast P.support a → IsLeast Q.support b → a + b < z →
    z - b ∈ P.support → z - a ∈ Q.support →
    (∀ u ∈ P.support, ∀ v ∈ Q.support, u + v < z → P u * Q v = c) →
    (∀ u ∈ P.support, ∀ v ∈ Q.support, u + v = z → u = a ∨ v = b) →
    P a * Q (z-a) = P (z-b) * Q b → False

def H2 : Prop :=
  ∀ (P Q : PMF ℤ), P.support.Finite → Q.support.Finite →
    ∀ (c : ℝ≥0∞), c ≠ 0 → c ≠ ∞ →
    (∀ u ∈ P.support, ∀ v ∈ Q.support, (∑' i, P i * Q (u + v - i)) = c) →
    ∀ a b z : ℤ, IsLeast P.support a → IsLeast Q.support b → a + b < z →
    z - b ∈ P.support → z - a ∈ Q.support →
    (∀ u ∈ P.support, ∀ v ∈ Q.support, u + v < z → P u * Q v = c) →
    (∀ u ∈ P.support, ∀ v ∈ Q.support, u + v = z → u = a ∨ v = b) →
    P a * Q (z-a) ≠ P (z-b) * Q b → False

lemma convolution (P Q : PMF ℤ) (z : ℤ) :
    indepSum P Q z = ∑' i, P i * Q (z-i) := by
  change (P.bind fun x => Q.bind fun y => PMF.pure (x+y)) z = _
  rw [PMF.bind_apply]
  refine tsum_congr fun i => congrArg (P i * ·) ?_
  rw [PMF.bind_apply, tsum_eq_single (z-i)]
  · rw [PMF.pure_apply, if_pos (show z = i + (z-i) by omega), mul_one]
  · intro j hj
    rw [PMF.pure_apply_of_ne _ _ (by omega), mul_zero]

lemma constantLaw (P : PMF ℤ) (h : P.support.Finite) (a : ℤ)
    (same : ∀ u ∈ P.support, P u = P a) : IsUniformOnSupport P := by
  classical
  let s := h.toFinset
  have hs (u : ℤ) : u ∈ s ↔ u ∈ P.support := h.mem_toFinset
  obtain ⟨w,hw⟩ := P.support_nonempty
  have ne : s.Nonempty := ⟨w,(hs w).mpr hw⟩
  have scale : P a * (s.card : ℝ≥0∞) = 1 := by
    rw [← P.tsum_coe, tsum_eq_sum (s := s) (fun i hi =>
      (P.apply_eq_zero_iff i).mpr (mt (hs i).mpr hi))]
    rw [Finset.sum_congr rfl (fun i hi => same i ((hs i).mp hi)),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine ⟨s,ne,PMF.ext fun i => ?_⟩
  by_cases hi : i ∈ s
  · rw [PMF.uniformOfFinset_apply_of_mem ne hi, same i ((hs i).mp hi)]
    exact ENNReal.eq_inv_of_mul_eq_one_left scale
  · rw [PMF.uniformOfFinset_apply_of_notMem ne hi]
    exact (P.apply_eq_zero_iff i).mpr (mt (hs i).mpr hi)

lemma alone {P Q : PMF ℤ} {z i j : ℤ} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (total : (∑' k, P k * Q (z-k)) = c) (full : P i * Q (z-i) = c)
    (hj : P j * Q (z-j) ≠ 0) : i = j := by
  by_contra ne
  have h := ENNReal.sum_le_tsum (f := fun k => P k * Q (z-k)) {i,j}
  rw [Finset.sum_pair ne, total, full] at h
  have lt := ENNReal.add_lt_add_left hc (pos_iff_ne_zero.mpr hj)
  rw [add_zero] at lt
  exact (not_lt_of_ge h) lt

theorem main : H1 → H2 → OMA.R_Green28_green_28_R4.H1 := by
  classical
  rintro tie split P Q _ ⟨hp,hq,s,hs,law⟩
  obtain ⟨a,ha,ma⟩ := Set.exists_min_image _ id hp P.support_nonempty
  obtain ⟨b,hb,mb⟩ := Set.exists_min_image _ id hq Q.support_nonempty
  change ∀ i ∈ P.support, a ≤ i at ma
  change ∀ i ∈ Q.support, b ≤ i at mb
  let c := (s.card : ℝ≥0∞)⁻¹
  have flat (u) (hu : u ∈ P.support) (v) (hv : v ∈ Q.support) :
      (∑' i, P i * Q (u+v-i)) = c := by
    rw [← convolution, law]
    apply PMF.uniformOfFinset_apply_of_mem hs
    apply (PMF.mem_support_uniformOfFinset_iff hs (u+v)).mp
    rw [← law, PMF.mem_support_iff, convolution]
    apply ne_of_gt
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum u)
    rw [add_sub_cancel_left]
    exact pos_iff_ne_zero.mpr (mul_ne_zero hu hv)
  have cn : c ≠ 0 := by simp [c]
  have ct : c ≠ ∞ := by simp [c, hs.ne_empty]
  let D : Set (ℤ × ℤ) := {p | p.1 ∈ P.support ∧ p.2 ∈ Q.support ∧ P p.1 * Q p.2 ≠ c}
  have fd : D.Finite := (hp.prod hq).subset fun _ h => ⟨h.1,h.2.1⟩
  by_cases bad : D.Nonempty
  · obtain ⟨⟨x,y⟩,⟨hx,hy,defect⟩,least⟩ :=
      Set.exists_min_image _ (fun p => p.1 + p.2) fd bad
    let z := x + y
    have early (u) (hu : u ∈ P.support) (v) (hv : v ∈ Q.support) (lt : u+v < z) :
        P u * Q v = c := by
      by_contra ne
      exact (not_le.mpr lt) (least (u,v) ⟨hu,hv,ne⟩)
    have tot : (∑' i, P i * Q (z-i)) = c := flat x hx y hy
    have other : ∃ j, j ≠ x ∧ j ∈ P.support ∧ z-j ∈ Q.support := by
      by_contra h
      apply defect
      rw [← tot, tsum_eq_single x]
      · rw [show z-x = y by unfold z; omega]
      · intro j hj
        by_contra hn
        exact h ⟨j,hj,left_ne_zero_of_mul hn,right_ne_zero_of_mul hn⟩
    obtain ⟨j,hj,hjp,hjq⟩ := other
    have nx : P x * Q (z-x) ≠ 0 := by
      rw [show z-x = y by unfold z; omega]
      exact mul_ne_zero hx hy
    have nj : P j * Q (z-j) ≠ 0 := mul_ne_zero hjp hjq
    have edge (u) (hu : u ∈ P.support) (v) (hv : v ∈ Q.support) (e : u+v = z) :
        u = a ∨ v = b := by
      by_contra! h
      have hau := ma u hu
      have hbv := mb v hv
      have eu := early u hu b hb (by omega)
      have ev := early a ha v hv (by omega)
      have e0 := early a ha b hb (by omega)
      have pu := (ENNReal.mul_left_inj hb (Q.apply_ne_top b)).mp (eu.trans e0.symm)
      have fill : P u * Q (z-u) = c := by rw [pu, show z-u = v by omega, ev]
      exact hj ((alone ct tot fill nj).symm.trans (alone ct tot fill nx))
    have ex := edge x hx y hy rfl
    have ej := edge j hjp (z-j) hjq (by omega)
    have ax := ma x hx
    have aj := ma j hjp
    have by' := mb y hy
    have ez : z = x+y := rfl
    have gap : a + b < z := by omega
    have left : z-b ∈ P.support := by
      rcases (show z-b = x ∨ z-b = j by omega) with h|h
      · rwa [h]
      · rwa [h]
    have right : z-a ∈ Q.support := by
      rcases (show z-a = y ∨ z-a = z-j by omega) with h|h
      · rwa [h]
      · rwa [h]
    have aa : IsLeast P.support a := ⟨ha,fun _ h => ma _ h⟩
    have bb : IsLeast Q.support b := ⟨hb,fun _ h => mb _ h⟩
    exfalso
    by_cases eq : P a * Q (z-a) = P (z-b) * Q b
    · exact tie P Q hp hq c cn ct flat a b z aa bb gap left right early edge eq
    · exact split P Q hp hq c cn ct flat a b z aa bb gap left right early edge eq
  · have all (u) (hu : u ∈ P.support) (v) (hv : v ∈ Q.support) : P u * Q v = c := by
      by_contra ne
      exact bad ⟨(u,v),hu,hv,ne⟩
    exact ⟨constantLaw P hp a fun u hu =>
      (ENNReal.mul_left_inj hb (Q.apply_ne_top b)).mp ((all u hu b hb).trans (all a ha b hb).symm),
      constantLaw Q hq b fun v hv =>
      (ENNReal.mul_right_inj ha (P.apply_ne_top a)).mp ((all a ha v hv).trans (all a ha b hb).symm)⟩

end OMA.R_Green28_green_28_R4_H1_R1
