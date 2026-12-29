import OMAReductions.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1_H2_R1
import Mathlib

-- Step wp-find-the-value-of-the-de-bruijn-newman-constant.R1.H2.R1.H1
-- Credit: @benfavre
-- Paired Dirichlet eta holomorphicity adapted from proofs/mo-142629.lean (Apache-2.0)
-- and functional-equation zero exclusion adapted from
-- proofs/DensityHypothesis.density_hypothesis_zeta_zeros.R1.H1.R1.H1.lean (Apache-2.0).

namespace OMA.Proof_deBruijnNewman_R1_H2_R1_H1

open Filter Topology Complex

private noncomputable def alt (w : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * ((n : ℂ) + 1) ^ (-w)

private noncomputable def pair (w : ℂ) (k : ℕ) : ℂ :=
  alt w (2 * k) + alt w (2 * k + 1)

private noncomputable def F (w : ℂ) : ℂ := ∑' k, pair w k

private def H : Set ℂ := {z | 0 < z.re}

private def H' : Set ℂ := {z | 0 < z.re ∧ z ≠ 1}

private lemma succ_ne (n : ℕ) : ((n : ℂ) + 1) ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n

private lemma succ_eq (n : ℕ) : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by
  push_cast; ring

private lemma norm_cpow_succ (n : ℕ) (w : ℂ) :
    ‖((n : ℂ) + 1) ^ w‖ = ((n : ℝ) + 1) ^ w.re := by
  rw [succ_eq, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]

private lemma summable_succ_rpow {p : ℝ} :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p) ↔ p < -1 := by
  have h := summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ p) 1
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [h, Real.summable_nat_rpow]

private lemma rpow_anti {x y : ℝ} (p : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hp : p ≤ 0) :
    y ^ p ≤ x ^ p :=
  Real.rpow_le_rpow_of_nonpos hx hxy hp

private lemma pair_eq (w : ℂ) (k : ℕ) :
    pair w k = (((2 * k + 1 : ℝ)) : ℂ) ^ (-w) - (((2 * k + 1 : ℝ) + 1 : ℝ) : ℂ) ^ (-w) := by
  have he : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have ho : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  simp only [pair, alt, he, ho]
  push_cast
  ring

private lemma pair_bound (w : ℂ) (hw : 0 ≤ w.re) (k : ℕ) :
    ‖pair w k‖ ≤ ‖w‖ * ((2 * k + 1 : ℝ)) ^ (-(w.re + 1)) := by
  rw [pair_eq, norm_sub_rev]
  set a : ℝ := 2 * k + 1 with ha_def
  have ha : 1 ≤ a := by
    rw [ha_def]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-w)
  let f' : ℝ → ℂ := fun t => -w * (t : ℂ) ^ (-w - 1)
  have hderiv : ∀ t ∈ Set.Icc a (a + 1), HasDerivWithinAt f (f' t) (Set.Icc a (a + 1)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h1 := (Complex.hasStrictDerivAt_cpow_const (c := -w)
      (Complex.ofReal_mem_slitPlane.2 ht0)).hasDerivAt
    exact (h1.comp_ofReal).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico a (a + 1), ‖f' t‖ ≤ ‖w‖ * a ^ (-(w.re + 1)) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    simp only [f', norm_mul, norm_neg]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-w - 1).re = -(w.re + 1) := by simp; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_left (rpow_anti _ (by linarith) ht.1 (by linarith))
      (norm_nonneg w)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (a + 1)
    ⟨by linarith, le_rfl⟩
  simpa [f] using this

private lemma alt_differentiable (n : ℕ) : Differentiable ℂ (fun w => alt w n) := by
  intro w
  unfold alt
  exact (differentiableAt_id.neg.const_cpow (Or.inl (succ_ne n))).const_mul _

private lemma summable_bound (σ R : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => R * ((2 * k + 1 : ℝ)) ^ (-(σ + 1))) := by
  refine Summable.mul_left R ?_
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_succ_rpow.2 (show -(σ + 1) < -1 by linarith))
  apply rpow_anti _ (by positivity) _ (by linarith)
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

private lemma F_differentiableOn : DifferentiableOn ℂ F H := by
  intro w0 hw0
  have hw0' : 0 < w0.re := hw0
  set U : Set ℂ := {z | w0.re / 2 < z.re} ∩ {z | ‖z‖ < ‖w0‖ + 1} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hmem : w0 ∈ U := ⟨by show w0.re / 2 < w0.re; linarith, by show ‖w0‖ < ‖w0‖ + 1; linarith⟩
  have hd : DifferentiableOn ℂ (fun w => ∑' k, pair w k) U := by
    refine differentiableOn_tsum_of_summable_norm (summable_bound (w0.re / 2) (‖w0‖ + 1)
      (by linarith)) (fun k => ?_) hUo (fun k z hz => ?_)
    · exact ((alt_differentiable _).add (alt_differentiable _)).differentiableOn
    · have hz1 : w0.re / 2 < z.re := hz.1
      have hz2 : ‖z‖ < ‖w0‖ + 1 := hz.2
      refine (pair_bound z (by linarith) k).trans ?_
      have h1 : (1 : ℝ) ≤ 2 * k + 1 := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      apply mul_le_mul hz2.le _ (by positivity) (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  exact (hd.differentiableAt (hUo.mem_nhds hmem)).differentiableWithinAt

private lemma two_mul_succ_cpow (w : ℂ) (k : ℕ) :
    (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-w) = (2 : ℂ) ^ (-w) * ((k : ℂ) + 1) ^ (-w) := by
  have := Complex.natCast_mul_natCast_cpow 2 (k + 1) (-w)
  push_cast at this ⊢
  rw [← this]
  ring_nf

private lemma F_eq_of_one_lt {w : ℂ} (hw : 1 < w.re) :
    F w = (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w := by
  set z : ℕ → ℂ := fun n => ((n : ℂ) + 1) ^ (-w) with hz
  have hzs : Summable z := by
    refine Summable.of_norm ?_
    simp_rw [hz, norm_cpow_succ, neg_re]
    exact summable_succ_rpow.2 (by linarith)
  have he : Summable (fun k => z (2 * k)) :=
    hzs.comp_injective (fun a b h => by simpa using h)
  have ho : Summable (fun k => z (2 * k + 1)) :=
    hzs.comp_injective (fun a b h => by simpa using h)
  have hzeta : riemannZeta w = ∑' n, z n := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
    congr 1; funext n
    show 1 / ((n : ℂ) + 1) ^ w = ((n : ℂ) + 1) ^ (-w)
    rw [Complex.cpow_neg, one_div]
  have hodd : ∑' k, z (2 * k + 1) = (2 : ℂ) ^ (-w) * riemannZeta w := by
    rw [hzeta, ← tsum_mul_left]
    congr 1; funext k
    simp only [hz]
    exact_mod_cast two_mul_succ_cpow w k
  have hpair : ∀ k, pair w k = z (2 * k) - z (2 * k + 1) := by
    intro k
    have he1 : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have ho1 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    simp only [pair, alt, he1, ho1, hz]
    ring
  have h2 : (2 : ℂ) ^ (1 - w) = 2 * (2 : ℂ) ^ (-w) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  have hsplit : ∑' n, z n = ∑' k, z (2 * k) + ∑' k, z (2 * k + 1) :=
    (HasSum.even_add_odd he.hasSum ho.hasSum).tsum_eq
  have hdiff : ∑' k, (z (2 * k) - z (2 * k + 1)) = ∑' k, z (2 * k) - ∑' k, z (2 * k + 1) :=
    (he.hasSum.sub ho.hasSum).tsum_eq
  have hev : ∑' k, z (2 * k) = riemannZeta w - ∑' k, z (2 * k + 1) := by
    rw [hzeta, hsplit]; ring
  unfold F
  simp_rw [hpair]
  rw [hdiff, hev, hodd, h2]
  ring

private lemma isOpen_H' : IsOpen H' :=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne

private lemma joinedIn_H'_to_upper {z : ℂ} (hz : z ∈ H') :
    JoinedIn H' z ⟨1, 1⟩ := by
  have hre : 0 < z.re := hz.1
  have hne : z ≠ 1 := hz.2
  have hseg : ∀ a b : ℂ, (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ H') →
      JoinedIn H' a b := by
    intro a b hab
    refine ⟨⟨⟨fun t => (1 - ((t : ℝ) : ℂ)) * a + ((t : ℝ) : ℂ) * b, by fun_prop⟩,
      by simp, by simp⟩, fun t => hab t t.2⟩
  by_cases him : z.im = 0
  · have hre_ne : z.re ≠ 1 := by
      intro h
      apply hne
      exact Complex.ext h him
    -- Move vertically from z to ⟨z.re, 1⟩, then horizontally to ⟨1, 1⟩
    have h1 : JoinedIn H' z ⟨z.re, 1⟩ := by
      apply hseg
      intro t ht
      refine ⟨?_, ?_⟩
      · simp [Complex.add_re, Complex.mul_re]; linarith
      · intro h
        have hre_eq := congrArg Complex.re h
        simp [Complex.add_re, Complex.mul_re] at hre_eq
        exact hre_ne (by linarith)
    have h2 : JoinedIn H' ⟨z.re, 1⟩ ⟨1, 1⟩ := by
      apply hseg
      intro t ht
      refine ⟨?_, ?_⟩
      · simp [Complex.add_re, Complex.mul_re]
        by_cases ht0 : t = 0
        · subst ht0; linarith
        · have h1t : 0 ≤ (1 - t) * z.re := mul_nonneg (by linarith [ht.2]) hre.le
          have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          linarith
      · intro h
        have him_eq := congrArg Complex.im h
        simp [Complex.add_im, Complex.mul_im] at him_eq
    exact h1.trans h2
  · have h1 : JoinedIn H' z ⟨2, z.im⟩ := by
      apply hseg
      intro t ht
      refine ⟨?_, ?_⟩
      · simp [Complex.add_re, Complex.mul_re]
        by_cases ht0 : t = 0
        · subst ht0; linarith
        · have h1t : 0 ≤ (1 - t) * z.re := mul_nonneg (by linarith [ht.2]) hre.le
          have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          linarith
      · intro h
        have him_eq := congrArg Complex.im h
        simp [Complex.add_im, Complex.mul_im] at him_eq
        exact him (by linarith)
    have h2 : JoinedIn H' ⟨2, z.im⟩ ⟨2, 1⟩ := by
      apply hseg
      intro t ht
      refine ⟨?_, ?_⟩
      · simp [Complex.add_re, Complex.mul_re]; linarith
      · intro h
        have hre_eq := congrArg Complex.re h
        simp [Complex.add_re, Complex.mul_re] at hre_eq
        linarith
    have h3 : JoinedIn H' ⟨2, 1⟩ ⟨1, 1⟩ := by
      apply hseg
      intro t ht
      refine ⟨?_, ?_⟩
      · simp [Complex.add_re, Complex.mul_re]; linarith [ht.1, ht.2]
      · intro h
        have him_eq := congrArg Complex.im h
        simp [Complex.add_im, Complex.mul_im] at him_eq
    exact (h1.trans h2).trans h3

private lemma isPreconnected_H' : IsPreconnected H' := by
  have hpc : IsPathConnected H' := by
    refine ⟨⟨1, 1⟩, ⟨by simp, by intro h; have := congrArg Complex.im h; simp at this⟩, ?_⟩
    intro y hy
    exact (joinedIn_H'_to_upper hy).symm
  exact hpc.isConnected.isPreconnected

private lemma F_eq_on_H' {w : ℂ} (hw : w ∈ H') :
    F w = (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w := by
  let G : ℂ → ℂ := fun z => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z
  have hF_an : AnalyticOnNhd ℂ F H' :=
    (F_differentiableOn.mono (fun z hz => hz.1)).analyticOnNhd isOpen_H'
  have hG_diff : DifferentiableOn ℂ G H' := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun u : ℂ => (1 : ℂ) - (2 : ℂ) ^ (1 - u)) z :=
      (differentiableAt_const 1).sub
        (((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl two_ne_zero))
    have h2 : DifferentiableAt ℂ riemannZeta z := differentiableAt_riemannZeta hz.2
    exact (h1.mul h2).differentiableWithinAt
  have hG_an : AnalyticOnNhd ℂ G H' := hG_diff.analyticOnNhd isOpen_H'
  have h2_mem : (2 : ℂ) ∈ H' := ⟨by norm_num, by norm_num⟩
  have hev : F =ᶠ[𝓝 (2 : ℂ)] G := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show 1 < (2 : ℂ).re by norm_num)] with z hz
    exact F_eq_of_one_lt hz
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an isPreconnected_H' h2_mem hev hw

private lemma riemannZeta_ofReal_ne_zero {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    riemannZeta (x : ℂ) ≠ 0 := by
  intro hz
  have hmem : (x : ℂ) ∈ H' := ⟨by simpa using hx0, by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith⟩
  have hF0 : F (x : ℂ) = 0 := by
    rw [F_eq_on_H' hmem, hz, mul_zero]
  have hsum_norm : Summable (fun k : ℕ => ‖pair (x : ℂ) k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => pair_bound (x : ℂ) (by simpa using hx0.le) k) ?_
    simpa using summable_bound x ‖(x : ℂ)‖ hx0
  have hsum : Summable (fun k : ℕ => pair (x : ℂ) k) := hsum_norm.of_norm
  have hterm : ∀ k : ℕ, (pair (x : ℂ) k).re =
      ((2 * k + 1 : ℝ)) ^ (-x) - ((2 * k + 1 : ℝ) + 1) ^ (-x) := by
    intro k
    rw [pair_eq]
    have h1 : (0 : ℝ) < 2 * k + 1 := by positivity
    have h2 : (0 : ℝ) < (2 * k + 1 : ℝ) + 1 := by positivity
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow h1.le, ← Complex.ofReal_cpow h2.le]
    simp
  have hre_sum : (F (x : ℂ)).re = ∑' k : ℕ, (pair (x : ℂ) k).re :=
    Complex.re_tsum hsum
  have hre_summable : Summable (fun k : ℕ => (pair (x : ℂ) k).re) :=
    Complex.reCLM.summable hsum
  have hnonneg : ∀ k : ℕ, 0 ≤ (pair (x : ℂ) k).re := by
    intro k
    rw [hterm]
    have hle : ((2 * k + 1 : ℝ) + 1) ^ (-x) ≤ ((2 * k + 1 : ℝ)) ^ (-x) :=
      rpow_anti (-x) (by positivity) (by linarith) (by linarith)
    linarith
  have hpos0 : 0 < (pair (x : ℂ) 0).re := by
    rw [hterm 0]
    simp only [Nat.cast_zero, mul_zero, zero_add, Real.one_rpow]
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    have hlt : (2 : ℝ) ^ (-x) < (1 : ℝ) ^ (-x) :=
      Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (by linarith)
    rw [Real.one_rpow] at hlt
    linarith
  have hpos : 0 < ∑' k : ℕ, (pair (x : ℂ) k).re :=
    hre_summable.tsum_pos hnonneg 0 hpos0
  rw [hF0, Complex.zero_re] at hre_sum
  linarith

end OMA.Proof_deBruijnNewman_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1_H2_R1.H1 := by
  intro s _ hout hs0 htriv hs1
  have hs_lt : s.re < 1 := by
    by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hs0
  have hs_ne0 : s ≠ 0 := by
    intro h0
    rw [h0, riemannZeta_zero] at hs0
    norm_num at hs0
  have hgamma_ne0 : Complex.Gammaℝ s ≠ 0 := by
    intro hg0
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hg0
    cases n with
    | zero =>
      simp at hn
      exact hs_ne0 hn
    | succ k =>
      apply htriv
      refine ⟨k, ?_⟩
      rw [hn]
      push_cast
      ring
  have hcomp : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs_ne0] at hs0
    exact (div_eq_zero_iff.mp hs0).resolve_right hgamma_ne0
  have h1s_ne0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have h1s_zero : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_def_of_ne_zero h1s_ne0, completedRiemannZeta_one_sub, hcomp, zero_div]
  have hs_pos : 0 < s.re := by
    by_contra hle
    have h1s_ge : 1 ≤ (1 - s).re := by
      simp
      linarith
    exact riemannZeta_ne_zero_of_one_le_re h1s_ge h1s_zero
  rcases hout with him0 | hle0 | hge1
  · have hseq : s = (s.re : ℂ) := Complex.ext rfl (by simpa using him0)
    rw [hseq] at hs0
    exact OMA.Proof_deBruijnNewman_R1_H2_R1_H1.riemannZeta_ofReal_ne_zero hs_pos hs_lt hs0
  · linarith
  · linarith
