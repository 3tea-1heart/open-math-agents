import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

-- Reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1 of step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

/-!
## Counting by a single horizontal segment

Platt and Trudgian, https://arxiv.org/abs/2004.09765, Theorem 1, give
the height and count. This is a different route to the upper bound.

Factor the zeros in a disk containing the counting rectangle. On its
right half-boundary we compare logarithms for ξ(s) and ξ(1-s).
The zero-free factor cancels because the endpoints are exchanged by
reflection. Each zero between the horizontal sides contributes exactly
2π times its multiplicity to the paired phase change. Zeros outside
those sides contribute zero. Positivity of the imaginary part of ζ
along the upper edge keeps the principal logarithm continuous.

The three inputs concern the archimedean phase, a two-sum approximation
at the single height T, and finite real arithmetic. The latter uses only
96 moments with 691008 terms each. After multiplication by exp(x), the
moments are exponential series coefficients. The proof controls every
higher coefficient at once with a geometric majorant.

For reproducing the numerical test, evaluate log and sin with directed
intervals, then update the two powers by multiplication. A separate
160-bit interval check found the smallest lower endpoint at k = 95,
above 0.069. The formal proof below requires the finite inequalities
as a hypothesis and uses no numerical oracle.
-/

open Complex Filter Set MeasureTheory Metric
open scoped Topology Classical ComplexConjugate

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/81d1ad436bba5b11c78a1a9c6887d164607de707/proofs/Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.lean
-- Credit: @MonMothma1ABY
-- Factoring an entire function and taking the logarithm of the remaining unit.
lemma removeZeros (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    (S : Finset ℂ) (hS : ∀ a ∈ S, f a = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ a ∈ S, g a ≠ 0) ∧
      ∀ z, f z = (∏ a ∈ S, (z-a)^(analyticOrderNatAt f a)) * g z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨g,hg,hn,he⟩ := ih fun b hb => hS b (Finset.mem_insert_of_mem hb)
    let P := fun z : ℂ => ∏ b ∈ S, (z-b)^(analyticOrderNatAt f b)
    have hp : AnalyticAt ℂ P a := by unfold P; fun_prop
    have hnP : P a ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb => pow_ne_zero _
        (sub_ne_zero.mpr fun h => ha (h ▸ hb))
    have hne : analyticOrderAt g a ≠ ⊤ := by
      intro h
      have heq := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero a hg.analyticAt).mp h
      apply h0
      rw [he, heq]
      simp
    have horder : analyticOrderNatAt f a = analyticOrderNatAt g a := by
      have hp0 := hp.analyticOrderAt_eq_zero.mpr hnP
      have he' : f = P * g := funext he
      rw [he', analyticOrderNatAt_mul hp (hg.analyticAt _) (by simp [hp0]) hne]
      simp [analyticOrderNatAt, hp0]
    obtain ⟨u,hu,hu0,hue⟩ :=
      ((hg.analyticAt a).analyticOrderNatAt_eq_iff hne).mp horder.symm
    let v (z : ℂ) := if z = a then u a else g z / (z-a)^analyticOrderNatAt f a
    have hv : Differentiable ℂ v := by
      intro z
      by_cases hz : z = a
      · subst z
        apply hu.differentiableAt.congr_of_eventuallyEq
        filter_upwards [hue] with t ht
        simp only [v]
        split
        · exact congrArg u (by assumption : t = a).symm
        · rename_i h
          rw [ht,smul_eq_mul,mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h))]
      · apply ((hg z).div ((differentiableAt_id.sub_const a).pow _)
          (pow_ne_zero (analyticOrderNatAt f a) (sub_ne_zero.mpr hz))).congr_of_eventuallyEq
        filter_upwards [eventually_ne_nhds hz] with t ht
        simp [v,ht]
    refine ⟨v,hv,?_,?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz'
      · simpa [v]
      · have h : z ≠ a := fun e => ha (e ▸ hz')
        simpa only [v,if_neg h] using div_ne_zero (hn z hz') (pow_ne_zero
          (analyticOrderNatAt f a) (sub_ne_zero.mpr h))
    · intro z
      have hez : g z = (z-a)^analyticOrderNatAt f a * v z := by
        by_cases hz : z = a
        · subst z
          simpa [v,smul_eq_mul] using hue.self_of_nhds
        · simp [v,hz,mul_div_cancel₀ _ (pow_ne_zero (analyticOrderNatAt f a) (sub_ne_zero.mpr hz))]
      rw [he,hez,Finset.prod_insert ha]
      ring

lemma getLog (g : ℂ → ℂ) (hg : Differentiable ℂ g) {R : ℝ} (hR : 0 < R)
    (hn : ∀ z ∈ ball (0:ℂ) R, g z ≠ 0) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ (∀ z ∈ ball (0:ℂ) R, HasDerivAt F (logDeriv g z) z) ∧
      ∀ z ∈ ball (0:ℂ) R, Complex.exp (F z) = g z / g 0 := by
  have hd : DifferentiableOn ℂ (logDeriv g) (ball 0 R) :=
    hg.deriv.differentiableOn.div hg.differentiableOn hn
  obtain ⟨F,hF,hF'⟩ := hd.isExactOn_ball.with_val_at 0 0
  refine ⟨F,hF,hF',?_⟩
  let Q (z : ℂ) := g z / Complex.exp (F z)
  have hq (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : HasDerivAt Q 0 z := by
    have he := (hg z).hasDerivAt.div (hF' z hz).cexp (Complex.exp_ne_zero _)
    convert he using 1 <;> try rfl
    rw [logDeriv_apply]
    field_simp [hn z hz]
    ring
  intro z hz
  have h0 := mem_ball_self (x := (0:ℂ)) hR
  have he : Q z = Q 0 := by
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun w hw => (hq w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hq w hw).deriv) hz h0
  simp only [Q,hF,Complex.exp_zero,div_one] at he
  exact (eq_div_iff (hn _ h0)).mpr (by rw [mul_comm]; exact ((div_eq_iff (Complex.exp_ne_zero _)).mp he).symm)

lemma finzeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (r : ℝ) :
    {z | ‖z‖ ≤ r ∧ f z = 0}.Finite := by
  have h := (show AnalyticOnNhd ℂ f univ from fun z _ => hf.analyticAt z).preimage_zero_mem_codiscrete h0
  have h' : f ⁻¹' {0}ᶜ ∈ codiscreteWithin (closedBall (0:ℂ) r) :=
    codiscreteWithin_mono (subset_univ _) h
  refine ((isCompact_closedBall (0:ℂ) r).finite_sdiff_of_mem_codiscreteWithin h').subset ?_
  exact fun z hz => ⟨mem_closedBall_zero_iff.mpr hz.1, fun hbad => hbad hz.2⟩

lemma same_phase {D : Set ℂ} (hc : IsPreconnected D) {a b : ℂ} (ha : a ∈ D) (hb : b ∈ D)
    {f : ℂ → ℂ} (hf : ContinuousOn f D) (he : ∀ z ∈ D, exp (f z) = exp (f b)) :
    (f a).im = (f b).im := by
  have noRise (x y : ℂ) (hx : x ∈ D) (hy : y ∈ D) : (f x).im ≤ (f y).im := by
    by_contra! h
    obtain ⟨n,en⟩ := exp_eq_exp_iff_exists_int.mp ((he x hx).trans (he y hy).symm)
    have hn := congrArg Complex.im en
    simp at hn
    have p : 0 < (n:ℝ) := by
      by_contra! h'
      linarith [mul_nonpos_of_nonpos_of_nonneg h' Real.pi_pos.le]
    have p' : (1:ℝ) ≤ n := by
      have : 0 < n := by exact_mod_cast p
      exact_mod_cast (show 1 ≤ n by omega)
    obtain ⟨w,hw,ew⟩ := hc.intermediate_value hy hx (continuous_im.comp_continuousOn hf)
      (show (f y).im + Real.pi ∈ Icc (f y).im (f x).im from
        ⟨by linarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩)
    obtain ⟨m,em⟩ := exp_eq_exp_iff_exists_int.mp ((he w hw).trans (he y hy).symm)
    have hm := congrArg Complex.im em
    simp at hm
    change (f w).im = _ at ew
    have r : (2*(m:ℝ)-1)*Real.pi = 0 := by linarith
    have v := (mul_eq_zero.mp r).resolve_right Real.pi_ne_zero
    have : 2*m-1 = 0 := by exact_mod_cast v
    omega
  exact le_antisymm (noRise a b ha hb) (noRise b a hb ha)

lemma paired_arg {T : ℝ} (hT : 0 < T) (u v z : ℂ) (hu : u.im = T)
    (hv : v.im = -T) (h : |z.im| ≠ T) :
    (u-z).arg - (v-z).arg + ((z-v).arg - (z-u).arg) =
      if |z.im| ≤ T then 2*Real.pi else 0 := by
  have q (b : ℂ) (hb : 0 < b.im) : b.arg - (-b).arg = Real.pi := by
    rw [arg_neg_eq_arg_sub_pi_of_im_pos hb];ring
  have r (b : ℂ) (hb : b.im < 0) : b.arg - (-b).arg = -Real.pi := by
    rw [arg_neg_eq_arg_add_pi_of_im_neg hb];ring
  rw [← neg_sub v z,← neg_sub u z]
  split
  · rename_i hi
    obtain ⟨a,b⟩ := abs_lt.mp (lt_of_le_of_ne hi h)
    have he := q (u-z) (by rw [sub_im,hu];linarith)
    have hf := r (v-z) (by rw [sub_im,hv];linarith)
    linarith
  · rename_i hi
    rcases lt_abs.mp (lt_of_not_ge hi) with a|a
    · linarith [r (u-z) (by rw [sub_im,hu];linarith),r (v-z) (by rw [sub_im,hv];linarith)]
    · linarith [q (u-z) (by rw [sub_im,hu];linarith),q (v-z) (by rw [sub_im,hv];linarith)]

lemma count_increment {D : Set ℂ} (hc : IsPreconnected D) {a b : ℂ} (ha : a ∈ D) (hb : b ∈ D)
    (L G : ℂ → ℂ) (hL : ContinuousOn L D) (hG : ContinuousOn G D)
    (S : Finset ℂ) (m : ℂ → ℕ) (P : ℂ → ℂ → ℂ)
    (hp : ∀ z ∈ S, ContinuousOn (P z) D) (hZ : ∀ z ∈ S, ∀ w ∈ D, P z w ∈ slitPlane)
    (c d : ℂ) (he : ∀ w ∈ D, exp (L w) =
       (∏ z ∈ S, (exp c * P z w)^(m z)) * (exp (G w) * d)) :
    (L a).im - (L b).im = (G a).im - (G b).im +
      ∑ z ∈ S, (m z:ℝ) * ((P z a).arg - (P z b).arg) := by
  let Q := fun w => ∑ z ∈ S, (m z:ℂ) * (c + log (P z w))
  have hQ : ContinuousOn Q D := by
    apply continuousOn_finsetSum
    exact fun z hz => continuousOn_const.mul
      (continuousOn_const.add ((hp z hz).clog (hZ z hz)))
  have e (w : ℂ) (hw : w ∈ D) : exp (L w - G w - Q w) = d := by
    have h (z : ℂ) (hz : z ∈ S) : exp ((m z:ℂ) * (c + log (P z w))) =
        (exp c * P z w)^(m z) := by
      rw [exp_nat_mul,exp_add, exp_log (slitPlane_ne_zero (hZ z hz w hw))]
    have hq : exp (Q w) = ∏ z ∈ S, (exp c * P z w)^(m z) := by
      unfold Q; rw [exp_sum];exact Finset.prod_congr rfl h
    rw [exp_sub,exp_sub,he w hw,← hq]
    field_simp
  have h := same_phase hc ha hb ((hL.sub hG).sub hQ) (fun z hz => (e z hz).trans (e b hb).symm)
  simp only [Pi.sub_apply,sub_im] at h
  have e' : (Q a).im - (Q b).im =
      ∑ z ∈ S, (m z:ℝ) * ((P z a).arg - (P z b).arg) := by
    unfold Q; rw [Complex.im_sum,Complex.im_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    simp only [mul_im,natCast_re,natCast_im,add_im,log_im];ring
  linarith
lemma count_by_halves {T R : ℝ} (ht : 0 < T) {u v : ℂ} (hu : u.im = T) (hv : v.im = -T)
    (hv' : 1-u = v) {D : Set ℂ} (hc : IsPreconnected D) (ha : u ∈ D) (hb : v ∈ D)
    (hd : ∀ w ∈ D, w ∈ ball (0:ℂ) R ∧ 1-w ∈ ball (0:ℂ) R)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    (hsym : ∀ z : ℂ, f (1-z) = f z)
    (hZ : ∀ z : ℂ, f z = 0 → |z.im| ≠ T ∧ ∀ w ∈ D, w-z ∈ slitPlane)
    (L : ℂ → ℂ) (hL : ContinuousOn L D) (he : ∀ w ∈ D, exp (L w) = f w) :
    ∃ S : Finset ℂ, (∀ z, z ∈ S ↔ ‖z‖ ≤ R ∧ f z = 0) ∧
      (L u).im - (L v).im = Real.pi *
        ∑ z ∈ S, if |z.im| ≤ T then (analyticOrderNatAt f z : ℝ) else 0 := by
  let S := (finzeros hf h0 R).toFinset
  have hS (z : ℂ) : z ∈ S ↔ ‖z‖ ≤ R ∧ f z = 0 := Set.Finite.mem_toFinset _
  obtain ⟨g,hg,hn,hp⟩ := removeZeros f hf h0 S fun z hz => ((hS z).mp hz).2
  have hne : ∀ z ∈ ball (0:ℂ) R, g z ≠ 0 := by
    intro z hz hz'
    have h : f z = 0 := by rw [hp,hz',mul_zero]
    exact hn z ((hS z).mpr ⟨(mem_ball_zero_iff.mp hz).le,h⟩) hz'
  have hr : 0 < R := lt_of_le_of_lt (norm_nonneg _) (mem_ball_zero_iff.mp (hd u ha).1)
  obtain ⟨G,_,hdG,hG⟩ := getLog g hg hr hne
  have hGc : ContinuousOn G (ball (0:ℂ) R) :=
    fun z hz => (hdG z hz).continuousAt.continuousWithinAt
  have hG' (w : ℂ) (hw : w ∈ ball (0:ℂ) R) : exp (G w) * g 0 = g w :=
    (eq_div_iff (hne 0 (mem_ball_self hr))).mp (hG w hw)
  let m := fun z => analyticOrderNatAt f z
  have hz (z : ℂ) (w : z ∈ S) : f z = 0 := ((hS z).mp w).2
  have left := count_increment hc ha hb L G hL (hGc.mono fun w hw => (hd w hw).1)
    S m (fun z w => w-z) (by intros;fun_prop) (fun z h => (hZ z (hz z h)).2)
    0 (g 0) (by
      intro w hw
      rw [he w hw,hG' w (hd w hw).1,hp]
      simp only [exp_zero,one_mul,m])
  have right := count_increment hc ha hb L (fun w => G (1-w)) hL
    (hGc.comp (show ContinuousOn (fun w : ℂ => 1-w) D by fun_prop) (fun w hw => (hd w hw).2))
    S m (fun z w => w-(1-z)) (by intros;fun_prop)
    (fun z h => (hZ (1-z) ((hsym z).trans (hz z h))).2)
    (Real.pi*I) (g 0) (by
      intro w hw
      rw [he w hw,hG' _ (hd w hw).2,← hsym w,hp]
      simp only [exp_pi_mul_I,neg_one_mul,neg_sub,m]
      congr 1
      apply Finset.prod_congr rfl
      intro z _
      congr 1
      ring)
  rw [hv',show 1-v=u by rw [← hv'];ring] at right
  have e := congrArg₂ (· + ·) left right
  conv_rhs at e => rw [add_add_add_comm,← Finset.sum_add_distrib]
  have ee (z : ℂ) (h : z ∈ S) :
      (m z : ℝ) * ((u-z).arg - (v-z).arg) +
        (m z : ℝ) * ((u-(1-z)).arg - (v-(1-z)).arg) =
        2*Real.pi * (if |z.im| ≤ T then (analyticOrderNatAt f z : ℝ) else 0) := by
    rw [show u-(1-z)=z-v by rw [← hv']; ring, show v-(1-z)=z-u by rw [← hv'];ring,
      ← mul_add,paired_arg ht u v z hu hv (hZ z (hz z h)).1]
    unfold m
    split <;> ring
  rw [Finset.sum_congr rfl ee,← Finset.mul_sum] at e
  exact ⟨S,hS,by linarith⟩
lemma boundary {T : ℝ} (ht : 0 < T) (u v : ℂ) (hr : u.re = 1/2)
    (hi : u.im = T) (hv : 1-u=v) :
    ∃ D : Set ℂ, IsPreconnected D ∧ u ∈ D ∧ v ∈ D ∧
      ∀ w ∈ D, 1/2 ≤ w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ T ∧ (w.re = 2 ∨ |w.im| = T) := by
  let l := fun t : ℝ => (t:ℂ) + T*I
  let r := fun t : ℝ => (t:ℂ) - T*I
  let m := fun t : ℝ => (2:ℂ) + t*I
  let E := Icc (1/2:ℝ) 2
  let V := Icc (-T) T
  have l0 : l (1/2) = u := by apply Complex.ext <;> simp [l,hr,hi]
  have r0 : r (1/2) = v := by rw [← hv];apply Complex.ext <;> simp [r,hr,hi]; ring
  have l1 : l 2 = m T := by simp [l,m]
  have r1 : r 2 = m (-T) := by simp [r,m,sub_eq_add_neg]
  have he : 2 ∈ E := by norm_num [E]
  have hf : (1/2:ℝ) ∈ E := by norm_num [E]
  have hp : T ∈ V := ⟨by linarith,le_rfl⟩
  have hn : -T ∈ V := ⟨le_rfl,by linarith⟩
  refine ⟨(l '' E ∪ m '' V) ∪ r '' E, ?_, .inl (.inl ⟨_,hf,l0⟩), .inr ⟨_,hf,r0⟩, ?_⟩
  · refine IsPreconnected.union (m (-T)) (Or.inr (mem_image_of_mem m hn))
      ⟨2,he,r1⟩ ?_ (isPreconnected_Icc.image _ (by unfold r;fun_prop))
    exact IsPreconnected.union (m T) ⟨2,he,l1⟩ (mem_image_of_mem m hp)
      (isPreconnected_Icc.image _ (by unfold l;fun_prop))
      (isPreconnected_Icc.image _ (by unfold m;fun_prop))
  · rintro _ ((⟨t,ht',rfl⟩|⟨t,ht',rfl⟩)|⟨t,ht',rfl⟩)
    · simpa [l,E,abs_of_pos ht] using ht'
    · simp [m,abs_le.mpr ht']; norm_num
    · simpa [r,E,abs_of_pos ht] using ht'

lemma right_edge {s : ℂ} (hs : s.re = 2) : 0 < (riemannZeta s).re := by
  have h1 : 1 < s.re := by linarith
  have h : HasSum (fun n : ℕ => 1 / (n:ℂ)^s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow h1]
    exact (summable_one_div_nat_cpow.mpr h1).hasSum
  have h0 : s ≠ 0 := by intro he; simp [he] at hs
  have a := h.sub (hasSum_ite_eq (1:ℕ) (1:ℂ))
  have b := hasSum_zeta_two.sub (hasSum_ite_eq (1:ℕ) (1:ℝ))
  have hn := a.norm_le_of_bounded b (by
    intro i
    by_cases hi : i = 1
    · simp [hi]
    by_cases hp : i = 0
    · simp [hp,Complex.zero_cpow h0]
    simp [hi, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hp),hs])
  have ht := (Complex.abs_re_le_norm (riemannZeta s - 1)).trans hn
  rw [sub_re,one_re] at ht
  nlinarith [(abs_le.mp ht).1, Real.pi_lt_d2,Real.pi_pos]

lemma boundary_slit {T : ℝ} (ht : 0 < T)
    (hsign : ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 2 → z.im = T → 0 < (riemannZeta z).im)
    (s : ℂ) (hx : 1/2 ≤ s.re) (hu : s.re ≤ 2) (he : s.re = 2 ∨ |s.im| = T) :
    s ∈ slitPlane ∧ s-1 ∈ slitPlane ∧ riemannZeta s ∈ slitPlane := by
  simp only [mem_slitPlane_iff,sub_re,sub_im,one_re,one_im,sub_zero]
  refine ⟨Or.inl (by linarith),?_⟩
  rcases he with h|h
  · exact ⟨Or.inl (by linarith),Or.inl (right_edge h)⟩
  refine ⟨Or.inr (abs_pos.mp (h.symm ▸ ht)),Or.inr ?_⟩
  rcases (abs_eq ht.le).mp h with a|a
  · exact (hsign s hx hu a).ne'
  · have p := hsign (conj s) (by simpa using hx) (by simpa using hu) (by simp [a])
    rw [riemannZeta_conj,conj_im] at p
    linarith

lemma ends (u v : ℂ) (hv : 1-u=v) (hi : 0 < u.im) :
    u.arg + (u-1).arg - (v.arg + (v-1).arg) = 2*Real.pi := by
  have p : v.im < 0 := by rw [← hv,sub_im,one_im];linarith
  rw [show u-1 = -v by rw [← hv]; ring, show v-1= -u by rw [← hv];ring,
    arg_neg_eq_arg_add_pi_of_im_neg p,arg_neg_eq_arg_sub_pi_of_im_pos hi]
  ring

-- Normalization of ξ adapted from PrimeNumberTheoremAnd and Robin1984 via
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/RiemannHypothesis.lagarias_criterion.R1.H1.R2.H4.R1.H2.R1.H3.lean (via LTS Wiki)
-- Credit: @gearashi
-- Copyright (c) 2026 Matteo Cipollina, Copyright (c) 2025 Stefan Kebekus, Copyright (c) 2026 Jonas Whidden.
-- Apache License 2.0. Here the completed function is local and its properties are packaged together.
/-- The completed function, presented without introducing notation for it. -/
lemma completed_data :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f 0 ≠ 0 ∧ (∀ s, f (1-s) = f s) ∧
      (∀ s : ℂ, 0 < s.re → s ≠ 1 →
        f s = s * (s-1) * Gammaℝ s * riemannZeta s / 2) ∧
      ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 →
        f z = 0 ∧ analyticOrderNatAt f z = analyticOrderNatAt riemannZeta z := by
  let f := fun s : ℂ => (s * (s-1) * completedRiemannZeta₀ s + 1)/2
  have hd : Differentiable ℂ f :=
    (((differentiable_id.mul (differentiable_id.sub (differentiable_const (1 : ℂ)))).mul
      differentiable_completedZeta₀).add (differentiable_const (1 : ℂ))).div_const 2
  have h (s : ℂ) (hr : 0 < s.re) (ho : s ≠ 1) :
      f s = s * (s-1) * Gammaℝ s * riemannZeta s / 2 := by
    have hn : s ≠ 0 := by intro e; simp [e] at hr
    have h1ms : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm ho)
    unfold f
    rw [riemannZeta_def_of_ne_zero hn,completedRiemannZeta_eq]
    field_simp [Gammaℝ_ne_zero_of_re_pos hr]
    ring
  refine ⟨f,hd,by simp [f],?_,h,?_⟩
  · intro s
    unfold f
    rw [completedRiemannZeta₀_one_sub]
    ring
  intro z hpos hlt hzero
  have hn : z ≠ 0 := by intro e; simp [e] at hpos
  have ho : z ≠ 1 := by intro e; simp [e] at hlt
  refine ⟨by rw [h z hpos ho,hzero];ring,?_⟩
  let G (s : ℂ) := s * (s - 1) * Gammaℝ s / 2
  have hG : AnalyticAt ℂ G z := by
    have hG' : DifferentiableOn ℂ G {s | 0 < s.re} := by
      intro s hs
      exact (((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        (show DifferentiableAt ℂ Gammaℝ s by
          have hi : DifferentiableAt ℂ (Gammaℝ⁻¹)⁻¹ s :=
            (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
          simpa only [inv_inv] using hi)).div_const 2).differentiableWithinAt
    exact hG'.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos)
  have hG0 : G z ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hn (sub_ne_zero.mpr ho))
    (Gammaℝ_ne_zero_of_re_pos hpos)) (by norm_num)
  have hE : f =ᶠ[𝓝 z] G * riemannZeta := by
    filter_upwards [eventually_ne_nhds ho,(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos] with s hs hr
    rw [h s hr hs,Pi.mul_apply]
    unfold G;ring
  have hZ : AnalyticAt ℂ riemannZeta z :=
    (show DifferentiableOn ℂ riemannZeta {1}ᶜ from fun s hs =>
      (differentiableAt_riemannZeta hs).differentiableWithinAt).analyticAt (isOpen_compl_singleton.mem_nhds ho)
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr hE,analyticOrderAt_mul hG hZ,hG.analyticOrderAt_eq_zero.mpr hG0,zero_add]
/-- An endpoint estimate on the branch of log Gammaℝ continuous
throughout the positive half-plane. -/
def H1 : Prop :=
  let u : ℂ := 1/2 + 3000175332800 * I
  ∃ G : ℂ → ℂ, ContinuousOn G {s | 0 < s.re} ∧
    (∀ s : ℂ, 0 < s.re → exp (G s) = Gammaℝ s) ∧
    (G u).im - (G (1-u)).im ≤ 24726306874273 * Real.pi

lemma no_cut (T : ℝ) (ht : 0 < T)
    (hs : ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 2 → z.im = T → 0 < (riemannZeta z).im)
    (f : ℂ → ℂ) (h0 : f 0 ≠ 0) (hr : ∀ z, f (1-z) = f z)
    (he : ∀ s : ℂ, 0 < s.re → s ≠ 1 → f s = s * (s-1) * Gammaℝ s * riemannZeta s / 2)
    (z : ℂ) (hz : f z = 0) :
    |z.im| ≠ T ∧ ∀ s : ℂ, (s.re = 2 ∨ |s.im| = T) → s-z ∈ slitPlane := by
  have nz (w : ℂ) (hw : f w = 0) (hp : 0 < w.re) : riemannZeta w = 0 := by
    have hn : w ≠ 0 := by intro e; simp [e] at hp
    have ho : w ≠ 1 := by
      intro e;subst w
      apply h0
      simpa using (hr 1).trans hw
    by_contra hc
    rw [he w hp ho] at hw
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn (sub_ne_zero.mpr ho))
      (Gammaℝ_ne_zero_of_re_pos hp)) hc) (by norm_num) hw
  have right (w : ℂ) (hw : f w = 0) : w.re < 1 := lt_of_not_ge fun h =>
    riemannZeta_ne_zero_of_one_le_re h (nz w hw (by linarith))
  have cap (w : ℂ) (hw : f w = 0) (h : 1/2 ≤ w.re) (ht' : |w.im| = T) : False :=
    slitPlane_ne_zero (boundary_slit ht hs w h (by linarith [right w hw]) (.inr ht')).2.2
      (nz w hw (by linarith))
  have h : |z.im| ≠ T := by
    intro e
    rcases le_total (1/2) z.re with a|a
    · exact cap z hz a e
    · exact cap (1-z) ((hr z).trans hz) (by rw [sub_re,one_re];linarith) (by simpa using e)
  refine ⟨h,fun w hw => mem_slitPlane_iff.mpr ?_⟩
  rcases hw with a|a
  · exact .inl (by rw [sub_re,a];linarith [right z hz])
  · refine .inr fun b => h ?_
    rw [sub_im] at b
    rwa [← sub_eq_zero.mp b]

lemma count_top (hG : H1)
    (hs : ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 2 → z.im = 3000175332800 → 0 < (riemannZeta z).im)
    (A : Finset ℂ)
    (hA : ∀ z ∈ A, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 3000175332800) :
    (∑ z ∈ A, analyticOrderNatAt riemannZeta z) ≤ 24726306874276 := by
  let T : ℝ := 3000175332800
  let u : ℂ := 1/2 + 3000175332800 * I
  let v : ℂ := 1-u
  have ht : 0 < T := by norm_num [T]
  have hu : u.im = T := by norm_num [u,T]
  have hv : v.im = -T := by simp [v,hu]
  obtain ⟨D,hc,ha,hb,hd⟩ := boundary ht u v (by norm_num [u]) hu rfl
  obtain ⟨G,hg,eg,bg⟩ := hG
  obtain ⟨f,hf,h0,hr,he,hm⟩ := completed_data
  have hx (w : ℂ) (hw : w ∈ D) : 0 < w.re := by linarith [(hd w hw).1]
  have hz (w : ℂ) (hw : w ∈ D) :
      w ∈ slitPlane ∧ w-1 ∈ slitPlane ∧ riemannZeta w ∈ slitPlane :=
    boundary_slit ht hs w (hd w hw).1 (hd w hw).2.1 (hd w hw).2.2.2
  have h1 (w : ℂ) (hw : w ∈ D) : w ≠ 1 := sub_ne_zero.mp (slitPlane_ne_zero (hz w hw).2.1)
  let L := fun w : ℂ => log w + log (w-1) + G w + log (riemannZeta w) - log 2
  have hL : ContinuousOn L D := by
    have hZ : ContinuousOn riemannZeta D :=
      fun w hw => (differentiableAt_riemannZeta (h1 w hw)).continuousAt.continuousWithinAt
    exact ((((continuousOn_id.clog fun w hw => (hz w hw).1).add
      ((continuousOn_id.sub continuousOn_const).clog fun w hw => (hz w hw).2.1)).add
      (hg.mono hx)).add (hZ.clog fun w hw => (hz w hw).2.2)).sub continuousOn_const
  have el (w : ℂ) (hw : w ∈ D) : exp (L w) = f w := by
    unfold L
    rw [exp_sub,exp_add,exp_add,exp_add,exp_log (slitPlane_ne_zero (hz w hw).1),
      exp_log (slitPlane_ne_zero (hz w hw).2.1),eg w (hx w hw),
      exp_log (slitPlane_ne_zero (hz w hw).2.2),exp_log (by norm_num : (2:ℂ) ≠ 0),
      he w (hx w hw) (h1 w hw)]
  have hD : ∀ w ∈ D, w ∈ ball (0:ℂ) (T+3) ∧ 1-w ∈ ball (0:ℂ) (T+3) := by
    intro w hw
    obtain ⟨p,q,r,_⟩ := hd w hw
    rw [mem_ball_zero_iff,mem_ball_zero_iff]
    constructor
    · apply (norm_le_abs_re_add_abs_im _).trans_lt
      rw [abs_of_pos (hx w hw)]
      linarith
    · apply (norm_le_abs_re_add_abs_im _).trans_lt
      simp only [sub_re,one_re,sub_im,one_im,zero_sub,abs_neg]
      have : |1-w.re| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
      linarith
  obtain ⟨S,hS,hcount⟩ := count_by_halves ht hu hv rfl hc ha hb hD f hf h0 hr
    (fun z h => ⟨(no_cut T ht hs f h0 hr he z h).1,fun w hw =>
      (no_cut T ht hs f h0 hr he z h).2 w (hd w hw).2.2.2⟩) L hL el
  have hdiff : (L u).im - (L v).im < 24726306874277 * Real.pi := by
    change (G u).im - (G v).im ≤ _ at bg
    have h := ends u v rfl (hu.symm ▸ ht)
    simp only [L,sub_im,add_im,log_im]
    linarith [arg_le_pi (riemannZeta u), neg_pi_lt_arg (riemannZeta v)]
  have hs' : A ⊆ S := by
    intro z hz'
    obtain ⟨a,b,c,d⟩ := hA z hz'
    apply (hS z).mpr
    refine ⟨(norm_le_abs_re_add_abs_im _).trans ?_,(hm z b c a).1⟩
    rw [abs_of_pos b]
    change |z.im| ≤ T at d
    linarith
  let M := fun z : ℂ => if |z.im| ≤ T then (analyticOrderNatAt f z : ℝ) else 0
  have lt : (∑ z ∈ S, M z) < 24726306874277 := by
    apply lt_of_mul_lt_mul_left _ Real.pi_pos.le
    unfold M;rw [← hcount,mul_comm]
    exact hdiff
  have le : (↑(∑ z ∈ A, analyticOrderNatAt riemannZeta z) : ℝ) ≤ ∑ z ∈ S, M z := by
    push_cast
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg hs' (f:=M) (by intros;unfold M;split <;> positivity))
    intro z hz'
    obtain ⟨a,b,c,d⟩ := hA z hz'
    unfold M
    rw [(hm z b c a).2,if_pos (show |z.im| ≤ T from d)]
  have : (∑ z ∈ A, analyticOrderNatAt riemannZeta z) < 24726306874277 := by exact_mod_cast le.trans_lt lt
  omega
/-- One-sided approximate functional equation on just one horizontal
segment. Here x/27 = Re(z) - 1/2, and both sums have the same cutoff. -/
def H2 : Prop :=
  let T : ℝ := 3000175332800
  let L := Real.log (T/(2*Real.pi))
  let a := fun n : ℕ => Real.sin (-T * Real.log n) / Real.sqrt n
  let b := fun n : ℕ => Real.sin (T*(1-L) + Real.pi/4 + T*Real.log n) / Real.sqrt n
  let r := fun n : ℕ => 1 - Real.log n / 27
  let s := fun n : ℕ => 1 - (L-Real.log n) / 27
  ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 2 → z.im = T →
    let x := 27 * (z.re - 1/2)
    ∑ n ∈ Finset.Icc 1 691008, (a n * Real.exp ((r n-1)*x) +
      b n * Real.exp ((s n-1)*x)) ≤ (riemannZeta z).im + 0.05

/-- Finite moment certificate. Each n contributes two geometric
progressions, so evaluating the sines once per n suffices. -/
def H3 : Prop :=
  let T : ℝ := 3000175332800
  let L := Real.log (T/(2*Real.pi))
  let a := fun n : ℕ => Real.sin (-T * Real.log n) / Real.sqrt n
  let b := fun n : ℕ => Real.sin (T*(1-L) + Real.pi/4 + T*Real.log n) / Real.sqrt n
  let r := fun n : ℕ => 1 - Real.log n / 27
  let s := fun n : ℕ => 1 - (L-Real.log n) / 27
  ∀ k : ℕ, k < 96 →
    0.06 ≤ ∑ n ∈ Finset.Icc 1 691008, (a n * r n^k + b n * s n^k)

lemma exp_sum (x : ℝ) : HasSum (fun k : ℕ => x^k / k.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

lemma poly_tail {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 41)
    (M : ℕ → ℝ) (ha : ∀ k, -1400000 ≤ M k)
    (hp : ∀ k < 96, 0.06 ≤ M k) (y : ℝ)
    (he : HasSum (fun k : ℕ => M k * (x^k / k.factorial)) y) :
    0.05 * Real.exp x < y := by
  let E : ℝ := 2000000 / 2^96
  have a : 0.06 * Real.exp x ≤ y + E * Real.exp (2*x) := by
    refine hasSum_le ?_ ((exp_sum x).mul_left (0.06:ℝ)) (he.add ((exp_sum (2*x)).mul_left E))
    intro k
    have hh : 0.06 ≤ M k + E*2^k := by
      by_cases h : k < 96
      · exact (hp k h).trans (le_add_of_nonneg_right (by unfold E;positivity))
      · have hk := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_of_not_gt h)
        unfold E
        linarith [ha k]
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ x^k/(k.factorial:ℝ))).trans_eq (by ring)
  have eh : Real.exp x ≤ 3^41 := by
    refine (Real.exp_le_exp.mpr hu).trans ?_
    rw [show (41:ℝ) = (41:ℕ)* (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have b : E * Real.exp x < 0.01 := by unfold E;linarith
  rw [two_mul,Real.exp_add] at a
  linarith only [a, mul_lt_mul_of_pos_right b (Real.exp_pos x)]

lemma scaled_exp (S : Finset ℕ) (x : ℝ) (a r : ℕ → ℝ) :
    HasSum (fun k : ℕ => (∑ n ∈ S, a n * r n ^ k) * (x^k/k.factorial))
      (Real.exp x * ∑ n ∈ S, a n * Real.exp ((r n-1)*x)) := by
  have e : HasSum (fun k : ℕ => ∑ n ∈ S, a n * ((r n*x)^k/k.factorial))
      (∑ n ∈ S, a n * Real.exp (r n*x)) :=
    hasSum_sum (fun n _ => (exp_sum (r n*x)).mul_left (a n))
  convert e using 1
  · funext k
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intros;rw [mul_pow];ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_left_comm,← Real.exp_add,show x+(r n-1)*x = r n*x by ring]

lemma signed_moments {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 41)
    (a b r s : ℕ → ℝ)
    (ha : ∀ i ∈ Finset.Icc 1 691008, |a i| ≤ 1 ∧ |b i| ≤ 1 ∧ |r i| ≤ 1 ∧ |s i| ≤ 1)
    (hp : ∀ k : ℕ, k < 96 →
      0.06 ≤ ∑ n ∈ Finset.Icc 1 691008, (a n * r n^k + b n * s n^k)) :
    0.05 < ∑ n ∈ Finset.Icc 1 691008, (a n * Real.exp ((r n-1)*x) +
      b n * Real.exp ((s n-1)*x)) := by
  let S : Finset ℕ := Finset.Icc 1 691008
  have h (u v : ℝ) (h1 : |u| ≤ 1) (h2 : |v| ≤ 1) (k : ℕ) : -1 ≤ u * v^k := by
    suffices h : |u * v^k| ≤ 1 from (abs_le.mp h).1
    rw [abs_mul,abs_pow]
    exact mul_le_one₀ h1 (by positivity) (pow_le_one₀ (abs_nonneg _) h2)
  let M := fun k : ℕ => ∑ n ∈ S, (a n * r n^k + b n * s n^k)
  have hM (k : ℕ) : -1400000 ≤ M k := by
    have w : (∑ _n ∈ S, (-2:ℝ)) ≤ M k := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨p,q,t,u⟩ := ha n hn
      linarith only [h _ _ p t k,h _ _ q u k]
    exact le_trans (by rw [Finset.sum_const,nsmul_eq_mul];unfold S;rw [Nat.card_Icc];norm_num) w
  apply lt_of_mul_lt_mul_right _ (Real.exp_pos x).le
  refine poly_tail hx hu M hM hp _ ?_
  convert (scaled_exp S x a r).add (scaled_exp S x b s) using 1
  · funext k; simp only [M,Finset.sum_add_distrib,add_mul]
  · simp only [Finset.sum_add_distrib,S];ring

lemma horizon (hf : H2) (hm : H3)
    (z : ℂ) (hl : 1/2 ≤ z.re) (hu : z.re ≤ 2) (ht : z.im = 3000175332800) :
    0 < (riemannZeta z).im := by
  let T : ℝ := 3000175332800
  let L := Real.log (T/(2*Real.pi))
  let a := fun n : ℕ => Real.sin (-T * Real.log n) / Real.sqrt n
  let b := fun n : ℕ => Real.sin (T*(1-L) + Real.pi/4 + T*Real.log n) / Real.sqrt n
  let r := fun n : ℕ => 1 - Real.log n / 27
  let s := fun n : ℕ => 1 - (L-Real.log n) / 27
  let x := 27 * (z.re - 1/2)
  have p : 0 < 2*Real.pi := by positivity
  have t : 691008 ≤ T/(2*Real.pi) := by
    rw [le_div_iff₀ p]
    unfold T
    linarith [Real.pi_lt_d2]
  have e : T/(2*Real.pi) ≤ Real.exp 27 := by
    have h : (2.71:ℝ)^27 ≤ Real.exp 27 := by
      rw [show (27:ℝ) = (27:ℕ)*(1:ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    apply le_trans _ h
    rw [div_le_iff₀ p]; unfold T
    linarith [Real.pi_gt_d2]
  have u : L ≤ 27 := (Real.log_le_iff_le_exp (by linarith : 0 < T/(2*Real.pi))).mpr e
  have ha (i : ℕ) (hi : i ∈ Finset.Icc 1 691008) :
      |a i| ≤ 1 ∧ |b i| ≤ 1 ∧ |r i| ≤ 1 ∧ |s i| ≤ 1 := by
    obtain ⟨p1,p2⟩ := Finset.mem_Icc.mp hi
    have k1 : 1 ≤ (i:ℝ) := by exact_mod_cast p1
    have k2 : (i:ℝ) ≤ T/(2*Real.pi) :=
      le_trans (by exact_mod_cast p2 : (i:ℝ) ≤ 691008) t
    have k3 := Real.log_nonneg k1
    have k4 : Real.log (i:ℝ) ≤ L := Real.log_le_log (by linarith) k2
    have h (w : ℝ) : |Real.sin w / Real.sqrt i| ≤ 1 := by
      have h1 := Real.one_le_sqrt.mpr k1
      rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _),div_le_iff₀ (by linarith)]
      linarith [Real.abs_sin_le_one w]
    exact ⟨h _,h _,abs_le.mpr (by unfold r;constructor <;> linarith),
      abs_le.mpr (by unfold s;constructor <;> linarith)⟩
  have v := signed_moments (by unfold x;linarith : 0 ≤ x) (by unfold x;linarith) a b r s ha hm
  have w := lt_of_lt_of_le v (hf z hl hu ht)
  linarith

lemma criterion (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ S : Finset ℂ,
      (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 3000175332800) →
      (∑ z ∈ S, analyticOrderNatAt riemannZeta z) ≤ 24726306874276 :=
  count_top h1 (horizon h2 h3)

theorem main : H1 → H2 → H3 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  exact criterion

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
