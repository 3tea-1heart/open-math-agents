import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1
-- Credit: @MonMothma1ABY

/-!
## Counting distinct ordinates by phase comparison

Write X(s) = s(s−1)Λ(s) for the entire completed function. With
s = 3/2 + z we show that X(s−2)/X(s) maps the right half-plane into
the closed unit disk. On the imaginary axis this follows by reflection.
For growth at infinity the gamma recurrence suffices away from the
boundary, and the Mellin integral and gamma reflection control the
remaining strip.

Each critical-line ordinate t supplies zeros at 1 ± it in the z plane.
Remove those zeros one at a time by half-plane Blaschke factors.
The maximum principle keeps the quotient in the disk. Differentiating
at the boundary shows that its phase, with our choice of sign, is
monotone. Consequently every pair contributes at least
arctan(U−t) + arctan(U+t) to the argument of X(3/2+iU) from 0 to U.

This comparison handles a finite subset directly, without assumptions
on other zeros. The log of zeta on the right boundary costs at most
log 3. An elementary phase bound in Euler's gamma limit controls the
gamma term. We test just above each requested height to include the
upper endpoint. The final check is an integer inequality for 4 × 42
pairs, including two extra cases past the cutoff.
-/

open Complex Filter Set Bornology Asymptotics
open scoped Topology Real Classical ComplexConjugate
noncomputable section
namespace CountLine

/-- Boundary differentiation for a phase with our sign convention. -/
lemma phaseMono {f : ℂ → ℂ} {p : ℝ → ℝ}
    (hd : ∀ z : ℂ, 0 ≤ z.re → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ 1)
    (hp : ∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ p t)
    (he : ∀ t : ℝ, 0 ≤ t → f (t*I) = exp (↑(p t) * (-2*I))) :
    MonotoneOn p (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun t ht => (hp t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hp t (interior_subset ht)).differentiableWithinAt
  intro t ht
  rw [interior_Ici] at ht
  change 0 < t at ht
  let z := (t:ℂ)*I
  have hD := (hd z (by simp [z])).hasDerivAt
  have hx := ((hp t ht.le).hasDerivAt.ofReal_comp.mul_const (-2*I)).cexp
  have hz : HasDerivAt (fun w : ℂ => f (w*I)) (deriv f z * I) (t:ℂ) := by
    simpa [z,Function.comp_def] using! hD.comp (t:ℂ) ((hasDerivAt_id' (t:ℂ)).mul_const I)
  have hy := hz.comp_ofReal.congr_of_eventuallyEq (f₁ := fun w => exp (↑(p w)*(-2*I))) (by
    filter_upwards [lt_mem_nhds ht] with w hw
    exact (he w hw.le).symm)
  have hh : deriv f z * I = f z * (↑(deriv p t)*(-2*I)) := by
    rw [show f z = _ from he t ht.le]
    exact hy.unique hx
  have hn : ‖f z‖ = 1 := by rw [show f z = _ from he t ht.le]; simp [norm_exp]
  have hn' : f z ≠ 0 := norm_ne_zero_iff.mp (by simp [hn])
  have hq : HasDerivAt (fun w : ℂ => f (z+w)/f z) (↑(deriv p t) * (-2)) (0:ℂ) := by
    have eq : deriv f z / f z = ↑(deriv p t) * (-2) := by
      apply (div_eq_iff hn').mpr
      apply mul_right_cancel₀ I_ne_zero
      rw [hh]
      ring
    rw [← eq]
    simpa using ((show HasDerivAt f (deriv f z) (z+0) by simpa using hD).comp 0
      ((hasDerivAt_id' (0:ℂ)).const_add z)).div_const (f z)
  have htend := (show HasDerivAt (fun w : ℂ => f (z+w)/f z)
    (↑(deriv p t) * (-2)) ↑(0:ℝ) by simpa using hq).real_of_complex.tendsto_slope_zero_right
  have hnon : ((↑(deriv p t):ℂ)*(-2)).re ≤ 0 := by
    apply le_of_tendsto htend
    filter_upwards [self_mem_nhdsWithin] with w hw
    change 0 < w at hw
    simp only [zero_add,ofReal_zero,add_zero,div_self hn',one_re,smul_eq_mul]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hw.le)
    refine sub_nonpos.mpr ((re_le_norm _).trans ?_)
    rw [norm_div,hn,div_one]
    exact hb _ (by simpa [z] using hw.le)
  simp at hnon
  linarith

def Good (f : ℂ → ℂ) :=
  (∀ z : ℂ, 0 ≤ z.re → DifferentiableAt ℂ f z) ∧
  ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ 1

lemma rightDC {f : ℂ → ℂ} (h : ∀ z : ℂ, 0 ≤ z.re → DifferentiableAt ℂ f z) :
    DiffContOnCl ℂ f {z | 0 < z.re} := by
  apply DifferentiableOn.diffContOnCl
  intro z hz
  exact (h z (closure_minimal (s := {w : ℂ | 0 < w.re}) (t := {w : ℂ | 0 ≤ w.re}) (fun x hy => (show 0 < x.re from hy).le)
    (isClosed_le continuous_const continuous_re) hz)).differentiableWithinAt

/-- Divide out one zero with a removable singularity at the node. -/
lemma discard {f : ℂ → ℂ} (hf : Good f)
    {a : ℂ} (ha : a.re = 1) (hz : f a = 0) :
    ∃ g, Good g ∧ ∀ z : ℂ, (z-a) * g z = f z * (z+conj a) := by
  let g := fun z => dslope f a z * (z+conj a)
  have gid (z : ℂ) : (z-a) * g z = f z * (z+conj a) := by
    dsimp [g]
    have he := sub_smul_dslope_of_zero hz z
    rw [smul_eq_mul] at he
    rw [← mul_assoc,he]
  have diff (z : ℂ) (h : 0 ≤ z.re) : DifferentiableAt ℂ g z := by
    refine DifferentiableAt.mul ?_ (by fun_prop)
    by_cases he : z = a
    · subst z
      have hi : {z : ℂ | 0 < z.re} ∈ 𝓝 a :=
        (isOpen_lt continuous_const continuous_re).mem_nhds (show 0 < a.re by rw [ha];norm_num)
      exact ((Complex.differentiableOn_dslope hi).mpr
        (fun w hw => (hf.1 w (le_of_lt hw)).differentiableWithinAt)).differentiableAt hi
    · exact (differentiableAt_dslope_of_ne he).mpr (hf.1 z h)
  have big (z : ℂ) (h : 0 ≤ z.re) (hlarge : ‖a‖ + 1 ≤ ‖z‖) : ‖g z‖ ≤ 3 := by
    have hd : 1 ≤ ‖z-a‖ := by linarith [norm_sub_norm_le z a]
    apply le_of_mul_le_mul_left _ (by linarith : 0 < ‖z-a‖)
    rw [← norm_mul,gid,norm_mul]
    have hp := mul_le_mul_of_nonneg_right (hf.2 z h) (norm_nonneg (z+conj a))
    have hr := norm_add_le (z-a) (2:ℂ)
    have ee : z-a+2=z+conj a := by
      have h1 : a+conj a=2 := by apply Complex.ext <;> norm_num [ha]
      linear_combination -h1
    rw [ee,norm_ofNat] at hr
    linarith
  refine ⟨g,⟨diff,fun z hz => ?_⟩,gid⟩
  apply PhragmenLindelof.right_half_plane_of_bounded_on_real (rightDC diff) _ _ _ hz
  · refine ⟨0,by norm_num,0,Asymptotics.IsBigO.of_bound 3 ?_⟩
    have ha' : ∀ᶠ z : ℂ in cobounded ℂ, ‖a‖ + 1 ≤ ‖z‖ :=
      (tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop _))
    filter_upwards [ha'.filter_mono inf_le_left, eventually_inf_principal.mpr
      (Eventually.of_forall (fun z : ℂ => fun h : 0 < z.re => h))] with w hw hw'
    simpa using big w (le_of_lt hw') hw
  · refine ⟨3,?_⟩
    change ∀ᶠ x : ℝ in atTop, ‖g ↑x‖ ≤ 3
    filter_upwards [eventually_ge_atTop (‖a‖+1)] with x hx
    have hx' : 0 ≤ x := by linarith [norm_nonneg a]
    exact big x (by simpa) (by simpa [norm_real,abs_of_nonneg hx'])
  · intro x
    let w := (x:ℂ)*I
    have hn : ‖w-a‖ = ‖w+conj a‖ := by
      rw [← norm_neg,← norm_conj]
      congr 1
      simp [w]
      ring
    have hp : 0 < ‖w-a‖ := norm_pos_iff.mpr (by
      intro eq
      have := congrArg re eq
      simp [w,ha] at this)
    apply le_of_mul_le_mul_left _ hp
    change ‖w-a‖ * ‖g w‖ ≤ ‖w-a‖ * _
    rw [← norm_mul,gid,norm_mul,mul_one,hn]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf.2 w (by simp [w]))

def pexp (x : ℝ) : ℂ := exp (↑x * (-2*I))

lemma pexp_sub (x y : ℝ) : pexp (x-y) = pexp x / pexp y := by
  simp only [pexp,ofReal_sub,sub_mul,exp_sub]

lemma pexp_arg {z : ℂ} (h : z ≠ 0) : pexp z.arg = conj z / z := by
  have he : ((z.arg:ℂ) * (-2*I)) = conj (log z) - log z := by
    apply Complex.ext <;> simp [log_im]; ring
  rw [pexp, he,exp_sub,exp_conj, exp_log h]

lemma pexp_atan (x : ℝ) :
    pexp (Real.arctan x) = (1-(x:ℂ)*I)/(1+(x:ℂ)*I) := by
  have nz : (1+(x:ℂ)*I) ≠ 0 := by
    intro e
    have := congrArg re e
    simp at this
  have hp := pexp_arg nz
  have h := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (by simp : 0 < (1+(x:ℂ)*I).re)))
  have e := Real.arctan_tan h.1 h.2
  rw [tan_arg] at e
  rw [← e] at hp
  simpa [sub_eq_add_neg] using hp

def node (t : ℝ) : ℂ := 1 + (t:ℂ)*I

lemma removeZeros {f : ℂ → ℂ} (hf : Good f) (S : Finset ℝ)
    (hz : ∀ t ∈ S, f (node t) = 0) :
    ∃ g, Good g ∧ ∀ x : ℝ, g (x * I) = f (x * I) / pexp (∑ t ∈ S, Real.arctan (x-t)) := by
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨f,hf,by simp [pexp]⟩
  | @insert t S ht ih =>
    obtain ⟨g,hg,he⟩ := discard hf (a := node t) (by simp [node]) (hz t (by simp))
    have hg' : Good (fun z => -g z) :=
      ⟨fun z h => (hg.1 z h).neg,fun z h => by simpa using hg.2 z h⟩
    have hzero (y : ℝ) (hy : y ∈ S) : -g (node y) = 0 := by
      have hid := he (node y)
      rw [hz y (by simp [hy]),zero_mul] at hid
      have hne : node y - node t ≠ 0 := by
        rw [sub_ne_zero]
        intro e
        have h := congrArg im e
        simp [node] at h
        exact ht (h ▸ hy)
      rw [(mul_eq_zero.mp hid).resolve_left hne,neg_zero]
    obtain ⟨u,hu,uh⟩ := ih hg' hzero
    refine ⟨u,hu,fun x => ?_⟩
    have hs : -g (x*I) = f (x*I) / pexp (Real.arctan (x-t)) := by
      rw [pexp_atan,div_div_eq_mul_div]
      apply (eq_div_iff _).mpr
      · push_cast
        have h := he (x*I)
        simp [node] at h
        linear_combination h
      · intro e
        have h := congrArg re e
        simp at h
    rw [uh x,hs,Finset.sum_insert ht,← div_mul_eq_div_div, show
      pexp (Real.arctan (x-t) + ∑ i ∈ S, Real.arctan (x-i)) =
      pexp (Real.arctan (x-t)) * pexp (∑ i ∈ S, Real.arctan (x-i))
      by simp only [pexp,ofReal_add,add_mul,exp_add]]

lemma pairSum {f : ℂ → ℂ} (hf : Good f) (S : Finset ℝ)
    (hz : ∀ t ∈ S, 0 < t ∧ f (node t) = 0 ∧ f (node (-t)) = 0)
    {p : ℝ → ℝ} (hp : ∀ x : ℝ, 0 ≤ x → DifferentiableAt ℝ p x)
    (he : ∀ x : ℝ, 0 ≤ x → f (x*I) = pexp (p x))
    (hp0 : p 0 = 0) {U : ℝ} (hu : 0 ≤ U) :
    (∑ t ∈ S, (Real.arctan (U-t) + Real.arctan (U+t))) ≤ p U := by
  let A := S ∪ S.image Neg.neg
  have dis : Disjoint S (S.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx'
    linarith [(hz y hy).1,(hz _ hx).1]
  have ha : ∀ t ∈ A, f (node t) = 0 := by
    intro t ht
    rcases Finset.mem_union.mp ht with hs|hs
    · exact (hz _ hs).2.1
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
      exact (hz _ hx).2.2
  obtain ⟨g,hg,ge⟩ := removeZeros hf A ha
  let q := fun x : ℝ => ∑ t ∈ A, Real.arctan (x-t)
  have hs (x : ℝ) : q x =
      ∑ t ∈ S, (Real.arctan (x-t) + Real.arctan (x+t)) := by
    unfold q A
    rw [Finset.sum_union dis,Finset.sum_image (neg_injective.injOn),Finset.sum_add_distrib]
    simp
  have h := phaseMono (p := fun x => p x - q x) hg.1 hg.2
    (fun t ht => (hp t ht).sub (by
      unfold q
      apply DifferentiableAt.fun_sum
      intro i hi
      exact (Real.hasDerivAt_arctan _).differentiableAt.comp t
        (((hasDerivAt_id' t).sub_const i).differentiableAt)))
    (fun t ht => by rw [ge,he t ht];exact (pexp_sub _ _).symm)
    (show 0 ∈ Ici (0:ℝ) by simp) (show U ∈ Ici (0:ℝ) from hu) hu
  have q0 : q 0 = 0 := by rw [hs]; simp
  dsimp only at h
  rw [hp0,q0,hs] at h
  linarith

section

open ArithmeticFunction

lemma telesc (x : ℝ) (h : 1 ≤ x) :
    (1:ℝ) / (x+1)^(3/2:ℝ) ≤ 2/Real.sqrt x - 2/Real.sqrt (x+1) := by
  have hx : 0 < x := by linarith
  have hy : 0 < x+1 := by positivity
  have a := Real.sqrt_pos.mpr hx
  have b := Real.sqrt_pos.mpr hy
  have c := Real.sqrt_le_sqrt (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num) : x ≤ x+1)
  have e : Real.sqrt (x+1) - Real.sqrt x =
      1 / (Real.sqrt (x+1) + Real.sqrt x) := by
    rw [eq_div_iff (by positivity)]
    nlinarith [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
  have r : 2/Real.sqrt x - 2/Real.sqrt (x+1) =
      2 / ((Real.sqrt (x+1)+Real.sqrt x)*Real.sqrt x*Real.sqrt (x+1)) := by
    field_simp
    field_simp at e
    nlinarith
  rw [r,show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hy,Real.rpow_one,← Real.sqrt_eq_rpow]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := mul_le_mul (add_le_add_right c (Real.sqrt (x+1))) c a.le (by positivity)
  have h2 : (Real.sqrt (x+1)+Real.sqrt x)*Real.sqrt x ≤ 2*(x+1) := by
    nlinarith [Real.sq_sqrt hy.le]
  nlinarith [mul_le_mul_of_nonneg_right h2 b.le]

/-- The elementary integral comparison at real part 3/2 via telescoping. -/
lemma zBound {s : ℂ} (hs : 3/2 ≤ s.re) : ‖riemannZeta s‖ ≤ 3 := by
  have h : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h]
  let a := fun n : ℕ => 1/((n:ℂ)+1)^s
  have su : Summable a := by
    simpa [a,Function.comp_def] using (Complex.summable_one_div_nat_cpow.mpr h).comp_injective
      (show Function.Injective (fun n : ℕ => n+1) from Nat.succ_injective)
  refine le_of_tendsto (su.hasSum.tendsto_sum_nat.norm) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply (norm_sum_le _ _).trans
  suffices ∀ k : ℕ, ∑ i ∈ Finset.range (k+1), ‖a i‖ ≤ 3 - 2/Real.sqrt (k+1) by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (this k).trans (sub_le_self _ (by positivity))
  intro k
  induction k with
  | zero => norm_num [a]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have ht := telesc (k+1) (by simp)
    have hnorm : ‖a (k+1)‖ ≤ 1 / ((k:ℝ)+1+1)^(3/2:ℝ) := by
      dsimp [a]
      push_cast
      rw [norm_div,norm_one]
      apply one_div_le_one_div_of_le (by positivity)
      rw [← ofReal_natCast,← ofReal_one,← ofReal_add,← ofReal_add,
        norm_cpow_eq_rpow_re_of_pos (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hs
    push_cast
    linarith

lemma zLog {s : ℂ} (hs : 3/2 ≤ s.re) : ‖log (riemannZeta s)‖ ≤ Real.log 3 := by
  have h : 1 < s.re := by linarith
  let L := fun n : ℕ => (↑(Λ n):ℂ) / ↑(Real.log n) / (n:ℂ)^s
  have he : exp (∑' n, L n) = riemannZeta s := by
    simpa only [LSeries_def₀ (f := fun n : ℕ => (↑(Λ n):ℂ) / ↑(Real.log n)) (by simp)]
      using riemannZeta_eq_exp_LSeries h
  have hm (n : ℕ) : ‖L n‖ = Λ n / ((n:ℝ)^s.re * Real.log n) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [L]
    have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    simp only [L,norm_div,norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),norm_real,
      Real.norm_eq_abs,abs_of_nonneg hl,abs_of_nonneg vonMangoldt_nonneg]
    ring
  have hsum : ‖∑' n, L n‖ ≤ Real.log 3 := by
    by_cases hL : Summable L
    · refine (norm_tsum_le_tsum_norm hL.norm).trans ?_
      simp_rw [hm]
      rw [← log_riemannZeta_eq h]
      by_cases hpos : 0 < (riemannZeta (s.re:ℂ)).re
      · exact Real.log_le_log hpos ((re_le_norm _).trans (zBound (by simpa using hs)))
      rw [← Real.log_abs]
      by_cases h0 : (riemannZeta (s.re:ℂ)).re = 0
      · simp [h0,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)]
      exact Real.log_le_log (abs_pos.mpr h0)
        ((abs_re_le_norm _).trans (zBound (by simpa using hs)))
    · rw [tsum_eq_zero_of_not_summable hL,norm_zero]; exact Real.log_nonneg (by norm_num)
  have hi := (abs_im_le_norm _).trans hsum
  rw [← he,log_exp (by linarith [(abs_le.mp hi).1,Real.pi_gt_three,Real.log_three_lt_d9])
    (by linarith [(abs_le.mp hi).2,Real.pi_gt_three,Real.log_three_lt_d9])]
  exact hsum

end

lemma Gmajor {w : ℂ} (hw : 0 < w.re) : ‖Gamma w‖ ≤ ‖Gamma w.re‖ := by
  apply le_of_tendsto_of_tendsto (GammaSeq_tendsto_Gamma w).norm
    (GammaSeq_tendsto_Gamma (w.re:ℂ)).norm
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [GammaSeq,norm_div,norm_mul,norm_natCast_cpow_of_pos hn,ofReal_re,norm_prod]
  refine div_le_div_of_nonneg_left (by positivity) ?_ ?_
  · apply Finset.prod_pos
    intro i _
    rw [← ofReal_natCast, ← ofReal_add,norm_real, Real.norm_eq_abs]
    exact abs_pos.mpr (by positivity)
  · refine Finset.prod_le_prod (by intros; positivity) fun i _ => ?_
    rw [← ofReal_natCast, ← ofReal_add,norm_real, Real.norm_eq_abs]
    simpa using abs_re_le_norm (w+i)

lemma reflectionBound : ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ,
    3/2 ≤ s.re → s.re ≤ 7/2 → 2 ≤ |s.im| →
    ‖(Gammaℝ s)⁻¹‖ ≤ K * Real.exp (π * (|s.im|/2)) := by
  have hc : ContinuousOn (fun x : ℝ => Gamma (x:ℂ)) (Icc (1/4) (5/4)) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.comp (f := fun y : ℝ => (y:ℂ)) _ continuous_ofReal.continuousAt
    apply continuousAt_Gamma
    intro m hm
    have e := congrArg re hm
    simp at e
    linarith [hx.1,Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨16*(|K|+1), by linarith [abs_nonneg K],?_⟩
  intro s hs hs' hi
  let w := s/2
  have hw : 3/4 ≤ w.re ∧ w.re ≤ 7/4 := by
    simp only [w,div_ofNat_re];constructor <;> linarith
  have hm : 1 ≤ |w.im| := by
    simp [w,abs_div];linarith
  have hr : 1 ≤ ‖1-w‖ := le_trans (by simpa using hm) (abs_im_le_norm _)
  have hw' : 1-w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hsin : sin (π*w) ≠ 0 := by
    rw [sin_ne_zero_iff]
    intro k hk
    have e := congrArg im hk
    simp [Real.pi_ne_zero] at e
    rw [e] at hm
    norm_num at hm
  have hGamma := Gamma_mul_Gamma_one_sub w
  have hw0 := Gamma_ne_zero_of_re_pos (show 0 < w.re by linarith [hw.1])
  have he : (Gamma w)⁻¹ = Gamma (1-w) * sin (π*w) / π := by
    rw [eq_div_iff (ofReal_ne_zero.mpr Real.pi_ne_zero)]
    apply mul_left_cancel₀ hw0
    rw [← mul_assoc,mul_inv_cancel₀ hw0,one_mul,← mul_assoc,hGamma,div_mul_cancel₀ _ hsin]
  have hgw : ‖Gamma (1-w)‖ ≤ |K|+1 := by
    have hpos : 0 < (1-w+1).re := by simp;linarith [hw.2]
    have hu := (Gmajor hpos).trans (hK _ (show (1-w+1).re ∈ Icc (1/4) (5/4) by
      simp;constructor <;> linarith [hw.1,hw.2]))
    rw [Gamma_add_one _ hw',norm_mul] at hu
    exact (le_mul_of_one_le_left (norm_nonneg _) hr).trans (hu.trans (by linarith [le_abs_self K]))
  have hS : ‖sin (π*w)‖ ≤ Real.exp (π * (|s.im|/2)) := by
    rw [Complex.sin, norm_div,norm_mul,norm_I,mul_one,norm_ofNat]
    apply (div_le_iff₀ (by norm_num)).mpr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_exp,norm_exp]
    have h : π * |w.im| = π * (|s.im|/2) := by simp [w,abs_div]
    rw [← h]
    simp
    have h1 := mul_le_mul_of_nonneg_left (neg_le_abs w.im) Real.pi_pos.le
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self w.im) Real.pi_pos.le
    rw [mul_neg] at h1
    linarith [Real.exp_le_exp.mpr h1,Real.exp_le_exp.mpr h2]
  have hinv : ‖(Gamma w)⁻¹‖ ≤ (|K|+1)*Real.exp (π * (|s.im|/2)) := by
    rw [he,norm_div,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans
      (mul_le_mul hgw hS (norm_nonneg _) (by positivity))
  have hpow : ‖((π:ℂ)^(-s/2))⁻¹‖ ≤ 16 := by
    rw [← cpow_neg,norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply le_trans (b := π^(2:ℝ))
    · exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by simp;linarith)
    · norm_cast
      nlinarith [Real.pi_lt_four,Real.pi_pos]
  rw [Gammaℝ_def,mul_inv,norm_mul,mul_assoc]
  exact mul_le_mul hpow hinv (norm_nonneg _) (by norm_num)

open MeasureTheory
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/01761f32210f09cd468ee18d45c80f76fa2d997a/proofs/Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.lean

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f83be37734dcff8d03287ec6eeb41c5339e0b69c/proofs/Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R2.H1.R1.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- Credit: @bigdegenenergy
-- The Mellin bounds are adapted from the companion proof for large-height zero counting.
-- We keep both endpoint integrals and allow a variable strip width.

section
open Complex HurwitzZeta

lemma stripBound (s : ℂ) (b : ℝ) (h₀ : 1-b ≤ s.re) (h₁ : s.re ≤ b) :
    ‖completedRiemannZeta₀ s‖ ≤ 2 * (completedRiemannZeta₀ b).re := by
  set f := (hurwitzEvenFEPair 0).f_modif
  have hK : ∀ y > 0, 0 ≤ cosKernel 0 y - 1 := fun y hy =>
    (hasSum_nat_cosKernel₀ 0 hy).nonneg fun n => by simp [Real.exp_nonneg]
  have hf : ∀ x > 0, f x = ‖f x‖ := by
    intro x hx
    rcases lt_trichotomy x 1 with h | rfl | h
    · have : f x = ↑((x ^ (1 / 2 : ℝ))⁻¹ * (cosKernel 0 (1 / x) - 1)) := by
        simp [f, WeakFEPair.f_modif, hurwitzEvenFEPair, hx, h, not_lt.2 h.le,
          evenKernel_functional_equation, Real.rpow_neg hx.le]; ring
      rw [this, Complex.norm_of_nonneg]
      exact mul_nonneg (by positivity) (hK _ (by positivity))
    · simp [f, WeakFEPair.f_modif]
    · rw [show f x = ↑(cosKernel 0 x - 1) by
        simp [f, WeakFEPair.f_modif, hurwitzEvenFEPair, h, not_lt.2 h.le,
          evenKernel_eq_cosKernel_of_zero], Complex.norm_of_nonneg (hK x hx)]
  have hI : ∀ z : ℂ, IntegrableOn (fun x : ℝ => ‖(x : ℂ) ^ (z / 2 - 1) • f x‖) (Ioi 0) :=
    fun z => ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin (z / 2)).1.norm
  have hE : ∀ r : ℝ, (completedRiemannZeta₀ r).re =
      (∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ ((r : ℂ) / 2 - 1) • f x‖) / 2 := by
    intro r
    have : mellin f (r / 2) = ↑(∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ ((r : ℂ) / 2 - 1) • f x‖) := by
      rw [mellin, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      rw [norm_smul, ofReal_mul, ← hf x hx, norm_cpow_eq_rpow_re_of_pos hx, smul_eq_mul]
      congr 1
      simp [ofReal_cpow hx.le]
    rw [show completedRiemannZeta₀ r = mellin f (r / 2) / 2 from rfl, this]
    simp
  have hb : ‖completedRiemannZeta₀ s‖ ≤
      (completedRiemannZeta₀ b).re + (completedRiemannZeta₀ ((1-b:ℝ):ℂ)).re := by
    rw [hE b,hE (1-b), ← add_div, ← integral_add (hI b) (hI ((1-b:ℝ):ℂ))]
    show ‖mellin f (s / 2) / 2‖ ≤ _
    rw [norm_div, Complex.norm_ofNat]
    gcongr
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hI s)
      ((hI b).add (hI ((1-b:ℝ):ℂ))) measurableSet_Ioi fun x (hx : 0 < x) => ?_)
    simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos hx, ← add_mul]
    gcongr
    rcases le_total x 1 with h | h
    · exact le_add_of_nonneg_of_le (by positivity)
        (Real.rpow_le_rpow_of_exponent_ge hx h (by simp; linarith))
    · exact le_add_of_le_of_nonneg
        (Real.rpow_le_rpow_of_exponent_le h (by simp; linarith)) (by positivity)
  rw [ofReal_sub,ofReal_one,completedRiemannZeta₀_one_sub] at hb
  linarith

end
def X (s : ℂ) := s * (s-1) * completedRiemannZeta₀ s + 1
def R (z : ℂ) := X (z-1/2) / X (z+3/2)

lemma diffX : Differentiable ℂ X := by
  have := differentiable_completedZeta₀
  unfold X
  fun_prop

lemma Xeq {s : ℂ} (h : 0 < s.re) (h' : s ≠ 1) :
    X s = s*(s-1)*Gammaℝ s*riemannZeta s := by
  have h0 : s ≠ 0 := by intro e; norm_num [e] at h
  have hg := Gammaℝ_ne_zero_of_re_pos h
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h')
  have h2 : s - 1 ≠ 0 := sub_ne_zero.mpr h'
  rw [riemannZeta_def_of_ne_zero h0,completedRiemannZeta_eq,X]
  field_simp
  ring

lemma Xne {s : ℂ} (h : 1 < s.re) : X s ≠ 0 := by
  have h0 : s ≠ 0 := by intro e; norm_num [e] at h
  have h1 : s ≠ 1 := by intro e; norm_num [e] at h
  have hp : 0 < s.re := by linarith
  rw [Xeq hp h1]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1))
    (Gammaℝ_ne_zero_of_re_pos hp)) (riemannZeta_ne_zero_of_one_le_re h.le)

lemma Xfe (s : ℂ) : X (1-s) = X s := by
  unfold X
  rw [completedRiemannZeta₀_one_sub]
  ring

lemma Xconj {s : ℂ} (h : 1 < s.re) : X (conj s) = conj (X s) := by
  have h1 : s ≠ 1 := by intro e; norm_num [e] at h
  have hp : 0 < s.re := by linarith
  have he : conj s ≠ 1 := by intro e; have := congrArg re e; simp at this; linarith
  rw [Xeq (by simpa using hp : 0 < (conj s).re) he,Xeq hp h1,
    riemannZeta_conj,OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.gamma_conj,map_mul,map_mul,map_mul,map_sub,map_one]

lemma Ron (t : ℝ) :
    R (t*I) = conj (X (3/2 + (t:ℂ)*I)) / X (3/2 + (t:ℂ)*I) := by
  rw [R, show (t:ℂ)*I-1/2 = 1-conj (3/2+(t:ℂ)*I) by norm_num [map_ofNat];ring, Xfe,Xconj (by norm_num)]
  rw [add_comm ((t:ℂ)*I)]

lemma zInv {s : ℂ} (h : 3/2 ≤ s.re) : ‖(riemannZeta s)⁻¹‖ ≤ 3 := by
  have hne := riemannZeta_ne_zero_of_one_le_re (s:=s) (by linarith)
  have e : - (log (riemannZeta s)).re ≤ Real.log 3 :=
    (neg_le_abs _).trans ((abs_re_le_norm _).trans (zLog h))
  have p := Real.exp_le_exp.mpr e
  rw [Real.exp_log (by norm_num : (0:ℝ) < 3),← neg_re,← norm_exp,exp_neg,exp_log hne] at p
  exact p

lemma large {s : ℂ} (h : 7/2 ≤ s.re) : ‖X (s-2) / X s‖ ≤ 360 := by
  have h1 : 3/2 ≤ (s-2).re := by simp;linarith
  have h0 : 1 < s.re := by linarith
  have hsmall : s-2 ≠ 0 := by intro e;norm_num [e] at h1
  have ha : s-2 ≠ 1 := by intro e;rw [e,one_re] at h1;norm_num at h1
  have hb : s ≠ 1 := by intro e;norm_num [e] at h0
  have hg := Gammaℝ_ne_zero_of_re_pos (s:=s-2) (by linarith)
  have hs0 : s ≠ 0 := by intro e;norm_num [e] at h0
  have hz := riemannZeta_ne_zero_of_one_le_re h0.le
  have he : X (s-2) / X s =
      2*(π:ℂ)*((s-2-1)/(s-1))*s⁻¹*riemannZeta (s-2)*(riemannZeta s)⁻¹ := by
    have eq := Gammaℝ_add_two hsmall
    rw [sub_add_cancel] at eq
    rw [Xeq (by linarith) ha,Xeq (by linarith) hb,eq]
    have := sub_ne_zero.mpr hb
    have := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  have u : 1 ≤ ‖s-1‖ := le_trans (by simp;linarith) (re_le_norm _)
  have v : 1 ≤ ‖s‖ := le_trans (by linarith) (re_le_norm _)
  have ha' : ‖(s-2-1)/(s-1)‖ ≤ 3 := by
    rw [norm_div,div_le_iff₀ (by linarith),show s-2-1 = s-1-2 by ring]
    exact (norm_sub_le _ _).trans (by rw [norm_ofNat];linarith)
  have hb' : ‖s⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ v
  rw [he,norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,norm_ofNat,norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have H := zInv (s:=s) (by linarith)
  apply le_trans (b := 2*4*3*1*3*3)
  · gcongr
    · exact Real.pi_lt_four.le
    · exact zBound h1
  · norm_num

lemma inStrip :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, 3/2 ≤ s.re → s.re ≤ 7/2 → 2 ≤ |s.im| →
      ‖X (s-2) / X s‖ ≤ B * Real.exp (π * (|s.im|/2)) := by
  obtain ⟨K,hK,hg⟩ := reflectionBound
  have hk : 0 ≤ K := by linarith
  let D := |2 * (completedRiemannZeta₀ 2).re|
  have hd : 0 ≤ D := abs_nonneg _
  refine ⟨(15*D+2)*K*3,by positivity,?_⟩
  intro s hs hs' hi
  have he : s ≠ 1 := by intro e;norm_num [e] at hs
  have e := stripBound (s-2) 2 (by simp;linarith) (by simp;linarith)
  have e' : ‖completedRiemannZeta₀ (s-2)‖ ≤ D := e.trans (by simpa [D] using le_abs_self (2 * (completedRiemannZeta₀ 2).re))
  have hu : 1 ≤ ‖s‖ := le_trans (by linarith) (re_le_norm s)
  have hv : 1/2 ≤ ‖s-1‖ := le_trans (by simp;linarith) (re_le_norm _)
  have ht : 0 < ‖s‖*‖s-1‖ := mul_pos (by linarith) (by linarith)
  have hn : ‖X (s-2)‖ ≤ (15*D+2) * (‖s‖*‖s-1‖) := by
    have h1 : ‖s-2‖ ≤ 3 * ‖s‖ := (norm_sub_le s 2).trans (by rw [norm_ofNat];linarith)
    have h2 : ‖s-2-1‖ ≤ 5 * ‖s-1‖ := by
      rw [show s-2-1=s-1-2 by ring]
      exact (norm_sub_le _ _).trans (by rw [norm_ofNat];linarith)
    unfold X
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_one]
    have h₃ := mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) e'
      (norm_nonneg _) (by positivity)
    nlinarith [mul_le_mul hu hv (by norm_num) (norm_nonneg _)]
  rw [norm_div, Xeq (s:=s) (by linarith) he,norm_mul,norm_mul,norm_mul,div_mul_eq_div_div,
    div_mul_eq_div_div,div_eq_mul_inv _ ‖Gammaℝ s‖,div_eq_mul_inv _ ‖riemannZeta s‖, ← norm_inv,← norm_inv]
  have qa := (div_le_iff₀ ht).mpr hn
  apply le_trans (mul_le_mul (mul_le_mul qa (hg s hs hs' hi)
    (norm_nonneg _) (by positivity)) (zInv hs) (norm_nonneg _) (by positivity))
  exact le_of_eq (by ring)


lemma Rgood : Good R := by
  have hd : ∀ z : ℂ, 0 ≤ z.re → DifferentiableAt ℂ R z := by
    intro z hz
    apply DifferentiableAt.div
    · exact diffX.differentiableAt.comp z ((hasDerivAt_id' z).sub_const _).differentiableAt
    · exact diffX.differentiableAt.comp z ((hasDerivAt_id' z).add_const _).differentiableAt
    · exact Xne (by simp;linarith)
  have he (w : ℂ) : R w = X (w+3/2-2) / X (w+3/2) := by unfold R;ring_nf
  refine ⟨hd,fun z hz => ?_⟩
  apply PhragmenLindelof.right_half_plane_of_bounded_on_real (rightDC hd) _ _ _ hz
  · obtain ⟨B,hB,h⟩ := inStrip
    refine ⟨1,by norm_num,π,Asymptotics.IsBigO.of_bound (B+360) ?_⟩
    have ha : ∀ᶠ w : ℂ in cobounded ℂ, 5 ≤ ‖w‖ :=
      tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [ha.filter_mono inf_le_left, eventually_inf_principal.mpr
      (Eventually.of_forall (fun z : ℂ => fun h : 0 < z.re => h))] with w hw hw'
    rw [he,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.rpow_one]
    by_cases ht : 2 ≤ w.re
    · refine (large (s:=w+3/2) (by simp;linarith)).trans ?_
      have hy : 1 ≤ Real.exp (π * ‖w‖) := Real.one_le_exp (by positivity)
      nlinarith
    have h1 : 2 ≤ |(w+3/2).im| := by
      have hc : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im _
      rw [abs_of_pos hw'] at hc
      simp;linarith
    refine (h (w+3/2) (by simp;linarith) (by simp;linarith) h1).trans ?_
    refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    simp
    linarith [abs_im_le_norm w, norm_nonneg w]
  · refine ⟨360,?_⟩
    change ∀ᶠ x : ℝ in atTop, ‖R ↑x‖ ≤ 360
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    rw [he]
    exact large (by simp;linarith)
  · intro t
    rw [Ron,norm_div,norm_conj]
    rw [div_self (norm_ne_zero_iff.mpr (Xne (by norm_num)))]

lemma node_zero {t : ℝ} (ht : riemannZeta (1/2+(t:ℂ)*I) = 0) :
    R (node t) = 0 := by
  rw [R, node,show (1+(t:ℂ)*I)-1/2 = 1/2+(t:ℂ)*I by ring]
  have he : 1/2+(t:ℂ)*I ≠ 1 := by intro e;have := congrArg re e; norm_num at this
  rw [Xeq (by norm_num) he,ht,mul_zero,zero_div]

open Finset
/-- Sharpen the cone in the parent using the limiting phase error. -/
lemma gammaAngle {z : ℂ} (hz : 0 < z.re) (h : 0 ≤ z.im) :
    (log (exp (-(z*log z-z-log z/2)) * Gamma z)).im ≤ π/4 := by
  have l := (tendsto_const_nhds (x := exp (-(z*log z-z-log z/2)))).mul
    (GammaSeq_tendsto_Gamma z)
  have hc := continuousAt_clog (mem_slitPlane_iff.mpr (.inl (OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.gamma_cone hz h)))
  apply le_of_tendsto ((continuous_im.tendsto _).comp (hc.tendsto.comp l))
  have p : z.arg < Real.pi/2 := arg_lt_pi_div_two_iff.mpr (.inl hz)
  have ev := (OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.logTail hz).eventually
    (Ioo_mem_nhds (by linarith : z.arg/2-π/4 < 0)
      (by linarith : (0:ℝ) < π/4-z.arg/2))
  filter_upwards [ev, eventually_gt_atTop 0] with n he hn
  simp only [Function.comp_apply, OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.phaseExp hz hn]
  obtain ⟨lo,hi⟩ := OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.sum_phase hz h n
  simp only [sub_im] at lo hi he
  rw [log_exp]
  all_goals
    simp only [sub_im,add_im,neg_im,div_ofNat_im,log_im,im_ofReal_mul,ofReal_im,im_sum]
    linarith [he.1,he.2,Real.pi_pos]

def V (s : ℂ) :=
  let z := s/2
  z*log z-z-log z/2-(Real.log π:ℂ)*z

lemma gammaRAngle {s : ℂ} (hs : 0 < s.re) (hi : 0 ≤ s.im) :
    (log (exp (-V s) * Gammaℝ s)).im ≤ π/4 := by
  rw [Gammaℝ_def,cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne'),
    ← ofReal_log Real.pi_pos.le, ← mul_assoc, ← exp_add]
  have e : -V s + (Real.log π:ℂ)*(-s/2) =
      -((s/2)*log (s/2)-s/2-log (s/2)/2) := by unfold V;ring
  rw [e]
  exact gammaAngle (by simpa using half_pos hs) (by simpa using div_nonneg hi (by norm_num : (0:ℝ) ≤ 2))

def Q (s : ℂ) := log s + log (s-1) + V s +
  log (exp (-V s)*Gammaℝ s) + log (riemannZeta s)
def theta (t : ℝ) := (Q (3/2 + t*I)).im

lemma neNat {s : ℂ} (hs : 0 < s.re) (m : ℕ) : s ≠ -m := by
  intro e
  rw [e] at hs
  simp at hs
  linarith [Nat.cast_nonneg (α := ℝ) m]

lemma slitZ {s : ℂ} (h : 3/2 ≤ s.re) : riemannZeta s ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  have he := riemannZeta_ne_zero_of_one_le_re (s:=s) (by linarith)
  have ha : |(riemannZeta s).arg| < π/2 := by
    rw [← log_im]
    exact ((abs_im_le_norm _).trans (zLog h)).trans_lt
      (by linarith [Real.log_three_lt_d9,Real.pi_gt_three])
  exact (abs_arg_lt_pi_div_two_iff.mp ha).resolve_right he

lemma qDiff {s : ℂ} (hs : 3/2 ≤ s.re) (hi : 0 ≤ s.im) : DifferentiableAt ℂ Q s := by
  have h0 : 0 < s.re := by linarith
  have h1 : s ≠ 1 := by intro e;norm_num [e] at hs
  have h2 : 0 < (s/2).re := by simp;linarith
  have sg : exp (-V s)*Gammaℝ s ∈ slitPlane :=
    mem_slitPlane_iff.mpr (.inl (OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.phaseFactor h0 hi))
  have ds := (hasDerivAt_id' s).differentiableAt
  have dh := ds.div_const 2
  have hv : DifferentiableAt ℂ V s := by
    have dl := dh.clog (mem_slitPlane_iff.mpr (.inl h2))
    exact (((dh.mul dl).sub dh).sub (dl.div_const 2)).sub (dh.const_mul _)
  have dg : DifferentiableAt ℂ Gammaℝ s := by
    have hd := (differentiableAt_Gamma _ (neNat h2)).comp s dh
    unfold Gammaℝ
    exact ((ds.neg.div_const 2).const_cpow (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).mul hd
  exact ((((ds.clog (mem_slitPlane_iff.mpr (.inl h0))).add
    ((ds.sub_const 1).clog (mem_slitPlane_iff.mpr (.inl (by simp;linarith))))).add hv).add
    ((hv.neg.cexp.mul dg).clog sg)).add ((differentiableAt_riemannZeta h1).clog (slitZ hs))

lemma thetaDiff (t : ℝ) (ht : 0 ≤ t) : DifferentiableAt ℝ theta t := by
  have h := qDiff (s:=3/2+(t:ℂ)*I) (by norm_num) (by simpa)
  have he := h.hasDerivAt.comp (t:ℂ) (((hasDerivAt_id' (t:ℂ)).mul_const I).const_add (3/2))
  exact (OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.imDeriv he).differentiableAt

lemma thetaExp (t : ℝ) :
    pexp (theta t) = conj (X (3/2 + (t:ℂ)*I)) / X (3/2 + (t:ℂ)*I) := by
  let s := 3/2 + (t:ℂ)*I
  have h0 : 0 < s.re := by norm_num [s]
  have h1 : 1 < s.re := by norm_num [s]
  have h2 : s ≠ 1 := by intro e; simp [e] at h1
  have h3 : s ≠ 0 := by intro e; simp [e] at h0
  have e : exp (Q s) = X s := by
    rw [Q,exp_add,exp_add,exp_add,exp_add,exp_log h3,exp_log (sub_ne_zero.mpr h2),
      exp_log (mul_ne_zero (exp_ne_zero _) (Gammaℝ_ne_zero_of_re_pos h0)),
      exp_log (riemannZeta_ne_zero_of_one_le_re h1.le), Xeq h0 h2,
      ← mul_assoc, mul_assoc (s*(s-1)),← exp_add, add_neg_cancel, exp_zero, mul_one]
  have he : ((Q s).im:ℂ)*(-2*I) = conj (Q s) - Q s := by
    apply Complex.ext <;> simp; ring
  change exp (↑(Q s).im * (-2*I)) = conj (X s) / X s
  rw [he,exp_sub,exp_conj,e]

lemma thetaZero : theta 0 = 0 := by
  let s : ℂ := 3/2
  have log0 (w : ℂ) (hr : 0 < w.re) (h : conj w = w) : (log w).im = 0 := by
    have e := congrArg im h
    simp only [conj_im] at e
    rw [log_im,← arg_ofReal_of_nonneg hr.le]
    have h' : (w.re:ℂ) = w := by apply Complex.ext <;> simp; linarith
    rw [h']
  have hs : conj s = s := by norm_num [s,map_ofNat]
  have hz : 0 < (riemannZeta s).re :=
    (mem_slitPlane_iff.mp (slitZ (s:=s) (by norm_num [s]))).resolve_right (by
      have h := riemannZeta_conj s
      rw [hs] at h
      have e := congrArg im h
      simp only [conj_im] at e
      intro ne;exact ne (by linarith))
  have hv : (V s).im = 0 := by
    have he := log0 (s/2) (by norm_num [s]) (by simp [map_ofNat,hs])
    simp [V,he,s] at *
  have hvc : conj (V s) = V s := by apply Complex.ext <;> simp [hv]
  have hf : 0 < (exp (-V s)*Gammaℝ s).re := OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.phaseFactor (by norm_num [s]) (by norm_num [s])
  have hg := log0 _ hf (by rw [map_mul,← exp_conj,map_neg,hvc,← OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.gamma_conj,hs])
  have hu := log0 _ hz (by rw [← riemannZeta_conj,hs])
  unfold theta
  rw [ofReal_zero,zero_mul,add_zero]
  change (Q s).im = 0
  rw [Q,add_im,add_im,add_im,add_im,hv,hu,hg,log0 s (by norm_num [s]) hs,
      log0 (s-1) (by norm_num [s]) (by rw [map_sub,hs,map_one])]
  norm_num

lemma thetaUpper {t : ℝ} (h : 20 ≤ t) :
    theta t ≤ t/2 * (Real.log (t/(2*π)) - 1) + 5.45 := by
  let s := 3/2+(t:ℂ)*I
  let z := s/2
  have ht : 0 < t := by linarith
  have hs : s.re = 3/2 := by simp [s]
  have hsi : 0 ≤ s.im := by simpa [s] using ht.le
  have hz : z.re = 3/4 := by simp [z,hs];ring
  have hi : z.im = t/2 := by simp [z,s]
  have hz0 : 0 < ‖z‖ := by linarith [re_le_norm z]
  have hr : ‖z‖ ≤ t/2 + 0.03 := by
    have hh : ‖z‖^2 = z.re^2+z.im^2 := by rw [← normSq_eq_norm_sq, normSq_apply];ring
    rw [hz,hi] at hh
    nlinarith
  have hl : Real.log ‖z‖ ≤ Real.log (t/2) + 0.06 / t := by
    have v := Real.log_le_sub_one_of_pos (show 0 < ‖z‖/(t/2) by positivity)
    rw [Real.log_div hz0.ne' (by positivity)] at v
    have w : ‖z‖ / (t/2) ≤ 1 + 0.06/t := by
      field_simp
      linarith
    linarith
  have hp : (log z).im ≤ π/2 := by
    rw [log_im]
    exact (arg_lt_pi_div_two_iff.mpr (.inl (by linarith))).le
  have hm : (V s).im ≤ t/2 * (Real.log (t/(2*π)) - 1) + π/8 + 0.03 := by
    change (z * log z - z - log z / 2 - (Real.log π:ℂ)*z).im ≤ _
    rw [sub_im,sub_im,sub_im,mul_im,im_ofReal_mul,hz,hi,div_ofNat_im,log_re,
      show t/(2*π) = (t/2)/π by ring,Real.log_div (by positivity) Real.pi_pos.ne']
    have hv := mul_le_mul_of_nonneg_left hl ht.le
    rw [mul_add, mul_div_cancel₀ _ ht.ne'] at hv
    linarith
  have h₁ : (log s).im < π/2 := by
    rw [log_im];exact arg_lt_pi_div_two_iff.mpr (.inl (by linarith))
  have h₂ : (log (s-1)).im < π/2 := by
    rw [log_im];exact arg_lt_pi_div_two_iff.mpr (.inl (by simp [hs];norm_num))
  have h₃ := gammaRAngle (s:=s) (by linarith) hsi
  have h₄ := (im_le_norm _).trans (zLog (s:=s) hs.ge)
  change (Q s).im ≤ _
  rw [Q,add_im,add_im,add_im,add_im]
  linarith [Real.log_three_lt_d9,Real.pi_lt_d4]


/- The test height is U = T + M/2. We use A · 2^p as a reference
point for the tangent bound on log. B/100 bounds the phase per pair
from below. All denominators in the finite test have been cleared. -/
def J (p : ℕ) := p + 2
def M (p : ℕ) := if p ≤ 2 then 5 else 20
def B (p : ℕ) := if p ≤ 2 then 269 else 302
def A (d p : ℕ) := if p ≤ 2 then (if d = 7 then 6 else 4) else 1
def L (d p : ℕ) := if p ≤ 2 then (if d = 7 then 1793 else 1388) else 0
def H (d p : ℕ) := 15*(d+1)*2^p + M p * J p
def D (d p : ℕ) := 2 * J p * 628 * A d p * 2^p

set_option maxHeartbeats 1000000 in
lemma checked : ∀ d : Fin 4, ∀ p : Fin 42,
    let k := d.val+4
    let j := J p
    let u := H k p
    let v := D k p
    let b := B p
    (if p.val ≤ 2 then 40 else 100) * j ≤ u ∧
    u*((L k p + 694*p.val)*v+100000*u) + 21800*j*v + 40*j*b*v <
      (2000*u + 40*j*(k * 2^p.val)*b)*v := by
  decide +kernel


def U (d p : ℕ) : ℝ := (H d p:ℝ) / (2*J p)

lemma jPos (p : ℕ) : 0 < (J p:ℝ) := by unfold J; positivity
lemma aPos (d p : ℕ) : 0 < (A d p:ℝ) := by
  unfold A;split_ifs <;> norm_num

lemma heights {d p : ℕ} (hd : 4 ≤ d) (hd' : d ≤ 7) (hp : p ≤ 41) :
    (if p ≤ 2 then 20 else 50 : ℝ) ≤ U d p ∧
    U d p / 2 * (((L d p:ℝ) + 694*p)/1000 +
       100 * (H d p:ℝ) / (D d p:ℝ) - 2) + 5.45 + (B p:ℝ)/100 <
       ((d:ℝ)*2^p)*(B p:ℝ)/100 := by
  have h := checked ⟨d-4,by omega⟩ ⟨p,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel hd] at h
  have hj := jPos p
  have hv : 0 < (D d p:ℝ) := by
    have := aPos d p
    unfold D
    push_cast
    positivity
  unfold U
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have h₀ := h.1
    split_ifs at * <;>
      norm_cast <;> omega
  · have h' : (H d p:ℝ)*(((L d p:ℝ) + 694*p)*D d p+100000*H d p) +
        21800*J p*D d p + 40*J p*B p*D d p <
        (2000*H d p + 40*J p*((d:ℝ) * 2^p)*B p)*D d p := by exact_mod_cast h.2
    field_simp
    linarith

lemma logSplit (d p : ℕ) :
    Real.log ((A d p:ℝ)*2^p) ≤ ((L d p:ℝ)+694*p)/1000 := by
  have ha := aPos d p
  rw [Real.log_mul ha.ne' (by positivity),Real.log_pow]
  have h : Real.log (A d p:ℝ) ≤ (L d p:ℝ)/1000 := by
    unfold A L
    split_ifs <;> norm_num
    · rw [show (6:ℝ)=2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
    · rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_lt_d9]
  have he := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) p)
  linarith [Nat.cast_nonneg (α:=ℝ) p]

lemma logUpper (d p : ℕ) (hu : 0 < U d p) :
    Real.log (U d p / (2*π)) ≤ ((L d p:ℝ)+694*p)/1000 +
      100 * (H d p:ℝ) / (D d p:ℝ) - 1 := by
  let a := (A d p:ℝ)*2^p
  have ha : 0 < a := mul_pos (aPos _ _) (by positivity)
  have hb := Real.log_le_sub_one_of_pos (show 0 < (U d p / (2*π)) / a by positivity)
  rw [Real.log_div (by positivity) ha.ne'] at hb
  have hc : U d p / (2*π) / a ≤ 100 * (H d p:ℝ)/(D d p:ℝ) := by
    have he : (D d p:ℝ) = 2 * (J p:ℝ)*628*a := by unfold D a;push_cast;ring
    rw [he]
    have hj := jPos p
    unfold U
    field_simp
    nlinarith [Real.pi_gt_d4, Nat.cast_nonneg (α:=ℝ) (H d p)]
  have hl : Real.log a ≤ _ := logSplit d p
  linarith

lemma arcLower {x : ℝ} (hx : 0 < x) : π/2 - 1/x ≤ Real.arctan x := by
  have e := Real.arctan_inv_of_pos hx
  have h : Real.arctan x⁻¹ ≤ x⁻¹ := by
    have h' := Real.le_tan (Real.arctan_nonneg.mpr (inv_pos.mpr hx).le)
      (Real.arctan_lt_pi_div_two _)
    rwa [Real.tan_arctan] at h'
  rw [one_div]
  linarith

lemma arcWeight {d p : ℕ} (hu : (if p ≤ 2 then 20 else 50:ℝ) ≤ U d p)
    {t : ℝ} (ht : 0 < t) (ht' : 2*((p:ℝ)+2)*t ≤ 15*((d:ℝ)+1)*2^p) :
    (B p:ℝ)/100 ≤ Real.arctan (U d p-t) + Real.arctan (U d p+t) := by
  have ha : (M p:ℝ)/2 ≤ U d p-t := by
    rw [le_sub_iff_add_le,U,le_div_iff₀ (mul_pos (by norm_num) (jPos _))]
    unfold H J
    push_cast
    linarith
  have hb := le_add_of_nonneg_right (a:=U d p) ht.le
  unfold M at ha
  unfold B
  by_cases h : p ≤ 2
  · rw [if_pos h] at hu ha ⊢
    push_cast at ha ⊢
    have e₁ := one_div_le_one_div_of_le (by norm_num) ha
    have e₂ := one_div_le_one_div_of_le (by norm_num) (hu.trans hb)
    linarith [Real.pi_gt_d4,arcLower (show 0 < U d p-t by linarith),
      arcLower (show 0 < U d p+t by linarith)]
  · rw [if_neg h] at hu ha ⊢
    push_cast at ha ⊢
    have e₁ := one_div_le_one_div_of_le (by norm_num) ha
    have e₂ := one_div_le_one_div_of_le (by norm_num) (hu.trans hb)
    linarith [Real.pi_gt_d4,arcLower (show 0 < U d p-t by linarith),
      arcLower (show 0 < U d p+t by linarith)]



theorem result :
  ∀ d p : ℕ, 4 ≤ d → d ≤ 7 → d * 2^p ≤ 12363153437138 →
    ∀ S : Finset ℝ, (∀ t ∈ S, 0 < t ∧
      2 * ((p:ℝ)+2) * t ≤ 15 * ((d:ℝ)+1) * 2^p ∧
      riemannZeta (1/2 + (t:ℂ)*Complex.I) = 0) → S.card + 2 ≤ d * 2^p := by
  intro d p hd hd' h S hS
  have hp : p ≤ 41 := by
    by_contra! hh
    have hv : 4 * 2^42 ≤ d * 2^p := Nat.mul_le_mul hd (Nat.pow_le_pow_right (by decide) hh)
    omega
  obtain ⟨hu,hw⟩ := heights hd hd' hp
  have hu' : 20 ≤ U d p := by split at hu <;> linarith
  have hz (t : ℝ) (ht : t ∈ S) : 0 < t ∧ R (node t) = 0 ∧ R (node (-t)) = 0 := by
    obtain ⟨ht0,_,hz⟩ := hS t ht
    refine ⟨ht0,node_zero hz,node_zero ?_⟩
    rw [show (1/2+ ((-t:ℝ):ℂ)*I) = conj (1/2+(t:ℂ)*I) by norm_num [map_ofNat],
      riemannZeta_conj,hz,map_zero]
  have ha := pairSum Rgood S hz thetaDiff (fun x _ => (Ron x).trans (thetaExp x).symm)
    thetaZero (show 0 ≤ U d p by linarith)
  have hb : (S.card:ℝ) * ((B p:ℝ)/100) ≤ theta (U d p) := by
    refine le_trans ?_ ha
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=S) fun t ht => arcWeight hu (hS t ht).1 (hS t ht).2.1)
  have hc := hb.trans (thetaUpper hu')
  have hl := logUpper d p (by linarith)
  have hc' := mul_le_mul_of_nonneg_left hl (show 0 ≤ U d p/2 by linarith)
  by_contra! hbad
  have hn : d * 2^p ≤ S.card + 1 := by omega
  have he : (d:ℝ) * 2^p ≤ (S.card:ℝ)+1 := by exact_mod_cast hn
  have hf := mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ (B p:ℝ)/100 by positivity)
  linarith

end CountLine

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  exact CountLine.result
