import OMAStatements.S_mo_50804_c2

open UpperHalfPlane

namespace OMA.P_mo_50804_c2

open OMA.S_mo_50804_c2

section discpart
open Metric Set
lemma mobN (z : ℂ) (hz : ‖z‖ < 1) : ‖1 + 4 * z‖ < ‖4 + z‖ := by
  have h1 : ‖z‖^2 < 1 := by nlinarith [norm_nonneg z]
  rw [Complex.sq_norm, Complex.normSq_apply] at h1
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
  simp
  nlinarith

lemma mobE (z : ℂ) (hz : ‖z‖ = 1) : ‖1 + 4 * z‖ = ‖4 + z‖ := by
  have h1 : ‖z‖^2 = 1 := by simp [hz]
  rw [Complex.sq_norm, Complex.normSq_apply] at h1
  have : ‖1 + 4 * z‖^2 = ‖4 + z‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

lemma ne4 (z : ℂ) (hz : ‖z‖ < 1) : 4 + z ≠ 0 := by
  intro h
  have := mobN z hz
  rw [h, norm_zero] at this
  exact absurd this (not_lt.2 (norm_nonneg _))

lemma exlog (r : ℝ) (hr : 0 < r) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 r))
    (h0 : ∀ q ∈ ball (0:ℂ) r, g q ≠ 0) :
    ∃ φ : ℂ → ℂ, φ 0 = Complex.log (g 0) ∧ (∀ q ∈ ball (0:ℂ) r, HasDerivAt φ (deriv g q / g q) q) ∧
      ∀ q ∈ ball (0:ℂ) r, Complex.exp (φ q) = g q := by
  have hd : DifferentiableOn ℂ (fun q => deriv g q / g q) (ball 0 r) :=
    (hg.deriv isOpen_ball).div hg h0
  obtain ⟨φ, h2, h1⟩ := hd.isExactOn_ball.with_val_at 0 (Complex.log (g 0))
  have m0 : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  refine ⟨φ, by simpa using h2, by simpa using h1, ?_⟩
  have key : ∀ q ∈ ball (0:ℂ) r, HasDerivAt (fun q => g q * Complex.exp (-φ q)) 0 q := by
    intro q hq
    have a := ((hg q hq).differentiableAt (isOpen_ball.mem_nhds hq)).hasDerivAt
    have b := (h1 q hq).neg.cexp
    refine (a.mul b).congr_deriv ?_
    have := h0 q hq
    simp only [Pi.neg_apply]
    field_simp
    ring
  intro q hq
  have := (convex_ball (0:ℂ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
    (f := fun q => g q * Complex.exp (-φ q))
    (fun x hx => (key x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [fderivWithin_of_isOpen isOpen_ball hx]
      have := (key x hx).hasFDerivAt.fderiv
      rw [this]; ext; simp) hq m0
  rw [h2] at this
  rw [Complex.exp_neg, Complex.exp_neg, Complex.exp_log (h0 0 m0), mul_inv_cancel₀ (h0 0 m0)] at this
  have e := Complex.exp_ne_zero (φ q)
  field_simp at this
  exact this.symm

lemma bound_r (r : ℝ) (hr : 0 < r) (p : ℂ → ℂ) (hp : DifferentiableOn ℂ p (ball 0 r))
    (hlt : ∀ q ∈ ball (0:ℂ) r, ‖p q‖ < 1) (h0 : p 0 = 0) (h1 : HasDerivAt p 4 0)
    (hne : ∀ q ∈ ball (0:ℂ) r, 1 + 4 * p q ≠ 0) : 15 * r ≤ 4 * Real.log 2 := by
  have m0 : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  have n4 := fun q hq => ne4 _ (hlt q hq)
  have hψ : DifferentiableOn ℂ (fun q => (1 + 4 * p q) / (4 + p q)) (ball 0 r) :=
    ((hp.const_mul 4).const_add 1).div (hp.const_add 4) n4
  obtain ⟨φ, p1, p2, p3⟩ := exlog r hr _ hψ (fun q hq => div_ne_zero (hne q hq) (n4 q hq))
  set c : ℝ := 2 * Real.log 2 with hc
  have cpos : 0 < c := by have := Real.log_pos one_lt_two; positivity
  have p10 : φ 0 = -(c:ℂ) := by
    rw [p1, h0]
    have : ((1 + 4 * 0) / (4 + 0) : ℂ) = ((1/4 : ℝ) : ℂ) := by norm_num
    rw [this, ← Complex.ofReal_log (by norm_num), ← Complex.ofReal_neg]
    congr 1
    rw [one_div, Real.log_inv, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num [hc]
  have re : ∀ q ∈ ball (0:ℂ) r, (φ q).re < 0 := by
    intro q hq
    have h := congrArg norm (p3 q hq)
    rw [Complex.norm_exp, norm_div] at h
    have : ‖1 + 4 * p q‖ / ‖4 + p q‖ < 1 := by
      rw [div_lt_one (norm_pos_iff.2 (n4 q hq))]; exact mobN _ (hlt q hq)
    rw [← h] at this
    simpa using this
  have d0 : HasDerivAt φ 15 0 := by
    convert p2 0 m0 using 1
    have := (((h1.const_mul 4).const_add 1).div (h1.const_add 4) (by rw [h0]; norm_num)).deriv
    simp only [Pi.div_def] at this
    rw [this, h0]; norm_num
  have ne : ∀ q ∈ ball (0:ℂ) r, φ q - c ≠ 0 := by
    intro q hq h
    have := congrArg Complex.re h
    simp at this
    linarith [re q hq]
  have hφ : DifferentiableOn ℂ φ (ball 0 r) := fun q hq => (p2 q hq).differentiableAt.differentiableWithinAt
  have hω : DifferentiableOn ℂ (fun q => (φ q + c) / (φ q - c)) (ball 0 r) :=
    (hφ.add_const _).div (hφ.sub_const _) ne
  have hm : MapsTo (fun q => (φ q + c) / (φ q - c)) (ball 0 r) (ball ((φ 0 + c) / (φ 0 - c)) 1) := by
    intro q hq
    simp only [p10, neg_add_cancel, zero_div, mem_ball_zero_iff, norm_div]
    rw [div_lt_one (norm_pos_iff.2 (ne q hq))]
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp
    nlinarith [re q hq]
  have hb := Complex.norm_deriv_le_div_of_mapsTo_ball hω (hm.mono_right ball_subset_closedBall) hr
  have := ((d0.add_const (c:ℂ)).div (d0.sub_const (c:ℂ)) (ne 0 m0)).deriv
  simp only [Pi.div_def] at this
  rw [this, p10] at hb
  have e : ((15 * (-(c:ℂ) - c) - (-(c:ℂ) + c) * 15) / (-(c:ℂ) - c)^2) = ((-(15 / (2 * c)) : ℝ) : ℂ) := by
    have : (c:ℂ) ≠ 0 := by exact_mod_cast cpos.ne'
    push_cast
    rw [show -(c:ℂ) - c = -(2 * c) by ring]
    field_simp
    ring
  rw [e, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hr] at hb
  linarith

theorem disc (p : ℂ → ℂ) (hp : DifferentiableOn ℂ p (ball 0 1)) (h0 : p 0 = 0) (h1 : HasDerivAt p 4 0)
    (hne : ∀ q ∈ ball (0:ℂ) 1, 1 + 4 * p q ≠ 0)
    (heq : ∀ q ∈ ball (0:ℂ) 1, p (q^5) * (4 + p (q^5))^5 * (1 + 4 * p q) =
      p q ^ 5 * (4 + p q) * (1 + 4 * p (q^5))^5) : False := by
  have ex : ∃ q ∈ closedBall (0:ℂ) (3/10), 1 ≤ ‖p q‖ := by
    by_contra hc
    push Not at hc
    have hb := Complex.norm_deriv_le_div_of_mapsTo_ball (f := p) (c := 0) (R₁ := 3/10) (R₂ := 1)
      (hp.mono (ball_subset_ball (by norm_num)))
      (fun q hq => by rw [h0]; simpa using (hc q (ball_subset_closedBall hq)).le) (by norm_num)
    rw [h1.deriv] at hb
    norm_num at hb
  have hcont : ContinuousOn p (closedBall (0:ℂ) (3/10)) :=
    hp.continuousOn.mono (closedBall_subset_ball (by norm_num))
  have hK : IsCompact (closedBall (0:ℂ) (3/10) ∩ (fun q => ‖p q‖) ⁻¹' (Ici 1)) :=
    (isCompact_closedBall _ _).of_isClosed_subset
      (hcont.norm.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici) inter_subset_left
  obtain ⟨q0, ⟨m1, m2⟩, hmin⟩ := hK.exists_isMinOn (f := fun q => ‖q‖)
    (by obtain ⟨q, a, b⟩ := ex; exact ⟨q, a, b⟩) continuous_norm.continuousOn
  have m2' : 1 ≤ ‖p q0‖ := m2
  have hr3 : ‖q0‖ ≤ 3/10 := by simpa using m1
  have hr : 0 < ‖q0‖ := by
    rw [norm_pos_iff]; rintro rfl; rw [h0] at m2'; norm_num at m2'
  set r := ‖q0‖ with hrdef
  have hlt : ∀ q ∈ ball (0:ℂ) r, ‖p q‖ < 1 := by
    intro q hq
    by_contra hc
    push Not at hc
    have hq' : ‖q‖ < r := by simpa using hq
    have : r ≤ ‖q‖ := hmin (a := q) ⟨by simp; linarith, hc⟩
    linarith
  have hsub : ball (0:ℂ) r ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have hp0 : ‖p q0‖ = 1 := by
    apply le_antisymm _ m2'
    have hcl : q0 ∈ closure (ball (0:ℂ) r) := by
      rw [closure_ball _ hr.ne']; simp [hrdef]
    have hca : ContinuousWithinAt (fun q => ‖p q‖) (ball (0:ℂ) r) q0 :=
      ((hcont q0 m1).mono (fun q hq => by
        have : ‖q‖ < r := by simpa using hq
        simp; linarith)).norm
    exact (closure_minimal (s := (fun q => ‖p q‖) '' ball (0:ℂ) r) (t := Iic 1)
      (by rintro _ ⟨q, hq, rfl⟩; exact (hlt q hq).le) isClosed_Iic) (hca.mem_closure_image hcl)
  have hrb := bound_r r hr p (hp.mono hsub) hlt h0 h1 (fun q hq => hne q (hsub hq))
  have hr2 : r ≤ 0.18485 := by have := Real.log_two_lt_d9; linarith
  have q0m : q0 ∈ ball (0:ℂ) 1 := by simp; linarith
  set w := q0^5 with hw
  have hwn : ‖w‖ = r^5 := by rw [hw, norm_pow]
  have hr4 : r^4 ≤ 0.0011676 := (pow_le_pow_left₀ hr.le hr2 4).trans (by norm_num)
  have hr3' : r^3 ≤ 0.0063164 := (pow_le_pow_left₀ hr.le hr2 3).trans (by norm_num)
  have hr5 : r^5 ≤ 0.00021583 := (pow_le_pow_left₀ hr.le hr2 5).trans (by norm_num)
  have hwr : w ∈ ball (0:ℂ) r := by
    rw [mem_ball_zero_iff, hwn]; nlinarith
  -- Schwarz for p / q - 4
  have hg : DifferentiableOn ℂ (dslope p 0) (ball 0 r) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 hr)).2 (hp.mono hsub)
  have g0 : dslope p 0 0 = 4 := by rw [dslope_same, h1.deriv]
  have gb : ∀ q ∈ ball (0:ℂ) r, ‖dslope p 0 q‖ ≤ 1 / r := fun q hq =>
    Complex.norm_dslope_le_div_of_mapsTo_ball (hp.mono hsub)
      (fun x hx => by rw [h0]; simpa using (hlt x hx).le) hq
  have gd : ‖dslope p 0 w - 4‖ ≤ (1/r + 5) / r * ‖w‖ := by
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 1/r + 5) hg (fun q hq => by
      rw [mem_closedBall, dist_eq_norm, g0]
      have := norm_sub_le (dslope p 0 q) 4
      have := gb q hq
      norm_num at *
      linarith) hwr
    rwa [g0, dist_eq_norm, dist_zero_right] at this
  have gd2 : ‖dslope p 0 w - 4‖ ≤ 0.0122 := by
    refine gd.trans ?_
    rw [hwn]
    have : (1/r + 5) / r * r^5 = r^3 + 5 * r^4 := by field_simp
    rw [this]; linarith
  have gd3 : ‖dslope p 0 w‖ ≤ 4.0122 := by
    have := norm_add_le (dslope p 0 w - 4) 4
    rw [sub_add_cancel] at this
    norm_num at *
    linarith
  have pw : p w = w * dslope p 0 w := by
    have := sub_smul_dslope p 0 w
    simp [h0] at this
    exact this.symm
  have pwn : ‖p w‖ ≤ 0.000866 := by
    rw [pw, norm_mul, hwn]
    calc r^5 * ‖dslope p 0 w‖ ≤ 0.00021583 * 4.0122 := by gcongr
      _ ≤ _ := by norm_num
  have H := congrArg norm (heq q0 q0m)
  simp only [norm_mul, norm_pow, hp0, mobE _ hp0, ← hw] at H
  have hne0 : 0 < ‖4 + p q0‖ := by rw [← mobE _ hp0]; exact norm_pos_iff.2 (hne q0 q0m)
  have H2 : ‖p w‖ * ‖4 + p w‖^5 = ‖1 + 4 * p w‖^5 := by
    apply mul_right_cancel₀ hne0.ne'
    linarith
  have a1 : ‖4 + p w‖ ≤ 4.000866 := by
    have := norm_add_le 4 (p w); norm_num at *; linarith
  have a2 : 0.996536 ≤ ‖1 + 4 * p w‖ := by
    have := norm_sub_norm_le 1 (-(4 * p w)); norm_num at *; linarith
  have b1 : ‖p w‖ * ‖4 + p w‖^5 ≤ 0.000866 * 4.000866^5 := by gcongr
  have b2 : (0.996536:ℝ)^5 ≤ ‖1 + 4 * p w‖^5 := by gcongr
  rw [H2] at b1
  have := b2.trans b1
  norm_num at this

end discpart

def NN {R : Type*} [CommRing R] (u v : R) : R := (68719476736)*(u^0*v^1) + (-3774873600)*(u^0*v^2) + (51302400)*(u^0*v^3) + (-124950)*(u^0*v^4) + (-1005123010560)*(u^1*v^1) + (6458863964160)*(u^1*v^2) + (165408699240)*(u^1*v^3) + (143565360)*(u^1*v^4) + (251658240)*(u^2*v^0) + (3866593259520)*(u^2*v^1) + (-1819461085620)*(u^2*v^2) + (10645086414720)*(u^2*v^3) + (-23846584320)*(u^2*v^4) + (-10260480)*(u^3*v^0) + (34517629320)*(u^3*v^1) + (7234597968480)*(u^3*v^2) + (-10855054049280)*(u^3*v^3) + (1155614638080)*(u^3*v^4) + (74970)*(u^4*v^0) + (-96936960)*(u^4*v^1) + (2451701760)*(u^4*v^2) + (567740989440)*(u^4*v^3) + (-16492674416640)*(u^4*v^4) + (-16)*(u^5*v^0)
def D1 {R : Type*} [CommRing R] (u v : R) : R := (-17179869184)*(u^0*v^0) + (880803840)*(u^0*v^1) + (-10506240)*(u^0*v^2) + (18015)*(u^0*v^3) + (-8033685995520)*(u^1*v^0) + (-3071414906880)*(u^1*v^1) + (-35889068220)*(u^1*v^2) + (-10111680)*(u^1*v^3) + (7297667911680)*(u^2*v^0) + (-3409743892230)*(u^2*v^1) + (-2697320094720)*(u^2*v^2) + (833617920)*(u^2*v^3) + (487675211460)*(u^3*v^0) + (10944633690240)*(u^3*v^1) + (-3925019197440)*(u^3*v^2) + (-16106127360)*(u^3*v^3) + (951897600)*(u^4*v^0) + (-104359526400)*(u^4*v^1) + (2335388467200)*(u^4*v^2)
def D2 {R : Type*} [CommRing R] (u v : R) : R := (257698037760)*(u^0*v^0) + (-15225323520)*(u^1*v^0) + (235745280)*(u^2*v^0) + (-781665)*(u^3*v^0) + (64)*(u^4*v^0)
def DD {R : Type*} [CommRing R] (u v : R) : R := v * D1 u v + u * D2 u v
def E1 {R : Type*} [CommRing R] (u v : R) : R :=
  u * DD u v * (DD u v + 4 * NN u v)^5 - NN u v * (4 * DD u v + NN u v)^5
def E2 {R : Type*} [CommRing R] (u v : R) : R :=
  v * DD u v^5 * (DD u v + 4 * NN u v) - NN u v^5 * (4 * DD u v + NN u v)

lemma map_NN {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u v : R) : φ (NN u v) = NN (φ u) (φ v) := by
  simp only [NN, map_add, map_mul, map_pow, map_neg, map_ofNat]
lemma map_DD {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u v : R) : φ (DD u v) = DD (φ u) (φ v) := by
  simp only [DD, D1, D2, map_add, map_mul, map_pow, map_neg, map_ofNat]
lemma map_E1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u v : R) : φ (E1 u v) = E1 (φ u) (φ v) := by
  simp only [E1, map_NN, map_DD, map_add, map_sub, map_mul, map_pow, map_ofNat]
lemma map_E2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u v : R) : φ (E2 u v) = E2 (φ u) (φ v) := by
  simp only [E2, map_NN, map_DD, map_add, map_sub, map_mul, map_pow, map_ofNat]

lemma homN {R : Type*} [CommRing R] (u v Y a b : R) (ha : u * Y^5 = a) (hb : v * Y = b) :
    Y^29 * NN u v = (68719476736)*(a^0*b^1*Y^28) + (-3774873600)*(a^0*b^2*Y^27) + (51302400)*(a^0*b^3*Y^26) + (-124950)*(a^0*b^4*Y^25) + (-1005123010560)*(a^1*b^1*Y^23) + (6458863964160)*(a^1*b^2*Y^22) + (165408699240)*(a^1*b^3*Y^21) + (143565360)*(a^1*b^4*Y^20) + (251658240)*(a^2*b^0*Y^19) + (3866593259520)*(a^2*b^1*Y^18) + (-1819461085620)*(a^2*b^2*Y^17) + (10645086414720)*(a^2*b^3*Y^16) + (-23846584320)*(a^2*b^4*Y^15) + (-10260480)*(a^3*b^0*Y^14) + (34517629320)*(a^3*b^1*Y^13) + (7234597968480)*(a^3*b^2*Y^12) + (-10855054049280)*(a^3*b^3*Y^11) + (1155614638080)*(a^3*b^4*Y^10) + (74970)*(a^4*b^0*Y^9) + (-96936960)*(a^4*b^1*Y^8) + (2451701760)*(a^4*b^2*Y^7) + (567740989440)*(a^4*b^3*Y^6) + (-16492674416640)*(a^4*b^4*Y^5) + (-16)*(a^5*b^0*Y^4) := by
  subst ha hb
  unfold NN
  ring
lemma homD {R : Type*} [CommRing R] (u v Y a b : R) (ha : u * Y^5 = a) (hb : v * Y = b) :
    Y^29 * DD u v = (-17179869184)*(a^0*b^1*Y^28) + (880803840)*(a^0*b^2*Y^27) + (-10506240)*(a^0*b^3*Y^26) + (18015)*(a^0*b^4*Y^25) + (257698037760)*(a^1*b^0*Y^24) + (-8033685995520)*(a^1*b^1*Y^23) + (-3071414906880)*(a^1*b^2*Y^22) + (-35889068220)*(a^1*b^3*Y^21) + (-10111680)*(a^1*b^4*Y^20) + (-15225323520)*(a^2*b^0*Y^19) + (7297667911680)*(a^2*b^1*Y^18) + (-3409743892230)*(a^2*b^2*Y^17) + (-2697320094720)*(a^2*b^3*Y^16) + (833617920)*(a^2*b^4*Y^15) + (235745280)*(a^3*b^0*Y^14) + (487675211460)*(a^3*b^1*Y^13) + (10944633690240)*(a^3*b^2*Y^12) + (-3925019197440)*(a^3*b^3*Y^11) + (-16106127360)*(a^3*b^4*Y^10) + (-781665)*(a^4*b^0*Y^9) + (951897600)*(a^4*b^1*Y^8) + (-104359526400)*(a^4*b^2*Y^7) + (2335388467200)*(a^4*b^3*Y^6) + (64)*(a^5*b^0*Y^4) := by
  subst ha hb
  unfold DD D1 D2
  ring
lemma NpD {R : Type*} [CommRing R] [IsDomain R] (u v p : R) (hY : 1 + 4 * p ≠ 0) (ha : u * (1 + 4*p)^5 = p * (4+p)^5)
    (hb : v * (1 + 4 * p) = p^5 * (4 + p)) : NN u v = p * DD u v := by
  apply mul_left_cancel₀ (pow_ne_zero 29 hY)
  rw [mul_left_comm, homN u v _ _ _ ha hb, homD u v _ _ _ ha hb]
  ring
lemma EE {R : Type*} [CommRing R] [IsDomain R] (u v p : R) (hY : 1 + 4 * p ≠ 0) (ha : u * (1 + 4*p)^5 = p * (4+p)^5)
    (hb : v * (1 + 4 * p) = p^5 * (4 + p)) : E1 u v = 0 ∧ E2 u v = 0 := by
  have h := NpD u v p hY ha hb
  unfold E1 E2
  rw [h]
  constructor
  · linear_combination (DD u v)^6 * ha
  · linear_combination (DD u v)^6 * hb

open PowerSeries in
lemma mu_coeff (p μ : PowerSeries ℚ) (h : Defines p μ) : PowerSeries.coeff 0 μ = 0 ∧ PowerSeries.coeff 1 μ = 4096 := by
  obtain ⟨h0, h1, h2, -⟩ := h
  have a := congrArg (PowerSeries.coeff 0) h2
  have h0' : constantCoeff p = 0 := by simpa using h0
  have c4 : constantCoeff (4 : PowerSeries ℚ) = 4 := map_ofNat _ 4
  have mu0 : constantCoeff μ = 0 := by simpa [h0'] using a
  obtain ⟨s, rfl⟩ := X_dvd_iff.2 h0'
  obtain ⟨t, rfl⟩ := X_dvd_iff.2 mu0
  have e : t * (1 + 4 * (X * s))^5 = s * (4 + X * s)^5 := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
    linear_combination h2
  have e0 := congrArg constantCoeff e
  have s0 : constantCoeff s = 4 := by simpa [coeff_succ_X_mul] using h1
  simp [c4, s0] at e0
  refine ⟨by simp, ?_⟩
  rw [show (1:ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]
  simp [e0]; norm_num

lemma EEμ (p μ : PowerSeries ℚ) (h : Defines p μ) :
    E1 μ (PowerSeries.expand 5 (by norm_num) μ) = 0 ∧ E2 μ (PowerSeries.expand 5 (by norm_num) μ) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  apply EE _ _ p _ h2 h3
  intro hc
  have := congrArg PowerSeries.constantCoeff hc
  have h0' : PowerSeries.constantCoeff p = 0 := by simpa using h0
  simp [h0'] at this

/-- pairs of a formal series and its sum at `q` -/
def SR (q : ℂ) : Subring (PowerSeries ℚ × ℂ) where
  carrier := {x | Summable (fun n => ‖((PowerSeries.coeff n x.1 : ℚ) : ℂ) * q^n‖) ∧
    HasSum (fun n => ((PowerSeries.coeff n x.1 : ℚ) : ℂ) * q^n) x.2}
  mul_mem' := by
    rintro ⟨f, x⟩ ⟨g, y⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    have e : (fun n => ((PowerSeries.coeff n (f * g) : ℚ) : ℂ) * q^n) = fun n =>
        ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, (((PowerSeries.coeff kl.1 f : ℚ) : ℂ) * q^kl.1) *
          (((PowerSeries.coeff kl.2 g : ℚ) : ℂ) * q^kl.2) := by
      funext n
      rw [PowerSeries.coeff_mul]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hkl, pow_add]; ring
    have s := summable_norm_sum_mul_antidiagonal_of_summable_norm h1 h3
    have t := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h3
    rw [h2.tsum_eq, h4.tsum_eq] at t
    refine ⟨?_, ?_⟩
    · simp only [Prod.mk_mul_mk]
      exact s.congr fun n => by rw [congrFun e n]
    · simp only [Prod.mk_mul_mk]
      rw [e, t]; exact s.of_norm.hasSum
  one_mem' := by
    have : ∀ n ≠ 0, ((PowerSeries.coeff n (1 : PowerSeries ℚ) : ℚ) : ℂ) * q^n = 0 := by
      intro n hn; simp [PowerSeries.coeff_one, hn]
    refine ⟨summable_of_ne_finset_zero (s := {0}) (fun n hn => by rw [Prod.fst_one, this n (by simpa using hn), norm_zero]), ?_⟩
    have := hasSum_single 0 this
    simpa using this
  add_mem' := by
    rintro ⟨f, x⟩ ⟨g, y⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    have e : (fun n => ((PowerSeries.coeff n (f + g) : ℚ) : ℂ) * q^n) = fun n =>
        ((PowerSeries.coeff n f : ℚ) : ℂ) * q^n + ((PowerSeries.coeff n g : ℚ) : ℂ) * q^n := by
      funext n; simp; ring
    refine ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (h1.add h3)
      simp only [Prod.mk_add_mk]
      rw [congrFun e n]; exact norm_add_le _ _
    · simp only [Prod.mk_add_mk]
      rw [e]; exact h2.add h4
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · simp [summable_zero]
    · simp [hasSum_zero]
  neg_mem' := by
    rintro ⟨f, x⟩ ⟨h1, h2⟩
    refine ⟨by simpa using h1, by simpa using h2.neg⟩

lemma mem_SR (q : ℂ) (f : PowerSeries ℚ) (x : ℂ) : (f, x) ∈ SR q ↔
    Summable (fun n => ‖((PowerSeries.coeff n f : ℚ) : ℂ) * q^n‖) ∧
    HasSum (fun n => ((PowerSeries.coeff n f : ℚ) : ℂ) * q^n) x := Iff.rfl

lemma SR_zero (q : ℂ) (x : ℂ) (h : ((0 : PowerSeries ℚ), x) ∈ SR q) : x = 0 := by
  have := ((mem_SR _ _ _).1 h).2
  simp at this
  exact this.unique hasSum_zero

lemma transfer (q : ℂ) (μ ν : PowerSeries ℚ) (u v : ℂ) (h1 : (μ, u) ∈ SR q) (h2 : (ν, v) ∈ SR q)
    (e1 : E1 μ ν = 0) (e2 : E2 μ ν = 0) : E1 u v = 0 ∧ E2 u v = 0 := by
  let a : SR q := ⟨_, h1⟩
  let b : SR q := ⟨_, h2⟩
  let φ : SR q →+* PowerSeries ℚ := (RingHom.fst _ _).comp (SR q).subtype
  let ψ : SR q →+* ℂ := (RingHom.snd _ _).comp (SR q).subtype
  constructor
  · have A : φ (E1 a b) = 0 := by rw [map_E1]; exact e1
    have B : ψ (E1 a b) = E1 u v := by rw [map_E1]; rfl
    rw [← B]
    apply SR_zero q
    rw [← A]
    exact (E1 a b).2
  · have A : φ (E2 a b) = 0 := by rw [map_E2]; exact e2
    have B : ψ (E2 a b) = E2 u v := by rw [map_E2]; rfl
    rw [← B]
    apply SR_zero q
    rw [← A]
    exact (E2 a b).2

lemma SR_expand (q : ℂ) (μ : PowerSeries ℚ) (x : ℂ) (h : (μ, x) ∈ SR (q^5)) :
    (PowerSeries.expand 5 (by norm_num) μ, x) ∈ SR q := by
  have inj : Function.Injective (fun n : ℕ => 5 * n) := fun a b h => by simpa using h
  have z : ∀ n ∉ Set.range (fun n : ℕ => 5 * n),
      ((PowerSeries.coeff n (PowerSeries.expand 5 (by norm_num) μ) : ℚ) : ℂ) * q^n = 0 := by
    intro n hn
    rw [PowerSeries.coeff_expand, if_neg]
    · simp
    · rintro ⟨k, rfl⟩; exact hn ⟨k, rfl⟩
  have e : (fun n => ((PowerSeries.coeff n (PowerSeries.expand 5 (by norm_num) μ) : ℚ) : ℂ) * q^n) ∘ (fun n : ℕ => 5 * n)
      = fun n => ((PowerSeries.coeff n μ : ℚ) : ℂ) * (q^5)^n := by
    funext n
    simp [PowerSeries.coeff_expand, pow_mul]
  rw [mem_SR] at h ⊢
  refine ⟨?_, ?_⟩
  · refine (inj.summable_iff (fun n hn => by rw [z n hn, norm_zero])).1 ?_
    exact h.1.congr fun n => congrArg norm (congrFun e n).symm
  · refine (inj.hasSum_iff z).1 ?_
    rw [e]; exact h.2

open Metric in
lemma mfun (μ : PowerSeries ℚ) (h0 : PowerSeries.coeff 0 μ = 0) (h1 : PowerSeries.coeff 1 μ = 4096) (r : ℝ) (hr : 0 < r)
    (hs : Summable (fun n => ‖((PowerSeries.coeff n μ : ℚ) : ℂ)‖ * r^n)) :
    ∃ m : ℂ → ℂ, DifferentiableOn ℂ m (ball 0 r) ∧ m 0 = 0 ∧ HasDerivAt m 4096 0 ∧
      ∀ q ∈ ball (0:ℂ) r, (μ, m q) ∈ SR q := by
  have hb : ∀ q ∈ ball (0:ℂ) r, ∀ n, ‖((PowerSeries.coeff n μ : ℚ) : ℂ) * q^n‖ ≤ ‖((PowerSeries.coeff n μ : ℚ) : ℂ)‖ * r^n := by
    intro q hq n
    rw [norm_mul, norm_pow]
    have : ‖q‖ ≤ r := by simpa using (mem_ball_zero_iff.1 hq).le
    gcongr
  let m1 : ℂ → ℂ := fun q => ∑' n : ℕ, ((PowerSeries.coeff (n+1) μ : ℚ) : ℂ) * q^n
  have d1 : DifferentiableOn ℂ m1 (ball 0 r) := by
    apply DifferentiableOn.congr (f := m1) _ (fun _ _ => rfl)
    apply Complex.differentiableOn_tsum_of_summable_norm (u := fun n => ‖((PowerSeries.coeff (n+1) μ : ℚ) : ℂ)‖ * r^n)
    · have := ((summable_nat_add_iff 1).2 hs).mul_right r⁻¹
      refine this.congr fun n => ?_
      rw [pow_succ]; field_simp
    · intro n; fun_prop
    · exact isOpen_ball
    · intro n q hq
      rw [norm_mul, norm_pow]
      have : ‖q‖ ≤ r := by simpa using (mem_ball_zero_iff.1 hq).le
      gcongr
  have m0 : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  have m10 : m1 0 = 4096 := by
    simp only [m1]
    rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
    simp [h1]
  refine ⟨fun q => q * m1 q, differentiableOn_id.mul d1, by simp, ?_, ?_⟩
  · have := (hasDerivAt_id (0:ℂ)).mul ((d1 0 m0).differentiableAt (isOpen_ball.mem_nhds m0)).hasDerivAt
    exact this.congr_deriv (by simp [m10])
  · intro q hq
    have s : Summable (fun n => ‖((PowerSeries.coeff n μ : ℚ) : ℂ) * q^n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb q hq) hs
    rw [mem_SR]
    refine ⟨s, ?_⟩
    have t := s.of_norm.hasSum
    rw [s.of_norm.tsum_eq_zero_add] at t
    have g : q * m1 q = ((PowerSeries.coeff 0 μ : ℚ) : ℂ) * q^0 + ∑' n : ℕ, ((PowerSeries.coeff (n+1) μ : ℚ) : ℂ) * q^(n+1) := by
      rw [h0, Rat.cast_zero, zero_mul, zero_add]
      simp only [m1]
      rw [← tsum_mul_left]
      congr 1; funext n; ring
    rw [← g] at t
    exact t

lemma ev_ne (a b X Y : ℂ → ℂ) (ha : HasDerivAt a 0 0) (hb : HasDerivAt b 4096 0) (a0 : a 0 = 0) (b0 : b 0 = 0)
    (hX : DifferentiableAt ℂ X 0) (hY : DifferentiableAt ℂ Y 0) (Y0 : Y 0 ≠ 0) :
    ∀ᶠ q in nhdsWithin (0:ℂ) {0}ᶜ, a q * X q + b q * Y q ≠ 0 := by
  have := (ha.mul hX.hasDerivAt).add (hb.mul hY.hasDerivAt)
  exact HasDerivAt.eventually_ne this (by simp [a0, b0, Y0])

lemma DD_ne' (a b : ℂ → ℂ) (ha : HasDerivAt a 4096 0) (hb : HasDerivAt b 0 0) (a0 : a 0 = 0) (b0 : b 0 = 0) :
    ∀ᶠ q in nhdsWithin (0:ℂ) {0}ᶜ, DD (a q) (b q) ≠ 0 := by
  have d1 := ha.differentiableAt
  have d5 := hb.differentiableAt
  have a1 : DifferentiableAt ℂ (fun q => D1 (a q) (b q)) 0 := by unfold D1; fun_prop
  have a2 : DifferentiableAt ℂ (fun q => D2 (a q) (b q)) 0 := by unfold D2; fun_prop
  have v : D2 (0:ℂ) 0 ≠ 0 := by unfold D2; norm_num
  have := ev_ne b a (fun q => D1 (a q) (b q)) (fun q => D2 (a q) (b q)) hb ha b0 a0 a1 a2 (by rw [a0, b0]; exact v)
  filter_upwards [this] with q hq
  unfold DD
  exact hq

lemma DD_ne (m : ℂ → ℂ) (h0 : m 0 = 0) (h1 : HasDerivAt m 4096 0) :
    ∀ᶠ q in nhdsWithin (0:ℂ) {0}ᶜ, DD (m q) (m (q^5)) ≠ 0 := by
  have h5 : HasDerivAt (fun q : ℂ => m (q^5)) 0 0 := by
    have : HasDerivAt m 4096 ((0:ℂ)^5) := by simpa using h1
    exact (this.comp (0:ℂ) (hasDerivAt_pow 5 (0:ℂ))).congr_deriv (by simp)
  exact DD_ne' m (fun q => m (q^5)) h1 h5 h0 (by simp [h0])

lemma merNN (a b : ℂ → ℂ) (z : ℂ) (ha : MeromorphicAt a z) (hb : MeromorphicAt b z) :
    MeromorphicAt (fun w => NN (a w) (b w)) z := by unfold NN; fun_prop
lemma merDD (a b : ℂ → ℂ) (z : ℂ) (ha : MeromorphicAt a z) (hb : MeromorphicAt b z) :
    MeromorphicAt (fun w => DD (a w) (b w)) z := by unfold DD D1 D2; fun_prop
lemma conNN (a b : ℂ → ℂ) (z : ℂ) (ha : ContinuousAt a z) (hb : ContinuousAt b z) :
    ContinuousAt (fun w => NN (a w) (b w)) z := by unfold NN; fun_prop
lemma conDD (a b : ℂ → ℂ) (z : ℂ) (ha : ContinuousAt a z) (hb : ContinuousAt b z) :
    ContinuousAt (fun w => DD (a w) (b w)) z := by unfold DD D1 D2; fun_prop

open Filter Topology in
lemma contEq {a b : ℂ → ℂ} {z : ℂ} (ha : ContinuousAt a z) (hb : ContinuousAt b z) (h : a =ᶠ[𝓝[≠] z] b) : a z = b z :=
  tendsto_nhds_unique (ha.tendsto.mono_left nhdsWithin_le_nhds)
    ((hb.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm)

def UU : Set ℂ := {z | 0 < z.im}
lemma UU_open : IsOpen UU := isOpen_lt continuous_const Complex.continuous_im
lemma UU_conn : IsConnected UU :=
  ⟨⟨Complex.I, by simp [UU]⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩

open Filter Topology in
lemma idt (K : ℂ → ℂ) (hK : MeromorphicOn K UU) (T : ℝ) (hT : 0 < T) (h : ∀ z : ℂ, T < z.im → K z = 0) :
    ∀ z ∈ UU, ∀ᶠ w in 𝓝[≠] z, K w = 0 := by
  have hi : ((T+1 : ℝ) * Complex.I) ∈ UU := by simp [UU]; linarith
  have top : meromorphicOrderAt K ((T+1 : ℝ) * Complex.I) = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have : {z : ℂ | T < z.im} ∈ 𝓝 (((T+1 : ℝ) : ℂ) * Complex.I) :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds this] with w hw using h w hw
  intro z hz
  rw [← meromorphicOrderAt_eq_top_iff]
  by_contra hc
  exact (hK.exists_meromorphicOrderAt_ne_top_iff_forall UU_conn).1 ⟨⟨z, hz⟩, hc⟩ ⟨_, hi⟩ top

lemma alg1 (u d n : ℂ) (hd : d ≠ 0) (h : u * d * (d + 4 * n)^5 - n * (4 * d + n)^5 = 0) :
    u * (1 + 4 * (n/d))^5 - n/d * (4 + n/d)^5 = 0 := by
  field_simp
  linear_combination h
lemma alg2 (v d n : ℂ) (hd : d ≠ 0) (h : v * d^5 * (d + 4 * n) - n^5 * (4 * d + n) = 0) :
    v * (1 + 4 * (n/d)) - (n/d)^5 * (4 + n/d) = 0 := by
  field_simp
  linear_combination h

lemma bdd (c p : ℂ) (h : c * (1 + 4 * p) = p^5 * (4 + p)) : ‖p‖ ≤ 5 + ‖c‖ := by
  by_contra hc
  push Not at hc
  have c0 := norm_nonneg c
  have e := congrArg norm h
  rw [norm_mul, norm_mul, norm_pow] at e
  have a : ‖p‖ - 4 ≤ ‖4 + p‖ := by
    have := norm_sub_norm_le p (-4); rw [sub_neg_eq_add, add_comm p, norm_neg] at this; norm_num at this; linarith
  have b : ‖1 + 4 * p‖ ≤ 1 + 4 * ‖p‖ := by
    have := norm_add_le 1 (4 * p); norm_num at this; linarith
  have h5 : 5 < ‖p‖ := by linarith
  have p5 : 125 * ‖p‖^2 ≤ ‖p‖^5 := by
    have : (5:ℝ)^3 ≤ ‖p‖^3 := by gcongr
    nlinarith [sq_nonneg ‖p‖]
  have l : 125 * ‖p‖^2 * 1 ≤ ‖p‖^5 * ‖4 + p‖ := by gcongr; linarith
  have r : ‖c‖ * ‖1 + 4 * p‖ ≤ ‖p‖ * (1 + 4 * ‖p‖) := by gcongr; linarith
  nlinarith

open Filter Topology in
lemma mero (G : ℂ → ℂ) (hG : MeromorphicOn G UU) (T : ℝ) (hT : 0 < T) (han : ∀ z : ℂ, T < z.im → ContinuousAt G z)
    (hD : ∀ z : ℂ, T < z.im → DD (G z) (G (5*z)) ≠ 0)
    (h1 : ∀ z : ℂ, T < z.im → E1 (G z) (G (5*z)) = 0) (h2 : ∀ z : ℂ, T < z.im → E2 (G z) (G (5*z)) = 0) :
    ∃ f P : ℂ → ℂ, AnalyticOnNhd ℂ P UU ∧ (∀ z ∈ UU, 1 + 4 * P z ≠ 0) ∧
      (∀ z ∈ UU, f z * (1 + 4 * P z)^5 = P z * (4 + P z)^5 ∧ f (5*z) * (1 + 4 * P z) = P z^5 * (4 + P z)) ∧
      ∀ z : ℂ, T < z.im → f z = G z ∧ P z * DD (G z) (G (5*z)) = NN (G z) (G (5*z)) := by
  have m5 : ∀ z ∈ UU, 5 * z ∈ UU := by intro z hz; simpa [UU] using hz
  have t5 : ∀ z : ℂ, T < z.im → T < (5*z).im := by intro z hz; simp; linarith
  have hTU : ∀ z : ℂ, T < z.im → z ∈ UU := fun z hz => hT.trans hz
  have hG5 : MeromorphicOn (fun z => G (5*z)) UU := fun z hz =>
    MeromorphicAt.comp_analyticAt (g := fun z : ℂ => 5*z) (hG _ (m5 z hz)) (by fun_prop)
  let nn : ℂ → ℂ := fun z => NN (G z) (G (5*z))
  let dd : ℂ → ℂ := fun z => DD (G z) (G (5*z))
  have hn : MeromorphicOn nn UU := fun z hz => merNN _ _ z (hG z hz) (hG5 z hz)
  have hd : MeromorphicOn dd UU := fun z hz => merDD _ _ z (hG z hz) (hG5 z hz)
  let P0 : ℂ → ℂ := fun z => nn z / dd z
  have hP0 : MeromorphicOn P0 UU := hn.div hd
  have R1 := idt (fun z => G z * (1 + 4 * P0 z)^5 - P0 z * (4 + P0 z)^5)
    (fun z hz => by have a := hG z hz; have b := hP0 z hz; fun_prop) T hT
    (fun z hz => alg1 _ _ _ (hD z hz) (h1 z hz))
  have R2 := idt (fun z => G (5*z) * (1 + 4 * P0 z) - P0 z^5 * (4 + P0 z))
    (fun z hz => by
      have b := hP0 z hz
      exact MeromorphicAt.sub (MeromorphicAt.mul (hG5 z hz) (by fun_prop)) (by fun_prop)) T hT
    (fun z hz => alg2 _ _ _ (hD z hz) (h2 z hz))
  have ten5 : ∀ z : ℂ, Tendsto (fun w : ℂ => 5 * w) (𝓝[≠] z) (𝓝[≠] (5*z)) := by
    intro z
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact ((continuous_const.mul continuous_id).tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa using hw
  -- B
  have B : ∀ z ∈ UU, (∃ c, Tendsto G (𝓝[≠] (5*z)) (𝓝 c)) → ∃ l, Tendsto P0 (𝓝[≠] z) (𝓝 l) ∧ 1 + 4 * l ≠ 0 := by
    rintro z hz ⟨c, hc⟩
    have hc5 : Tendsto (fun w => G (5*w)) (𝓝[≠] z) (𝓝 c) := hc.comp (ten5 z)
    have : 0 ≤ meromorphicOrderAt P0 z := by
      by_contra hneg
      push Not at hneg
      have h := tendsto_norm_cobounded_atTop.comp ((tendsto_cobounded_iff_meromorphicOrderAt_neg (hP0 z hz)).2 hneg)
      have e1 := h.eventually (eventually_gt_atTop (5 + (‖c‖ + 1)))
      have e2 := hc5.norm.eventually (eventually_lt_nhds (show ‖c‖ < ‖c‖ + 1 by linarith))
      obtain ⟨w, w1, w2, w3⟩ := (e1.and (e2.and (R2 z hz))).exists
      have := bdd _ _ (sub_eq_zero.1 w3)
      simp only [Function.comp] at w1
      linarith
    obtain ⟨l, hl⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hP0 z hz)).2 this
    refine ⟨l, hl, ?_⟩
    have a : Tendsto (fun w => G (5*w) * (1 + 4 * P0 w)) (𝓝[≠] z) (𝓝 (c * (1 + 4 * l))) :=
      hc5.mul ((hl.const_mul 4).const_add 1)
    have b : Tendsto (fun w => P0 w^5 * (4 + P0 w)) (𝓝[≠] z) (𝓝 (l^5 * (4 + l))) :=
      (hl.pow 5).mul (hl.const_add 4)
    have e := tendsto_nhds_unique a (b.congr' (by filter_upwards [R2 z hz] with w hw using (sub_eq_zero.1 hw).symm))
    intro h0
    have hl' : l = -1/4 := by linear_combination h0 / 4
    rw [h0, hl'] at e
    norm_num at e
  have A : ∀ z ∈ UU, (∃ c, Tendsto G (𝓝[≠] (5*z)) (𝓝 c)) → ∃ c, Tendsto G (𝓝[≠] z) (𝓝 c) := by
    intro z hz h
    obtain ⟨l, hl, h0⟩ := B z hz h
    refine ⟨l * (4 + l)^5 / (1 + 4 * l)^5, ?_⟩
    have a : Tendsto (fun w => P0 w * (4 + P0 w)^5 / (1 + 4 * P0 w)^5) (𝓝[≠] z) (𝓝 (l * (4 + l)^5 / (1 + 4 * l)^5)) :=
      (hl.mul ((hl.const_add 4).pow 5)).div (((hl.const_mul 4).const_add 1).pow 5) (pow_ne_zero 5 h0)
    refine a.congr' ?_
    filter_upwards [R1 z hz, ((hl.const_mul 4).const_add 1).eventually_ne h0] with w w1 w2
    rw [div_eq_iff (pow_ne_zero 5 w2)]
    exact (sub_eq_zero.1 w1).symm
  have C : ∀ n : ℕ, ∀ z ∈ UU, T < 5^n * z.im → ∃ c, Tendsto G (𝓝[≠] z) (𝓝 c) := by
    intro n
    induction n with
    | zero => intro z _ h; exact ⟨_, (han z (by simpa using h)).tendsto.mono_left nhdsWithin_le_nhds⟩
    | succ n ih =>
      intro z hz h
      refine A z hz (ih _ (m5 z hz) ?_)
      have : (5*z).im = 5 * z.im := by simp
      rw [this]; rw [pow_succ] at h; linarith
  have C' : ∀ z ∈ UU, ∃ c, Tendsto G (𝓝[≠] z) (𝓝 c) := by
    intro z hz
    have hz' : 0 < z.im := hz
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / z.im) (show (1:ℝ) < 5 by norm_num)
    exact C n z hz ((div_lt_iff₀ hz').1 hn)
  have B' := fun z hz => B z hz (C' _ (m5 z hz))
  let P := toMeromorphicNFOn P0 UU
  have PP : ∀ z ∈ UU, P =ᶠ[𝓝[≠] z] P0 := fun z hz => hP0.toMeromorphicNFOn_eq_self_on_nhdsNE hz
  have Pan : AnalyticOnNhd ℂ P UU := by
    intro z hz
    apply (meromorphicNFOn_toMeromorphicNFOn P0 UU hz).meromorphicOrderAt_nonneg_iff_analyticAt.1
    rw [meromorphicOrderAt_congr (PP z hz)]
    obtain ⟨l, hl, -⟩ := B' z hz
    exact (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hP0 z hz)).1 ⟨l, hl⟩
  have Pne : ∀ z ∈ UU, 1 + 4 * P z ≠ 0 := by
    intro z hz
    obtain ⟨l, hl, h0⟩ := B' z hz
    have := tendsto_nhds_unique ((Pan z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hl.congr' (PP z hz).symm)
    rwa [this]
  let f : ℂ → ℂ := fun z => P z * (4 + P z)^5 / (1 + 4 * P z)^5
  have fc : ∀ z ∈ UU, ContinuousAt f z := by
    intro z hz
    have a := (Pan z hz).continuousAt
    exact (a.mul ((a.const_add 4).pow 5)).div₀ (((a.const_mul 4).const_add 1).pow 5) (pow_ne_zero 5 (Pne z hz))
  have fG : ∀ z ∈ UU, f =ᶠ[𝓝[≠] z] G := by
    intro z hz
    filter_upwards [PP z hz, R1 z hz, mem_nhdsWithin_of_mem_nhds (UU_open.mem_nhds hz)] with w w1 w2 w3
    simp only [f]
    rw [div_eq_iff (pow_ne_zero 5 (Pne w w3)), w1]
    exact (sub_eq_zero.1 w2).symm
  refine ⟨f, P, Pan, Pne, ?_, ?_⟩
  · intro z hz
    refine ⟨div_mul_cancel₀ _ (pow_ne_zero 5 (Pne z hz)), ?_⟩
    have a := (Pan z hz).continuousAt
    have b : ContinuousAt (fun w => f (5*w)) z :=
      ContinuousAt.comp (f := fun w : ℂ => 5*w) (fc _ (m5 z hz)) (by fun_prop)
    apply contEq (a := fun w => f (5*w) * (1 + 4 * P w)) (b := fun w => P w^5 * (4 + P w))
      (b.mul ((a.const_mul 4).const_add 1)) ((a.pow 5).mul (a.const_add 4))
    filter_upwards [PP z hz, R2 z hz, (ten5 z).eventually (fG _ (m5 z hz))] with w w1 w2 w3
    rw [w3, w1]
    exact sub_eq_zero.1 w2
  · intro z hz
    have hzU := hTU z hz
    refine ⟨contEq (fc z hzU) (han z hz) (fG z hzU), ?_⟩
    have a := (Pan z hzU).continuousAt
    have b := han z hz
    have c : ContinuousAt (fun w => G (5*w)) z :=
      ContinuousAt.comp (f := fun w : ℂ => 5*w) (han _ (t5 z hz)) (by fun_prop)
    have hdc : ContinuousAt dd z := conDD _ _ z b c
    have hnc : ContinuousAt nn z := conNN _ _ z b c
    apply contEq (a := fun w => P w * dd w) (b := nn) (a.mul hdc) hnc
    filter_upwards [PP z hzU, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)] with w w1 w2
    rw [w1]
    exact div_mul_cancel₀ _ (hD w w2)

open Filter Topology Metric Function.Periodic in
theorem fin (G : ℂ → ℂ) (hG : MeromorphicOn G UU) (h : ℝ) (hh : 0 < h) (r : ℝ) (hr : 0 < r) (m : ℂ → ℂ)
    (hm : DifferentiableOn ℂ m (ball 0 r)) (m0 : m 0 = 0) (m1 : HasDerivAt m 4096 0)
    (T0 : ℝ) (hGm : ∀ z : ℂ, T0 < z.im → G z = m (qParam h z))
    (hE : ∀ q ∈ ball (0:ℂ) r, E1 (m q) (m (q^5)) = 0 ∧ E2 (m q) (m (q^5)) = 0) : False := by
  have q5 : ∀ z : ℂ, qParam h (5*z) = (qParam h z)^5 := by
    intro z
    simp only [qParam]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  -- a good height
  have ev : ∀ᶠ z in comap Complex.im atTop, DD (m (qParam h z)) (m ((qParam h z)^5)) ≠ 0 ∧ qParam h z ∈ ball (0:ℂ) r := by
    refine (qParam_tendsto hh).eventually ((DD_ne m m0 m1).and ?_)
    exact mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr)
  rw [eventually_comap] at ev
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 ev
  set T := max (max T0 T1) 1 with hT
  have T_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hT0 : T0 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hT1' : T1 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hgood : ∀ z : ℂ, T < z.im → DD (m (qParam h z)) (m ((qParam h z)^5)) ≠ 0 ∧ qParam h z ∈ ball (0:ℂ) r :=
    fun z hz => hT1 z.im (by linarith) z rfl
  have g1 : ∀ z : ℂ, T < z.im → G z = m (qParam h z) := fun z hz => hGm z (by linarith)
  have g5 : ∀ z : ℂ, T < z.im → G (5*z) = m ((qParam h z)^5) := fun z hz => by
    rw [← q5]; exact hGm _ (by simp; linarith)
  have openT : IsOpen {z : ℂ | T < z.im} := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨f, P, Pan, Pne, frel, fP⟩ := mero G hG T T_pos
    (fun z hz => by
      have a : ContinuousAt (fun w => m (qParam h w)) z :=
        ContinuousAt.comp (f := qParam h) ((hm _ (hgood z hz).2).differentiableAt (isOpen_ball.mem_nhds (hgood z hz).2)).continuousAt
          continuous_qParam.continuousAt
      refine a.congr ?_
      filter_upwards [openT.mem_nhds hz] with w hw using (g1 w hw).symm)
    (fun z hz => by rw [g1 z hz, g5 z hz]; exact (hgood z hz).1)
    (fun z hz => by rw [g1 z hz, g5 z hz]; exact (hE _ (hgood z hz).2).1)
    (fun z hz => by rw [g1 z hz, g5 z hz]; exact (hE _ (hgood z hz).2).2)
  have im_h : ∀ z : ℂ, (z + h).im = z.im := by intro z; simp
  have qh : ∀ z : ℂ, qParam h (z + h) = qParam h z := by
    intro z
    simp only [qParam]
    rw [show 2 * (Real.pi:ℂ) * Complex.I * (z + h) / h = 2 * Real.pi * Complex.I * z / h + 2 * Real.pi * Complex.I by
      have : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      field_simp]
    exact Complex.exp_periodic _
  have Pper : ∀ z ∈ UU, P (z + h) = P z := by
    have a : AnalyticOnNhd ℂ (fun z => P (z + h)) UU := by
      intro z hz
      exact AnalyticAt.fun_comp (f := fun z : ℂ => z + h) (Pan (z + h) (by simpa [UU] using hz)) (by fun_prop)
    have hi : ((T+1 : ℝ) * Complex.I) ∈ UU := by simp [UU]; linarith
    refine a.eqOn_of_preconnected_of_eventuallyEq Pan UU_conn.isPreconnected hi ?_
    filter_upwards [openT.mem_nhds (show ((T+1 : ℝ) * Complex.I) ∈ {z : ℂ | T < z.im} by simp)] with z hz
    have hz' : T < (z + h).im := by rw [im_h]; exact hz
    have e1 := (fP z hz).2
    have e2 := (fP _ hz').2
    rw [g1 _ hz', g5 _ hz', qh] at e2
    rw [g1 z hz, g5 z hz] at e1
    exact mul_right_cancel₀ (hgood z hz).1 (e2.trans e1.symm)
  classical
  let P' : ℂ → ℂ := fun z => if z ∈ UU then P z else 0
  have P'e : ∀ z ∈ UU, P' z = P z := fun z hz => if_pos hz
  have per : Function.Periodic P' h := by
    intro z
    have : z + h ∈ UU ↔ z ∈ UU := by simp [UU]
    by_cases hz : z ∈ UU
    · rw [P'e _ (this.2 hz), P'e _ hz, Pper z hz]
    · simp only [P', this, hz, if_false]
  have P'd : ∀ z ∈ UU, DifferentiableAt ℂ P' z := by
    intro z hz
    refine (Pan z hz).differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [UU_open.mem_nhds hz] with w hw using P'e w hw
  let p := cuspFunction h P'
  have pe : ∀ z ∈ UU, p (qParam h z) = P z := fun z hz => (eq_cuspFunction hh.ne' per z).trans (P'e z hz)
  have m5t : Tendsto (fun q : ℂ => m (q^5)) (𝓝 0) (𝓝 0) := by
    have a : ContinuousAt m ((0:ℂ)^5) := by simpa using m1.continuousAt
    have b : ContinuousAt (fun q : ℂ => m (q^5)) 0 := ContinuousAt.comp (f := fun q : ℂ => q^5) a (by fun_prop)
    have := b.tendsto
    simpa [m0] using this
  have imT : ∀ᶠ z in comap Complex.im atTop, T < z.im := tendsto_comap.eventually (eventually_gt_atTop T)
  have pd0 : DifferentiableAt ℂ p 0 := by
    refine differentiableAt_cuspFunction_zero hh per ?_ ?_
    · filter_upwards [imT] with z hz using P'd z (T_pos.trans hz)
    · unfold BoundedAtFilter
      refine Asymptotics.IsBigO.of_bound 6 ?_
      have := (qParam_tendsto hh).eventually (mem_nhdsWithin_of_mem_nhds
        (m5t.norm.eventually (eventually_lt_nhds (show ‖(0:ℂ)‖ < 1 by simp))))
      filter_upwards [this, imT] with z h1 hz
      have hzU : z ∈ UU := T_pos.trans hz
      have b := bdd _ _ (frel z hzU).2
      have : T < (5*z).im := by simp; linarith
      rw [(fP _ this).1, g5 z hz] at b
      rw [P'e z hzU]
      simp
      have h1' : ‖m (qParam h z ^ 5)‖ < 1 := h1
      linarith
  have ex : ∀ q ∈ ball (0:ℂ) 1, q ≠ 0 → ∃ z ∈ UU, qParam h z = q := fun q hq h0 =>
    ⟨invQParam h q, im_invQParam_pos_of_norm_lt_one hh (by simpa using hq) h0, qParam_right_inv hh.ne' h0⟩
  have pd : DifferentiableOn ℂ p (ball 0 1) := by
    intro q hq
    by_cases h0 : q = 0
    · rw [h0]; exact pd0.differentiableWithinAt
    · obtain ⟨z, hz, rfl⟩ := ex q hq h0
      exact (differentiableAt_cuspFunction hh.ne' per (P'd z hz)).differentiableWithinAt
  -- relations near zero
  have near : ∀ᶠ q in 𝓝[≠] (0:ℂ), m q * (1 + 4 * p q)^5 = p q * (4 + p q)^5 ∧
      m (q^5) * (1 + 4 * p q) = p q^5 * (4 + p q) := by
    filter_upwards [(invQParam_tendsto hh).eventually imT, self_mem_nhdsWithin] with q hq h0
    have h0' : q ≠ 0 := h0
    have hzU : invQParam h q ∈ UU := T_pos.trans hq
    have e := qParam_right_inv hh.ne' h0'
    have pq : p q = P (invQParam h q) := by rw [← pe _ hzU, e]
    have a := frel _ hzU
    have : T < (5*invQParam h q).im := by simp; linarith
    rw [(fP _ this).1, (fP _ hq).1, g1 _ hq, g5 _ hq, e] at a
    rw [pq]; exact a
  have pc := pd0.continuousAt
  have z2 : m ((0:ℂ)^5) * (1 + 4 * p 0) = p 0^5 * (4 + p 0) := by
    apply contEq (a := fun q => m (q^5) * (1 + 4 * p q)) (b := fun q => p q^5 * (4 + p q)) _ (by fun_prop)
      (near.mono fun q hq => hq.2)
    have : ContinuousAt (fun q : ℂ => m (q^5)) 0 := by
      unfold ContinuousAt; simpa [m0] using m5t
    exact this.mul (by fun_prop)
  have z1 : m 0 * (1 + 4 * p 0)^5 = p 0 * (4 + p 0)^5 :=
    contEq (a := fun q => m q * (1 + 4 * p q)^5) (b := fun q => p q * (4 + p q)^5)
      (m1.continuousAt.mul (by fun_prop)) (by fun_prop) (near.mono fun q hq => hq.1)
  have hp' := pd0.hasDerivAt
  have near' : (fun q => m q * (1 + 4 * p q)^5) =ᶠ[𝓝 0] fun q => p q * (4 + p q)^5 := by
    have := eventually_nhdsWithin_iff.1 near
    filter_upwards [this] with q hq
    by_cases h0 : q = 0
    · rw [h0]; exact z1
    · exact (hq h0).1
  have dl := m1.mul (((hp'.const_mul 4).const_add 1).pow 5)
  have dr := hp'.mul ((hp'.const_add 4).pow 5)
  have de := (dl.congr_of_eventuallyEq near'.symm).unique dr
  have p0 : p 0 = 0 := by
    rw [zero_pow (by norm_num), m0, zero_mul] at z2
    rcases mul_eq_zero.1 z2.symm with h | h
    · exact pow_eq_zero_iff (by norm_num) |>.1 h
    · exfalso
      have : p 0 = -4 := by linear_combination h
      simp [this, m0] at de
      norm_num at de
  have d4 : deriv p 0 = 4 := by
    simp [p0, m0] at de
    linear_combination -de / 1024
  refine disc p pd p0 (d4 ▸ hp') ?_ ?_
  · intro q hq
    by_cases h0 : q = 0
    · rw [h0, p0]; norm_num
    · obtain ⟨z, hz, rfl⟩ := ex q hq h0
      rw [pe z hz]; exact Pne z hz
  · intro q hq
    by_cases h0 : q = 0
    · simp [h0, p0]
    · obtain ⟨z, hz, rfl⟩ := ex q hq h0
      have hz5 : 5 * z ∈ UU := by simpa [UU] using hz
      rw [← q5, pe z hz, pe _ hz5]
      have a := (frel z hz).2
      have b := (frel _ hz5).1
      rw [← b, ← a]; ring

theorem nomod (p μ : PowerSeries ℚ) (hd : Defines p μ) (F : ℍ → ℂ) (h T : ℝ) (hh : 0 < h)
    (hF : MeromorphicOn (fun z : ℂ => F (UpperHalfPlane.ofComplex z)) {z | 0 < z.im})
    (hs : ∀ τ : ℍ, T < τ.im →
        HasSum (fun n : ℕ => ((PowerSeries.coeff n μ : ℚ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * τ / h) ^ n) (F τ)) : False := by
  obtain ⟨c0, c1⟩ := mu_coeff p μ hd
  obtain ⟨e1, e2⟩ := EEμ p μ hd
  set T1 := max T 0 + 1 with hT1
  have T1p : 0 < T1 := by have := le_max_right T 0; linarith
  have T1T : T < T1 := by have := le_max_left T 0; linarith
  let r : ℝ := Real.exp (-2 * Real.pi * T1 / h)
  have hr : 0 < r := Real.exp_pos _
  let τ : ℍ := ⟨T1 * Complex.I, by simpa using T1p⟩
  have hτ : ‖Function.Periodic.qParam h τ‖ = r := by
    rw [Function.Periodic.norm_qParam]; simp [r, τ]
  have s := (hs τ (by simpa [τ, UpperHalfPlane.im] using T1T)).summable.norm
  obtain ⟨m, hm, m0, m1, hS⟩ := mfun μ c0 c1 r hr (by
    refine s.congr fun n => ?_
    rw [norm_mul, norm_pow, ← hτ]; rfl)
  refine fin _ hF h hh r hr m hm m0 m1 T1 ?_ ?_
  · intro z hz
    have hz0 : 0 < z.im := T1p.trans hz
    have hq : Function.Periodic.qParam h z ∈ Metric.ball (0:ℂ) r := by
      rw [mem_ball_zero_iff, Function.Periodic.norm_qParam]
      apply Real.exp_lt_exp.2
      apply div_lt_div_of_pos_right _ hh
      have := Real.pi_pos
      nlinarith
    have a := ((mem_SR _ _ _).1 (hS _ hq)).2
    have b := hs ⟨z, hz0⟩ (T1T.trans hz)
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz0]
    exact b.unique a
  · intro q hq
    have hq5 : q^5 ∈ Metric.ball (0:ℂ) r := by
      rw [mem_ball_zero_iff] at hq ⊢
      have r1 : r < 1 := by
        rw [← Real.exp_zero]
        apply Real.exp_lt_exp.2
        have := Real.pi_pos
        apply div_neg_of_neg_of_pos _ hh
        nlinarith [mul_pos this T1p]
      rw [norm_pow]
      have := pow_le_of_le_one (norm_nonneg q) (by linarith) (show 5 ≠ 0 by norm_num)
      linarith
    exact transfer q μ _ _ _ (hS q hq) (SR_expand q μ _ (hS _ hq5)) e1 e2

section exist
open PowerSeries

noncomputable def ex5 : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := PowerSeries.expand 5 (by norm_num)

noncomputable def HH (w V : PowerSeries ℚ) : PowerSeries ℚ :=
  w^5 * (1 + X * w) * (1 + 16 * (X^5 * V))^5 - V * (1 + X^5 * V)^5 * (1 + 16 * (X * w))

noncomputable def Ph (w : PowerSeries ℚ) : PowerSeries ℚ := w - C (1/5) * HH w (ex5 w)

lemma cc_ofNat (n : ℕ) [n.AtLeastTwo] : constantCoeff (OfNat.ofNat n : PowerSeries ℚ) = OfNat.ofNat n := map_ofNat _ n

lemma cc_ex5 (w : PowerSeries ℚ) : constantCoeff (ex5 w) = constantCoeff w := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  simp [ex5, PowerSeries.coeff_expand]

lemma ex5_X : ex5 X = X^5 := by simp [ex5]

lemma HH1 (w w' V : PowerSeries ℚ) : HH w V - HH w' V = (w - w') *
    ((1 + 16 * (X^5 * V))^5 * ((w^4 + w^3*w' + w^2*w'^2 + w*w'^3 + w'^4) +
      X * (w^5 + w^4*w' + w^3*w'^2 + w^2*w'^3 + w*w'^4 + w'^5)) - X * (16 * V * (1 + X^5 * V)^5)) := by
  unfold HH; ring

lemma HH2 (w V V' : PowerSeries ℚ) : ∃ B, HH w V - HH w V' = (V - V') * B := by
  have a : (V - V') ∣ (1 + 16 * (X^5 * V))^5 - (1 + 16 * (X^5 * V'))^5 :=
    dvd_trans ⟨16 * X^5, by ring⟩ (sub_dvd_pow_sub_pow _ _ 5)
  have b : (V - V') ∣ (1 + X^5 * V)^5 - (1 + X^5 * V')^5 :=
    dvd_trans ⟨X^5, by ring⟩ (sub_dvd_pow_sub_pow _ _ 5)
  obtain ⟨A, hA⟩ := a
  obtain ⟨B, hB⟩ := b
  refine ⟨w^5 * (1 + X * w) * A - (1 + 16 * (X * w)) * ((1 + X^5 * V)^5 + V' * B), ?_⟩
  unfold HH
  linear_combination w^5 * (1 + X * w) * hA - (1 + 16 * (X * w)) * V' * hB

lemma contr (n : ℕ) (hn : 1 ≤ n) (w w' : PowerSeries ℚ) (h1 : constantCoeff w = 1) (h1' : constantCoeff w' = 1)
    (h : X^n ∣ w - w') : X^(n+1) ∣ Ph w - Ph w' := by
  obtain ⟨B, hB⟩ := HH2 w' (ex5 w) (ex5 w')
  have hA := HH1 w w' (ex5 w)
  set A := ((1 + 16 * (X^5 * ex5 w))^5 * ((w^4 + w^3*w' + w^2*w'^2 + w*w'^3 + w'^4) +
      X * (w^5 + w^4*w' + w^3*w'^2 + w^2*w'^3 + w*w'^4 + w'^5)) - X * (16 * ex5 w * (1 + X^5 * ex5 w)^5)) with hAd
  have hAc : (X : PowerSeries ℚ) ∣ 1 - C (1/5) * A := by
    rw [X_dvd_iff, hAd]
    simp [h1, h1', cc_ex5]
    norm_num
  have he : X^(n+1) ∣ ex5 w - ex5 w' := by
    obtain ⟨d, hd⟩ := h
    rw [← map_sub, hd, map_mul, map_pow, ex5_X, ← pow_mul]
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  have e : Ph w - Ph w' = (w - w') * (1 - C (1/5) * A) - (ex5 w - ex5 w') * (C (1/5) * B) := by
    unfold Ph
    linear_combination -C (1/5) * hA - C (1/5) * hB
  rw [e]
  refine dvd_sub ?_ (he.mul_right _)
  rw [pow_succ]
  exact mul_dvd_mul h hAc

lemma Ph_cc (w : PowerSeries ℚ) (h1 : constantCoeff w = 1) : constantCoeff (Ph w) = 1 := by
  unfold Ph HH
  simp [h1, cc_ex5]

lemma uniqueW (w w' : PowerSeries ℚ) (h1 : constantCoeff w = 1) (h1' : constantCoeff w' = 1)
    (h : HH w (ex5 w) = 0) (h' : HH w' (ex5 w') = 0) : w = w' := by
  have f : Ph w = w := by simp [Ph, h]
  have f' : Ph w' = w' := by simp [Ph, h']
  have : ∀ n : ℕ, X^(n+1) ∣ w - w' := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one, X_dvd_iff]; simp [h1, h1']
    | succ n ih =>
      have := contr (n+1) (by omega) w w' h1 h1' ih
      rwa [f, f'] at this
  rw [← sub_eq_zero]
  ext n
  exact X_pow_dvd_iff.1 (this n) n (by omega)

lemma existW : ∃ w : PowerSeries ℚ, constantCoeff w = 1 ∧ HH w (ex5 w) = 0 := by
  let s : ℕ → PowerSeries ℚ := fun k => Ph^[k] 1
  have ss : ∀ k, s (k+1) = Ph (s k) := fun k => Function.iterate_succ_apply' _ _ _
  have sc : ∀ k, constantCoeff (s k) = 1 := by
    intro k
    induction k with
    | zero => simp [s]
    | succ k ih => rw [ss]; exact Ph_cc _ ih
  have st : ∀ k, X^(k+1) ∣ s (k+1) - s k := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one, X_dvd_iff]; simp [sc]
    | succ k ih =>
      have := contr (k+1) (by omega) _ _ (sc _) (sc _) ih
      rwa [← ss, ← ss] at this
  have stab : ∀ n k, n ≤ k → coeff n (s k) = coeff n (s n) := by
    intro n k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have := X_pow_dvd_iff.1 (st k) n (by omega)
      rw [map_sub, sub_eq_zero] at this
      rw [this, ih]
  let w : PowerSeries ℚ := PowerSeries.mk fun n => coeff n (s n)
  have ws : ∀ k, X^(k+1) ∣ w - s k := by
    intro k
    rw [X_pow_dvd_iff]
    intro n hn
    simp only [w, map_sub, coeff_mk]
    rw [stab n k (by omega), sub_self]
  have wc : constantCoeff w = 1 := by
    have := ws 0
    rw [zero_add, pow_one, X_dvd_iff, map_sub, sc, sub_eq_zero] at this
    exact this
  have fix : Ph w = w := by
    rw [← sub_eq_zero]
    ext n
    have a := contr (n+1) (by omega) w (s n) wc (sc n) (ws n)
    have b := ws (n+1)
    rw [ss] at b
    have := dvd_sub a b
    rw [show Ph w - Ph (s n) - (w - Ph (s n)) = Ph w - w by ring] at this
    exact X_pow_dvd_iff.1 this n (by omega)
  refine ⟨w, wc, ?_⟩
  have : C (1/5 : ℚ) * HH w (ex5 w) = 0 := by unfold Ph at fix; linear_combination -fix
  rcases mul_eq_zero.1 this with h | h
  · exfalso
    have := congrArg constantCoeff h
    simp at this
  · exact h

lemma y_ne (w : PowerSeries ℚ) : (1 + 4 * (X * (4 * w)) : PowerSeries ℚ) ≠ 0 := by
  intro hc
  have := congrArg constantCoeff hc
  simp at this

lemma toHH (w μ : PowerSeries ℚ) (h2 : μ * (1 + 4 * (X * (4 * w))) ^ 5 = (X * (4 * w)) * (4 + X * (4 * w)) ^ 5) :
    ex5 μ * (1 + 4 * (X * (4 * w))) = (X * (4 * w)) ^ 5 * (4 + X * (4 * w)) ↔ HH w (ex5 w) = 0 := by
  have h5 := congrArg ex5 h2
  simp only [map_mul, map_pow, map_add, map_one, map_ofNat, ex5_X] at h5
  have y5 : (1 + 4 * (X^5 * (4 * ex5 w)) : PowerSeries ℚ) ≠ 0 := by
    intro hc
    have := congrArg constantCoeff hc
    simp at this
  have x5 : (4^6 * X^5 : PowerSeries ℚ) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ X_ne_zero)
    intro hc
    have := congrArg constantCoeff hc
    rw [cc_ofNat] at this
    simp at this
  constructor
  · intro h3
    apply mul_left_cancel₀ x5
    unfold HH
    linear_combination (-(1 + 4 * (X^5 * (4 * ex5 w)))^5) * h3 + (1 + 4 * (X * (4 * w))) * h5
  · intro h
    apply mul_right_cancel₀ (pow_ne_zero 5 y5)
    unfold HH at h
    linear_combination (-(4^6 * X^5)) * h + (1 + 4 * (X * (4 * w))) * h5

theorem exuniq : ∃! x : PowerSeries ℚ × PowerSeries ℚ, Defines x.1 x.2 := by
  obtain ⟨w, wc, hw⟩ := existW
  have Yu : (1 + 4 * (X * (4 * w)) : PowerSeries ℚ)⁻¹ * (1 + 4 * (X * (4 * w))) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp)
  set y := (1 + 4 * (X * (4 * w)) : PowerSeries ℚ)⁻¹
  have h2 : (X * (4 * w)) * (4 + X * (4 * w)) ^ 5 * y^5 * (1 + 4 * (X * (4 * w))) ^ 5 =
      (X * (4 * w)) * (4 + X * (4 * w)) ^ 5 := by
    rw [mul_assoc, ← mul_pow, Yu, one_pow, mul_one]
  refine ⟨(X * (4 * w), (X * (4 * w)) * (4 + X * (4 * w)) ^ 5 * y^5), ⟨?_, ?_, h2, (toHH w _ h2).2 hw⟩, ?_⟩
  · simp
  · rw [show (1:ℕ) = 0 + 1 from rfl, coeff_succ_X_mul]
    simp [wc]
    exact map_ofNat _ 4
  · rintro ⟨p, μ⟩ ⟨a0, a1, a2, a3⟩
    simp only at a0 a1 a2 a3
    obtain ⟨s, rfl⟩ := X_dvd_iff.2 (show constantCoeff p = 0 by simpa using a0)
    have c4 : (4 : PowerSeries ℚ) * C (1/4) = 1 := by
      rw [show (4 : PowerSeries ℚ) = C 4 from (map_ofNat C 4).symm, ← map_mul]; norm_num
    have sv : s = 4 * (C (1/4) * s) := by rw [← mul_assoc, c4, one_mul]
    have s0 : constantCoeff s = 4 := by simpa [coeff_succ_X_mul] using a1
    set v := C (1/4) * s with hv
    have vc : constantCoeff v = 1 := by rw [hv, map_mul, s0]; simp
    rw [sv] at a2 a3 ⊢
    have := uniqueW v w vc wc ((toHH v μ a2).1 a3) hw
    rw [this] at a2 ⊢
    congr 1
    exact mul_right_cancel₀ (pow_ne_zero 5 (y_ne w)) (a2.trans h2.symm)

end exist

end OMA.P_mo_50804_c2

theorem OMA.solution : type_of% @OMA.S_mo_50804_c2.main := by
  refine ⟨OMA.P_mo_50804_c2.exuniq, ?_⟩
  rintro p μ hd ⟨F, h, T, hh, ⟨hF, -⟩, hs⟩
  exact OMA.P_mo_50804_c2.nomod p μ hd F h T hh hF hs
