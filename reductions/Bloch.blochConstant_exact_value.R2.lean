import FormalConjectures.Wikipedia.Bloch
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Real.Pi.Bounds

-- Credit: @bigdegenenergy
namespace OMA.R_Bloch_blochConstant_exact_value_R2

open Set Metric

/-- A normalized univalent map onto a convex image contains a centered schlicht half-disk
(where the radius is one half). -/
def H1 : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
    InjOn f (ball 0 1) → Convex ℝ (f '' ball 0 1) →
    ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ f '' S = ball (f 0) (1 / 2) ∧ InjOn f S

/-- The remaining extremal problem excludes convex-univalent maps. -/
def H2 : Prop :=
  sSup {r : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
      (¬ InjOn f (ball 0 1) ∨ ¬ Convex ℝ (f '' ball 0 1)) →
      ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x r ∧ InjOn f S} =
    Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
      (Real.Gamma (1 / 4) * Real.sqrt (1 + Real.sqrt 3))

lemma gamma_bound :
    Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
      (Real.Gamma (1 / 4) * Real.sqrt (1 + Real.sqrt 3)) < 1 / 2 := by
  have g (x : ℝ) (hx : 0 < x) : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have recG (x : ℝ) (hx : x ≠ 0) := Real.Gamma_add_one hx
  have hconv := Real.convexOn_Gamma.2
  have h1 := hconv (x := (5 / 4 : ℝ)) (y := 9 / 4)
    (by norm_num) (by norm_num) (a := 11 / 12) (b := 1 / 12)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := hconv (x := (3 / 2 : ℝ)) (y := 2)
    (by norm_num) (by norm_num) (a := 1 / 6) (b := 5 / 6)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h1 h2
  rw [show (11 / 12 : ℝ) * (5 / 4) + 1 / 12 * (9 / 4) = 1 / 3 + 1 by norm_num,
    recG (1 / 3) (by norm_num), show (9 / 4 : ℝ) = 5 / 4 + 1 by norm_num,
    recG (5 / 4) (by norm_num), show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num,
    recG (1 / 4) (by norm_num)] at h1
  rw [show (1 / 6 : ℝ) * (3 / 2) + 5 / 6 * 2 = 11 / 12 + 1 by norm_num,
    recG (11 / 12) (by norm_num), show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    recG (1 / 2) (by norm_num), Real.Gamma_one_half_eq, Real.Gamma_two] at h2
  have hpi := Real.pi_lt_d2
  have hp := Real.sq_sqrt Real.pi_pos.le
  have hsπ : Real.sqrt Real.pi < 9 / 5 := by nlinarith [sq_nonneg (Real.sqrt Real.pi - 9 / 5)]
  have ha : Real.Gamma (1 / 3) ≤ (49 / 64) * Real.Gamma (1 / 4) := by linarith
  have hb : Real.Gamma (11 / 12) ≤ 59 / 55 := by linarith
  have hc : (33 / 20 : ℝ) < Real.sqrt (1 + Real.sqrt 3) := by
    have hh : (173 / 100 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    apply Real.lt_sqrt_of_sq_lt
    linarith
  have hg := g (1 / 4) (by norm_num)
  apply (div_lt_iff₀ (mul_pos hg (by positivity))).2
  have hu := mul_le_mul ha hb (g (11 / 12) (by norm_num)).le
    (mul_nonneg (by norm_num) hg.le)
  have hl := mul_lt_mul_of_pos_left hc hg
  linarith

lemma convex_univalent_case : H1 := by
  intro f hf hnorm hinj hconv
  let D : Set ℂ := ball 0 1
  have h0 : (0 : ℂ) ∈ D := mem_ball_self zero_lt_one
  have ho : IsOpen D := isOpen_ball
  have hd0 : HasDerivAt f 1 0 := by
    rw [← hnorm]
    exact ((hf 0 h0).differentiableAt (ho.mem_nhds h0)).hasDerivAt
  have hopen : IsOpen (f '' D) := by
    have ha := hf.analyticOnNhd ho
    rcases ha.is_constant_or_isOpen ((convex_ball (0 : ℂ) (1 : ℝ)).isPreconnected) with
      ⟨w, hw⟩ | hm
    · have he := (ho.mem_nhds h0 : D ∈ nhds (0 : ℂ))
      have he' : ∀ᶠ z in nhds (0 : ℂ), f z = w := Filter.mem_of_superset he hw
      have hconst : HasDerivAt f 0 0 :=
        (hasDerivAt_const (0 : ℂ) w).congr_of_eventuallyEq he'
      simpa [hd0.deriv] using hconst.deriv
    · exact hm D Subset.rfl ho
  have hball : ball (f 0) (1 / 2) ⊆ f '' D := by
    intro w hw
    by_contra hout
    obtain ⟨L, hL⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) hconv hopen hout
    have hmul (v : ℂ) : L v = v * L 1 := by
      simpa [smul_eq_mul] using L.map_smul v (1 : ℂ)
    let d : ℝ := (L w).re - (L (f 0)).re
    have hsep (z : ℂ) (hz : z ∈ D) : (L (f z)).re < (L w).re :=
      hL (f z) ⟨z, hz, rfl⟩
    have hd : 0 < d := sub_pos.mpr (hsep 0 h0)
    let u : ℂ → ℂ := fun z => (f z - f 0) * L 1
    have hu (z : ℂ) (hz : z ∈ D) : (u z).re < d := by
      have h : u z = L (f z) - L (f 0) := by
        rw [hmul (f z), hmul (f 0)]
        exact sub_mul _ _ _
      rw [h, Complex.sub_re]
      exact sub_lt_sub_right (hsep z hz) _
    have hu0 : u 0 = 0 := by simp [u]
    let c : ℂ := ((2 * d : ℝ) : ℂ)
    have hc : c.re = 2 * d := Complex.ofReal_re _
    have hci : c.im = 0 := Complex.ofReal_im _
    have hden (z : ℂ) (hz : z ∈ D) : c - u z ≠ 0 := by
      intro he
      have hre := congrArg Complex.re he
      simp only [Complex.sub_re, Complex.zero_re, hc] at hre
      linarith [hu z hz]
    let g : ℂ → ℂ := fun z => u z / (c - u z)
    have hg0 : g 0 = 0 := by simp [g, hu0]
    have hud : DifferentiableOn ℂ u D := (hf.sub_const _).mul_const _
    have hgd : DifferentiableOn ℂ g D := hud.div (hud.const_sub _) hden
    have hmap : MapsTo g D (closedBall (g 0) 1) := by
      intro z hz
      rw [hg0, mem_closedBall, dist_zero_right]
      change ‖u z / (c - u z)‖ ≤ 1
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hden z hz)), one_mul]
      have hsq : Complex.normSq (u z) ≤ Complex.normSq (c - u z) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hc, hci]
        nlinarith [mul_pos hd (sub_pos.mpr (hu z hz))]
      have hs (v : ℂ) : Real.sqrt (Complex.normSq v) = ‖v‖ := by
        rw [← Complex.norm_mul_self_eq_normSq, ← pow_two, Real.sqrt_sq (norm_nonneg _)]
      simpa only [hs] using Real.sqrt_le_sqrt hsq
    have hud0 : HasDerivAt u (L 1) 0 := by
      simpa only [one_mul] using (hd0.sub_const (f 0)).mul_const (L 1)
    have hder : HasDerivAt g (L 1 / c) 0 := by
      have hh := hud0.div (hud0.const_sub c) (hden 0 h0)
      have hne : c ≠ 0 := by simpa [hu0] using hden 0 h0
      convert hh using 1 <;> try rfl
      simp only [hu0, sub_zero, zero_mul]
      field_simp
    have hsch := Complex.norm_deriv_le_one_of_mapsTo_ball hgd hmap zero_lt_one
    rw [hder.deriv, norm_div, div_le_iff₀, one_mul] at hsch
    · have hcn : ‖c‖ = 2 * d := by simp [c, hd.le]
      rw [hcn] at hsch
      have hdle : d ≤ ‖w - f 0‖ * ‖L 1‖ := by
        calc
          d = (L (w - f 0)).re := by simp [d, Complex.sub_re]
          _ ≤ ‖L (w - f 0)‖ := Complex.re_le_norm _
          _ = _ := by rw [hmul, norm_mul]
      have hlt : ‖w - f 0‖ < 1 / 2 := by simpa [dist_eq_norm] using hw
      have hLp : 0 < ‖L 1‖ := by
        by_contra hn
        have hz : ‖L 1‖ = 0 := le_antisymm (le_of_not_gt hn) (norm_nonneg _)
        simp only [hz, mul_zero] at hdle
        exact (not_le_of_gt hd) hdle
      linarith [mul_lt_mul_of_pos_right hlt hLp]
    · exact norm_pos_iff.mpr (by simpa [hu0] using hden 0 h0)
  refine ⟨D ∩ f ⁻¹' ball (f 0) (1 / 2), hf.continuousOn.isOpen_inter_preimage ho isOpen_ball,
    inter_subset_left, ?_, hinj.mono inter_subset_left⟩
  rw [image_inter_preimage, inter_eq_right.mpr hball]

-- Intersecting with the convex-univalent class does not remove any radius from
-- the complementary radius set: all its radii are already below one half.
theorem main : H1 → H2 → type_of% @Bloch.blochConstant_exact_value := by
  intro hconv hrest
  let T : Set ℝ := {r : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
    deriv f 0 = 1 → (¬ InjOn f (ball 0 1) ∨ ¬ Convex ℝ (f '' ball 0 1)) →
    ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x r ∧ InjOn f S}
  change sSup T = _ at hrest
  have hpos : 0 < sSup T := by
    rw [hrest]
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num)))
      (mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (by positivity))
  have hT : BddAbove T := by
    by_contra hn
    exact (ne_of_gt hpos) (Real.sSup_of_not_bddAbove hn)
  have heq : {r : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      deriv f 0 = 1 → ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧
        ∃ x, f '' S = ball x r ∧ InjOn f S} = T := by
    ext r
    constructor
    · intro hr f hd hnorm _
      exact hr f hd hnorm
    · intro hr f hd hnorm
      by_cases hi : InjOn f (ball 0 1)
      · by_cases hc : Convex ℝ (f '' ball 0 1)
        · obtain ⟨S, hS, hsub, him, hinj⟩ := hconv f hd hnorm hi hc
          have hr' : r ≤ 1 / 2 := (le_trans (le_csSup hT hr)
            (hrest.trans_lt gamma_bound).le)
          have hsmall : ball (f 0) r ⊆ f '' S := by
            rw [him]
            exact ball_subset_ball hr'
          refine ⟨S ∩ f ⁻¹' ball (f 0) r, ?_, fun z hz => hsub hz.1, f 0, ?_,
            hinj.mono inter_subset_left⟩
          · exact (hd.continuousOn.mono hsub).isOpen_inter_preimage hS isOpen_ball
          · rw [image_inter_preimage, inter_eq_right.mpr hsmall]
        · exact hr f hd hnorm (Or.inr hc)
      · exact hr f hd hnorm (Or.inl hi)
  unfold Bloch.blochConstant
  rw [heq, hrest]

end OMA.R_Bloch_blochConstant_exact_value_R2
