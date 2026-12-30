import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]     (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), E.Δ ≤ 0 → (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →     ∃ a : ℕ, meromorphicOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = (a : WithTop ℤ)

namespace OMA.BSDOrderAux

/-- Every Euler factor of a Weierstrass curve at a discrete valuation ring is a multiplicative
arithmetic function. When the residue field is infinite its cardinality is the junk value `0`
and the factor is the constant series `1`. -/
lemma localEulerFactor_isMultiplicative (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : (W.localEulerFactor R).IsMultiplicative := by
  have hc : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
    first
      | (simp [WeierstrassCurve.localPowerSeries]; done)
      | (unfold WeierstrassCurve.localPowerSeries
         rw [PowerSeries.constantCoeff_invOfUnit]
         simp)
  unfold WeierstrassCurve.localEulerFactor
  by_cases hq : IsPrimePow (Nat.card (IsLocalRing.ResidueField R))
  · exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hq _ hc
  · have h1 : ¬ 1 < Nat.card (IsLocalRing.ResidueField R) := by
      intro h1
      apply hq
      haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
      letI := Fintype.ofFinite (IsLocalRing.ResidueField R)
      rw [Nat.card_eq_fintype_card]
      exact Fintype.isPrimePow_card_of_field
    have h2 : ArithmeticFunction.ofPowerSeries (Nat.card (IsLocalRing.ResidueField R))
        (W.localPowerSeries R) = 1 := by
      first
        | (simp [ArithmeticFunction.ofPowerSeries, h1, hc]; done)
        | (ext n; simp [ArithmeticFunction.ofPowerSeries, h1, hc]; done)
        | (show dite (1 < Nat.card (IsLocalRing.ResidueField R)) _ _ = (1 : ArithmeticFunction ℤ)
           rw [dif_neg h1, hc, map_one])
    rw [h2]
    exact ArithmeticFunction.isMultiplicative_one

/-- The first Dirichlet coefficient of the L-function of a Weierstrass curve over `ℚ` is `1`. -/
lemma LFunction_one (E : WeierstrassCurve ℚ) : E.LFunction 1 = 1 := by
  have h : (E.LFunction).IsMultiplicative := by
    unfold WeierstrassCurve.LFunction
    refine ArithmeticFunction.isMultiplicative_eulerProduct _ (fun p => ?_)
    exact localEulerFactor_isMultiplicative _ _
  exact h.1

/-- Uniqueness for Dirichlet series: if `∑ a n / n ^ s` sums to `0` for every `s` with
`2 < re s`, then `a 1 = 0`. -/
lemma coeff_one_eq_zero_of_hasSum_zero (a : ℕ → ℂ)
    (h : ∀ s : ℂ, 2 < s.re → HasSum (fun n : ℕ => a n / (n : ℂ) ^ s) 0) : a 1 = 0 := by
  have hterm : ∀ s : ℂ, 2 < s.re → HasSum (LSeries.term a s) 0 := by
    intro s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    have he : LSeries.term a s = fun n : ℕ => a n / (n : ℂ) ^ s := by
      funext n
      exact LSeries.term_of_ne_zero' hs0 a n
    rw [he]
    exact h s hs
  have hev : Filter.EventuallyEq Filter.atTop (fun x : ℝ => LSeries a (x : ℂ)) 0 := by
    filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with x hx
    have hx' : 2 < ((x : ℂ)).re := by
      rw [Complex.ofReal_re]
      exact hx
    exact (hterm x hx').tsum_eq
  rcases LSeries_eventually_eq_zero_iff'.mp hev with h0 | htop
  · exact h0 1 one_ne_zero
  · exfalso
    have hx' : 2 < (((3 : ℝ) : ℂ)).re := by
      rw [Complex.ofReal_re]
      norm_num
    have hsm : LSeriesSummable a ((3 : ℝ) : ℂ) := (hterm _ hx').summable
    have hle := hsm.abscissaOfAbsConv_le
    rw [htop] at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)

/-- The L-function of a weight two cusp form on `Γ₀(N)` whose `q`-expansion carries the
Dirichlet coefficients of a Weierstrass curve over `ℚ` is entire and not identically zero,
so its order at `1` is a natural number. -/
theorem order_isNat (E : WeierstrassCurve.Affine ℚ) (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hcoef : ∀ n : ℕ, 1 ≤ n →
      (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) :
    ∃ a : ℕ, meromorphicOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1
      = (a : WithTop ℤ) := by
  have hdiff : Differentiable ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) :=
    CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f
  have han : ∀ z, AnalyticAt ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) z :=
    fun z => hdiff.analyticAt z
  have hne : analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ ⊤ := by
    intro htop
    have hzero : ModularForm.L (two_pos : (0 : ℤ) < 2) f = 0 :=
      (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (1 : ℂ) han).mp htop
    have hw : Subgroup.strictWidthInfty
        ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) = 1 := by
      first
        | exact CongruenceSubgroup.strictWidthInfty_Gamma0 N
        | (simp; done)
    have hsum : ∀ s : ℂ, 2 < s.re →
        HasSum (fun n : ℕ =>
          (UpperHalfPlane.qExpansion (1 : ℝ) f).coeff n / (n : ℂ) ^ s) 0 := by
      intro s hs
      have hs' : ((2 : ℤ) : ℝ) / 2 + 1 < s.re := by
        first
          | (push_cast; linarith)
          | (norm_num; linarith)
          | (norm_num; exact hs)
      have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f hs'
      have hz : ModularForm.L (two_pos : (0 : ℤ) < 2) f s = 0 := congrFun hzero s
      first
        | (rw [hz, mul_zero, hw] at h; exact h)
        | (simp only [hz, mul_zero, hw] at h; exact h)
        | (simpa [hz, hw] using h)
    have h1 : (UpperHalfPlane.qExpansion (1 : ℝ) f).coeff 1 = 0 :=
      coeff_one_eq_zero_of_hasSum_zero
        (fun n : ℕ => (UpperHalfPlane.qExpansion (1 : ℝ) f).coeff n) hsum
    have hE : E.LFunction 1 = 1 := LFunction_one E
    have h2 : ((E.LFunction 1 : ℤ) : ℂ) = 0 := (hcoef 1 le_rfl).symm.trans h1
    first
      | (rw [hE] at h2; norm_num at h2; done)
      | (simp [hE] at h2; done)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  refine ⟨m, ?_⟩
  rw [(han 1).meromorphicOrderAt_eq, ← hm]
  all_goals first
    | rfl
    | simp

end OMA.BSDOrderAux

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro E _ N _ f _ hcoef
  exact OMA.BSDOrderAux.order_isNat E N f hcoef
