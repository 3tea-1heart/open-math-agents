import OMAReductions.R_mo_483282_R2

-- Credit: @bigdegenenergy

namespace OMA.R_mo_483282_R2_H2_R1

open OMA.S_mo_483282
open Set
open scoped ContDiff BigOperators Topology

def H1 : Prop :=
  ∀ f₀ f₁ f₂ f₃ : ℝ → ℝ,
    (∀ u, HasDerivAt f₀ (f₁ u) u) →
    (∀ u, HasDerivAt f₁ (f₂ u) u) →
    (∀ u, HasDerivAt f₂ (f₃ u) u) →
    (∀ u, DifferentiableAt ℝ f₃ u) →
    let q (p : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
        !![f₀ (p 1), 0, -p 2 * f₁ (p 1), 0;
           0, 0, 0, -(p 2)^2 * p 3 * f₃ (p 1) / 2;
           -p 2 * f₁ (p 1), 0, 0, 0;
           0, -(p 2)^2 * p 3 * f₃ (p 1) / 2, 0, -(p 2)^2 * f₂ (p 1) / 2]
    let raised (p : Point 4) (i j : Fin 4) : ℝ := q p (![1, 0, 2, 3] i) j
    let tr (p : Point 4) : ℝ := ∑ i, raised p i i
    ∀ p,
      (tr p)^2 = ∑ i, ∑ j, raised p i j * raised p j i ∧
      ∀ j, (∑ i, partialAt (fun y => raised y i j) p i) = partialAt tr p j

/--
The remaining step is a specified vacuum Cauchy extension in the normal
coordinate four. The tangential metric is constant and the full normal
derivative is prescribed. In particular, the extension need not search for
initial data, a symmetry, or the sign of the resulting Killing norm.

For positive centers t in coordinate one, use the null boost with scaled
coordinates U = (u - t) / t^2 and S = t^2 s. The boosted scalar profile becomes
a * exp (U / (1 + t * U)), with a = exp (-1 / t) / t^4. Thus the boosted data
are a single real analytic family near t = a = 0. Use Gaussian normal coordinates in direction four. The tangential Ricci
equations solve for the second normal derivatives, and the contracted
Bianchi identity propagates the checked scalar and momentum constraints.
Analytic Cauchy existence
with parameters and uniqueness give a common normal coordinate interval.
Subtract the flat member a = 0 before undoing the boost. At each center the
resulting difference has a factor exp (-1 / t) / t^8 times an analytic
function of the parameters and transverse coordinates. For positive centers,
uniqueness identifies the pulled-back metrics near the initial hypersurface.
Analytic continuation in the normal coordinate identifies them throughout
the common interval. This gives the flat
extension to nonpositive coordinate one.
-/
def H2 : Prop :=
  let f₀ : ℝ → ℝ := expNegInvGlue
  let f₁ : ℝ → ℝ := deriv f₀
  let f₂ : ℝ → ℝ := deriv f₁
  let f₃ : ℝ → ℝ := deriv f₂
  let q (p : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
    !![f₀ (p 1), 0, -p 2 * f₁ (p 1), 0;
       0, 0, 0, -(p 2)^2 * p 3 * f₃ (p 1) / 2;
       -p 2 * f₁ (p 1), 0, 0, 0;
       0, -(p 2)^2 * p 3 * f₃ (p 1) / 2, 0, -(p 2)^2 * f₂ (p 1) / 2]
  let flat : Matrix (Fin 5) (Fin 5) ℝ :=
    !![0, 1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
  let raised (p : Point 4) (i j : Fin 4) : ℝ := q p (![1, 0, 2, 3] i) j
  let tr (p : Point 4) : ℝ := ∑ i, raised p i i
  (∀ p, (tr p)^2 = ∑ i, ∑ j, raised p i j * raised p j i ∧
    ∀ j, (∑ i, partialAt (fun y => raised y i j) p i) = partialAt tr p j) →
  ∃ (r : ℝ) (_ : 0 < r) (g : Coefficients 5),
    let B := Metric.ball (0 : Point 5) r
    (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) B) ∧
    (∀ x ∈ B, IndexOne 4 (g x)) ∧
    (∀ x ∈ B, ∀ i j, partialAt (fun y => g y i j) x 0 = 0) ∧
    (∀ x ∈ B, ∀ i j,
      let Γ := christoffel g
      (∑ k, (partialAt (fun y => Γ y k i j) x k -
        partialAt (fun y => Γ y k k j) x i +
        ∑ l, (Γ x k k l * Γ x l i j - Γ x k i l * Γ x l k j))) = 0) ∧
    (∀ x ∈ B, x 1 < 0 → g x = flat) ∧
    ∀ x ∈ B, x 4 = 0 →
      g x = flat ∧
      ∀ i j : Fin 4,
        partialAt (fun y => g y i.castSucc j.castSucc) x 4 =
          2 * q (fun k => x k.castSucc) i j

theorem main : H1 → H2 → OMA.R_mo_483282_R2.H2 := by
  intro hc he
  let flat : Matrix (Fin 5) (Fin 5) ℝ :=
    !![0, 1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
  let f₀ : ℝ → ℝ := expNegInvGlue
  let f₁ : ℝ → ℝ := deriv f₀
  let f₂ : ℝ → ℝ := deriv f₁
  let f₃ : ℝ → ℝ := deriv f₂
  have h₀ : ContDiff ℝ ∞ f₀ := expNegInvGlue.contDiff
  have h₁ : ContDiff ℝ ∞ f₁ := (contDiff_infty_iff_deriv.mp h₀).2
  have h₂ : ContDiff ℝ ∞ f₂ := (contDiff_infty_iff_deriv.mp h₁).2
  have h₃ : ContDiff ℝ ∞ f₃ := (contDiff_infty_iff_deriv.mp h₂).2
  obtain ⟨r, hr, g, hs, hi, hk, hv, hf, hd⟩ :=
    he (hc f₀ f₁ f₂ f₃
      (fun u => ((h₀.differentiable (by simp)) u).hasDerivAt)
      (fun u => ((h₁.differentiable (by simp)) u).hasDerivAt)
      (fun u => ((h₂.differentiable (by simp)) u).hasDerivAt)
      (h₃.differentiable (by simp)))
  refine ⟨4, by decide, r, hr, g, hs, hi, hk, hv, ?_, ?_⟩
  · let B := Metric.ball (0 : Point 5) r
    let S : Set (Point 5) := B ∩ {x | x 1 < 0}
    have hel : Continuous (fun x : Point 5 => x 1) := continuous_apply 1
    have ho : IsOpen S := Metric.isOpen_ball.inter (isOpen_lt hel continuous_const)
    have hS : IsPreconnected S := by
      apply Convex.isPreconnected
      apply (convex_ball _ _).inter
      apply convex_halfSpace_lt (𝕜 := ℝ)
      exact (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 1).isLinear
    have hn (δ : ℝ) (hδ : 0 < δ) (hδr : δ < r) :
        (Pi.single (1 : Fin 5) (-δ) : Point 5) ∈ S := by
      refine ⟨?_, ?_⟩
      · simpa [B, Metric.mem_ball, dist_zero_right, Pi.norm_single, abs_of_pos hδ]
      · simpa using neg_neg_of_pos hδ
    refine ⟨S, ho, hS, inter_subset_left, ?_, ?_, S, ho, ?_, Subset.rfl, ?_⟩
    · apply Metric.mem_closure_iff.mpr
      intro ε hε
      let δ := min r ε / 2
      have hp : 0 < δ := half_pos (lt_min hr hε)
      have hlt : δ < min r ε := half_lt_self (lt_min hr hε)
      refine ⟨Pi.single 1 (-δ), hn δ hp (hlt.trans_le (min_le_left _ _)), ?_⟩
      simpa [dist_zero_left, Pi.norm_single, abs_of_pos hp] using
        hlt.trans_le (min_le_right r ε)
    · intro i j x hx
      refine (analyticAt_const (v := flat i j)).congr ?_
      filter_upwards [ho.mem_nhds hx] with y hy
      rw [hf y hy.1 hy.2]
    · exact ⟨Pi.single 1 (-(r / 2)), hn _ (half_pos hr) (half_lt_self hr)⟩
    · intro x hx
      rw [hf x hx.1 hx.2]
      rfl
  · intro N hoN h0N
    let B := Metric.ball (0 : Point 5) r
    let V := N ∩ B
    have hV : IsOpen V := hoN.inter Metric.isOpen_ball
    have h0V : (0 : Point 5) ∈ V := ⟨h0N, Metric.mem_ball_self hr⟩
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV 0 h0V
    let p : Point 5 := Pi.single 1 (ε / 2)
    have hp : p ∈ V := hεV (by
      simpa [p, Metric.mem_ball, dist_zero_right, Pi.norm_single, abs_of_pos hε]
        using half_lt_self hε)
    have hp4 : p 4 = 0 := by simp [p, Pi.single_eq_of_ne]
    have hp1 : 0 < p 1 := by simpa [p] using half_pos hε
    have hpv := hd p hp.2 hp4
    have hgz : g p 0 0 = 0 := by rw [hpv.1]; rfl
    have hgd : 0 < partialAt (fun y => g y 0 0) p 4 := by
      have h := hpv.2 0 0
      change partialAt (fun y => g y 0 0) p 4 = 2 * expNegInvGlue (p 1) at h
      rw [h]
      exact mul_pos (by norm_num) (expNegInvGlue.pos_of_pos hp1)
    let W := V ∩ (fun y => g y 0 0) ⁻¹' Ioi 0
    have hW : IsOpen W :=
      ((hs 0 0).continuousOn.mono (inter_subset_right : V ⊆ B)).isOpen_inter_preimage
        hV isOpen_Ioi
    refine ⟨W, hW, ?_, inter_subset_left, Or.inr (fun x hx => hx.2)⟩
    by_contra hne
    have hw : IsMaxOn (fun y => g y 0 0) V p := by
      intro y hy
      change g y 0 0 ≤ g p 0 0
      rw [hgz]
      exact le_of_not_gt (fun h => hne ⟨y, hy, h⟩)
    have hz := (hw.isLocalMax (hV.mem_nhds hp)).fderiv_eq_zero
    simp [partialAt, hz] at hgd

end OMA.R_mo_483282_R2_H2_R1
