import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R2

-- Reduction NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R1.H2.R2.H2.R1 of step NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R1.H2.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R2_H2_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian NNReal

/-!
A two-sample kinetic energy criterion for the terminal bound.

E denotes the squared L² norm of velocity on the unit cell, Y its
Dirichlet energy, and Z one plus the squared L² norms of velocity and
Laplacian. Only open time intervals occur in the differential estimates.
No value or derivative at the terminal time T is needed.

H1 and H2 are separate differential estimates. The expected route to H1
is the energy identity and a cubic enstrophy bound. For H2 one can
differentiate twice, cancel transport and pressure, and interpolate the
L⁴ norms of second derivatives between L² and L⁶. H3 is purely spatial:
compare the operator and Hilbert-Schmidt norms, then integrate by parts
on the periodic cell. The comparison with the Laplacian is integral.

H4 is the critical remaining smallness question. It involves only
kinetic energy at two times, and requires no bound on any derivative.
Writing h = T-s, the mean value theorem gives
  E(s) - E(s+h/2) = h Y(z)
at some interior z. Take A equal to the cubic growth constant C in H1.
H4 gives 2 C h Y(z)² < 1, leaving room to replace Y by Y + e with e > 0.
The derivative of (Y+e)⁻² is bounded below by -2 C. Its positive margin
persists until T, proving a uniform bound for Y² even when Y has zeros.
Apply the mean value theorem to log Z to obtain one common time and
bound for all centers and orders.

All four inputs are open here. This implication concerns the unforced
viscosity-one estimate on the specified half-open time interval.
-/

private lemma slope_identity {T s t : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Ioo 0 T, HasDerivAt f (g x) x)
    (hs : 0 < s) (hst : s < t) (ht : t < T) :
    ∃ x ∈ Ioo s t, f t - f s = g x * (t-s) := by
  have hc : ContinuousOn f (Icc s t) := by
    intro x hx
    exact (hd x ⟨hs.trans_le hx.1,hx.2.trans_lt ht⟩).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f g hst hc
    fun x h => hd x ⟨hs.trans h.1,h.2.trans ht⟩
  exact ⟨x,hx,((eq_div_iff (by linarith : t-s ≠ 0)).mp he).symm⟩

private lemma midpoint_energy {T C s : ℝ} {K Y : ℝ → ℝ}
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt K (-2*Y t) t)
    (hs : s ∈ Ioo 0 T)
    (drop : 2*C*(K s-K ((s+T)/2))^2 < T-s) :
    ∃ z ∈ Ioo s T, Y z ^ 2 * (2*C*(T-s)) < 1 := by
  have h := hs.2
  obtain ⟨z,hz,he⟩ := slope_identity (g:= fun x => -2*Y x) hd hs.1
    (show s < (s+T)/2 by linarith) (by linarith)
  have eq : K s-K ((s+T)/2) = Y z*(T-s) := by linarith
  rw [eq] at drop
  refine ⟨z,⟨hz.1,hz.2.trans (by linarith)⟩,?_⟩
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ T-s by linarith)
  linarith

private lemma inv_derivative {C e t : ℝ} {Y : ℝ → ℝ}
    (hc : 0 < C) (he : 0 < e) (hy : 0 ≤ Y t) (hd : DifferentiableAt ℝ Y t)
    (hdle : deriv Y t ≤ C*(Y t)^3) :
    HasDerivAt (fun x => 1/(Y x+e)^2) (-2*deriv Y t / (Y t+e)^3) t ∧
    -2*C ≤ -2*deriv Y t / (Y t+e)^3 := by
  have hp : 0 < Y t+e := by positivity
  constructor
  · have h := (((hd.hasDerivAt.add_const e).pow 2).inv (by change (Y t+e)^2 ≠ 0;positivity))
    simp only [Pi.pow_apply,Nat.cast_ofNat,show 2-1=1 by decide,pow_one] at h
    have eq : -(2*(Y t+e)*deriv Y t) / ((Y t+e)^2)^2 = -2*deriv Y t / (Y t+e)^3 := by
      field_simp
    rw [← eq]
    simpa only [one_div,Pi.pow_def,Pi.inv_def] using h
  · rw [le_div_iff₀ (by positivity : 0 < (Y t+e)^3)]
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hy (by linarith : Y t ≤ Y t+e) 3) hc.le
    linarith

private lemma tail_bound {T C s z : ℝ} {Y : ℝ → ℝ}
    (hc : 0 < C) (hs : s ∈ Ioo 0 T) (hz : z ∈ Ioo s T)
    (hy : ∀ t ∈ Ioo 0 T, 0 ≤ Y t ∧ DifferentiableAt ℝ Y t ∧ deriv Y t ≤ C*(Y t)^3)
    (small : Y z ^ 2 * (2*C*(T-s)) < 1) :
    ∃ M : ℝ, ∀ t ∈ Ico z T, (Y t)^2 ≤ M := by
  have hz0 := hs.1.trans hz.1
  have hyz := (hy z ⟨hz0,hz.2⟩).1
  have hp : 0 < 2*C*(T-s) := mul_pos (by positivity) (sub_pos.mpr hs.2)
  have lt : Y z < Real.sqrt (1/(2*C*(T-s))) :=
    (Real.lt_sqrt hyz).mpr ((lt_div_iff₀ hp).mpr small)
  obtain ⟨w,hw,hw'⟩ := exists_between lt
  let e := w-Y z
  have he : 0 < e := sub_pos.mpr hw
  have hden : 2*C*(T-s) < 1/(Y z+e)^2 := by
    have hww := (lt_div_iff₀ hp).mp ((Real.lt_sqrt (hyz.trans hw.le)).mp hw')
    rw [show Y z+e=w by unfold e;ring]
    exact (lt_div_iff₀ (pow_pos (hyz.trans_lt hw) _)).mpr (by rwa [mul_comm])
  let D := 1/(Y z+e)^2-2*C*(T-s)
  have hd : 0 < D := sub_pos.mpr hden
  refine ⟨1/D,?_⟩
  intro t ht
  have ht0 := hz0.trans_le ht.1
  have hyt := (hy t ⟨ht0,ht.2⟩).1
  have hb : D ≤ 1/(Y t+e)^2 := by
    unfold D
    rcases ht.1.eq_or_lt with h|h
    · rw [h]
      exact sub_le_self _ hp.le
    have aux (x : ℝ) (hx : x ∈ Ioo 0 T) :=
      inv_derivative hc he (hy x hx).1 (hy x hx).2.1 (hy x hx).2.2
    obtain ⟨x,hx,eq⟩ := slope_identity (f:=fun x => 1/(Y x+e)^2)
      (g:=fun x => -2*deriv Y x / (Y x+e)^3) (fun x hx => (aux x hx).1) hz0 h ht.2
    have p := (aux x ⟨hz0.trans hx.1,hx.2.trans ht.2⟩).2
    have bd := mul_le_mul_of_nonneg_right p (sub_nonneg.mpr ht.1)
    have hr := mul_le_mul_of_nonneg_left (show t-z ≤ T-s by linarith [hz.1,ht.2]) hc.le
    linarith
  have hlt := (le_div_iff₀ (by positivity : 0 < (Y t+e)^2)).mp hb
  apply le_trans (pow_le_pow_left₀ hyt (show Y t ≤ Y t+e by linarith) 2)
  exact (le_div_iff₀ hd).mpr (by rwa [mul_comm])

private lemma higher_bound {T M z C : ℝ} {Y Z : ℝ → ℝ}
    (hc : 0 < C) (hz : z ∈ Ioo 0 T)
    (hZ : ∀ t ∈ Ioo 0 T, 0 < Z t ∧ DifferentiableAt ℝ Z t ∧ deriv Z t ≤ C*(Y t)^2*Z t)
    (hY : ∀ t ∈ Ico z T, (Y t)^2 ≤ M) :
    ∃ B : ℝ≥0, ∀ t ∈ Ico z T, Z t ≤ (B:ℝ) := by
  have hm : 0 ≤ M := (sq_nonneg _).trans (hY z ⟨le_rfl,hz.2⟩)
  refine ⟨⟨Real.exp (Real.log (Z z) + C*M*(T-z)),(Real.exp_pos _).le⟩,?_⟩
  intro t ht
  apply (Real.log_le_iff_le_exp (hZ t ⟨hz.1.trans_le ht.1,ht.2⟩).1).mp
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hz.2.le))
  obtain ⟨x,hx,eq⟩ := slope_identity (f:=fun t => Real.log (Z t))
    (g:=fun t => deriv Z t / Z t)
    (fun t ht => (hZ t ht).2.1.hasDerivAt.log (hZ t ht).1.ne') hz.1 h ht.2
  have hxT := hx.2.trans ht.2
  obtain ⟨pos,_,le⟩ := hZ x ⟨hz.1.trans hx.1,hxT⟩
  have h1 : deriv Z x/Z x ≤ C*M :=
    ((div_le_iff₀ pos).mpr le).trans (mul_le_mul_of_nonneg_left (hY x ⟨hx.1.le,hxT⟩) hc.le)
  have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr ht.1)
  have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le z)
    (show 0 ≤ C*M by positivity)
  linarith

/-- Kinetic energy dissipation and the cubic differential inequality for enstrophy. -/
def H1 : Prop := ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0:ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
    ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x) ∧
      (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
      ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
    let K := {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0:ℝ) 1}
    let E := fun t : ℝ => ∫ x in K, ‖v x t‖^2
    let Y := fun t : ℝ => -(∫ x in K, inner ℝ (v x t) (Δ (v · t) x))
    ∃ C > (0:ℝ), ∀ t ∈ Ioo 0 T, HasDerivAt E (-2*Y t) t ∧
      0 ≤ Y t ∧ DifferentiableAt ℝ Y t ∧ deriv Y t ≤ C*(Y t)^3

/-- Growth estimate after two spatial differentiations. -/
def H2 : Prop := ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0:ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
    ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x) ∧
      (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
      ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
    let K := {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0:ℝ) 1}
    let Y := fun t : ℝ => -(∫ x in K, inner ℝ (v x t) (Δ (v · t) x))
    let Z := fun t : ℝ => 1 + ∫ x in K, ‖v x t‖^2 + ‖Δ (v · t) x‖^2
    ∃ D > (0:ℝ), ∀ t ∈ Ioo 0 T,
      0 < Z t ∧ DifferentiableAt ℝ Z t ∧ deriv Z t ≤ D*(Y t)^2*Z t

/-- Static comparison for a single smooth periodic field, with no evolution equation. -/
def H3 : Prop := ∀ w : ℝ³ → ℝ³, ContDiff ℝ ∞ w → IsOnePeriodic w →
    let K := {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0:ℝ) 1}
    ∀ m : ℕ, m ≤ 2 → ∀ a ∈ K,
      (∫ x in K ∩ Metric.ball a 1, ‖iteratedFDeriv ℝ m w x‖^2) ≤
        1 + ∫ x in K, ‖w x‖^2 + ‖Δ w x‖^2

/-- A small kinetic energy drop on one half of the remaining time interval. -/
def H4 : Prop := ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0:ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
    ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x) ∧
      (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
      ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
    let K := {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0:ℝ) 1}
    let E := fun t : ℝ => ∫ x in K, ‖v x t‖^2
    ∀ A > (0:ℝ), ∃ s ∈ Ioo 0 T, 2*A*(E s-E ((s+T)/2))^2 < T-s

theorem main : H1 → H2 → H3 → H4 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4 u₀ hu T hT v p hflow
  let K := {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0:ℝ) 1}
  let E := fun t : ℝ => ∫ x in K, ‖v x t‖^2
  let Y := fun t : ℝ => -(∫ x in K, inner ℝ (v x t) (Δ (v · t) x))
  let Z := fun t : ℝ => 1 + ∫ x in K, ‖v x t‖^2 + ‖Δ (v · t) x‖^2
  obtain ⟨C,hc,hc'⟩ := h1 u₀ hu T hT v p hflow
  obtain ⟨D,hd,hd'⟩ := h2 u₀ hu T hT v p hflow
  obtain ⟨s,hs,hdrop⟩ := h4 u₀ hu T hT v p hflow C hc
  obtain ⟨z,hz,small⟩ := midpoint_energy (K:=E) (Y:=Y) (C:=C)
    (fun t ht => (hc' t ht).1) hs hdrop
  obtain ⟨M,hM⟩ := tail_bound (Y:=Y) hc hs hz (fun t ht => (hc' t ht).2) small
  obtain ⟨B,hB⟩ := higher_bound (Z:=Z) hd ⟨hs.1.trans hz.1,hz.2⟩ hd' hM
  intro _ m hm a ha
  refine ⟨1,one_pos,z,hz.2,B,?_⟩
  intro t ht hzt
  have hv : ContDiff ℝ ∞ (v · t) := by
    have hh := hflow.2.2.2.1
    exact hh.comp_contDiff (f:=fun x : ℝ³ => (x,t))
      (contDiff_id.prodMk contDiff_const) (fun x => ⟨mem_univ _,ht⟩)
  exact (h3 (v · t) hv (hflow.2.2.2.2.2.1 t ht) m hm a ha).trans (hB t ⟨hzt,ht.2⟩)

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R2_H2_R1
