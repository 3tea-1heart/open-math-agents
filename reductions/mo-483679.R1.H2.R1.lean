import OMAReductions.R_mo_483679_R1
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

-- Credit: @kumagi
/-!
An intrinsic fourth-order test for the stability step of MathOverflow 483679.
The input test will only use addition, multiplication and order on distances,
followed by a local infimum and equal-radius separated sums.
-/
namespace OMA.R_mo_483679_R1_H2_R1
open OMA.S_mo_483679 Bundle Manifold MeasureTheory Filter Set
open scoped Bundle ContDiff Manifold Topology

/-- Stability from the local polynomial defect at arbitrarily fine common packing scales. -/
def H1 : Prop :=
  ∀ q : ℝ, 3 / 2 < q →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M] (V : ℝ),
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : NegativeMetric (M := M),
      (let d : M → M → ℝ := riemannianDistance g.val
       let Q := fun p : M => {K : ℝ | 0 ≤ K ∧ ∃ r : ℝ, 0 < r ∧
          ∀ x y : M, d p x < r → d p y < r →
            ∃ m : M, d x m = d x y / 2 ∧ d y m = d x y / 2 ∧ ∀ z : M, d p z < r →
              let u := d x y / 2
              let v := d z m
              let w := d z x
              let t := d z y
              let P := fun b : ℝ => 12*b^2+b^4
              |P (u+v)+P (u-v)-P w-P t| ≤ K*((u+v)^4+(u-v)^4+w^4+t^4)}
       (∀ p : M, (Q p).Nonempty) ∧
        ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ρ < ε ∧ ∀ s : Finset M,
          (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ρ + ρ ≤ d x y) →
          (s.card : ℝ) * ρ^3 ≤ V ∧
            ∑ x ∈ s, ρ^3 * (sInf (Q x)) ^ q ≤ δ) →
      ∃ h : NegativeMetric (M := M), Relation.ReflTransGen negativeSegment g h ∧
        let d : M → M → ℝ := riemannianDistance h.val
        ∀ p : M, ∃ r : ℝ, 0 < r ∧ ∀ x y : M, d p x < r → d p y < r →
          ∃ m : M, d x m = d x y / 2 ∧ d y m = d x y / 2 ∧ ∀ z : M, d p z < r →
            2 * Real.cosh (d x y / 2) * Real.cosh (d z m) = Real.cosh (d z x) + Real.cosh (d z y)

/-- The coefficient in the normalized fourth-order error has no multiplicative loss. -/
def H2 : Prop := ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
    ∀ t : ℝ, |t| < r →
      |24 * (Real.cosh (a*t) - 1) / a^2 - (12*t^2+t^4)| ≤ (|a^2-1|+ε)*t^4

lemma cosh_four (t : ℝ) : ∃ z : ℝ, |z| ≤ |t| ∧
    24*(Real.cosh t - 1) = 12*t^2 + Real.cosh z*t^4 := by
  by_cases ht : 0 = t
  · subst t; exact ⟨0,le_rfl,by norm_num⟩
  obtain ⟨z,hz,eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) ht
    (Real.contDiff_cosh.contDiffOn)
  have hbound : |z| ≤ |t| := by
    rw [abs_le]
    have := neg_abs_le t
    have := le_abs_self t
    change min 0 t < z ∧ z < max 0 t at hz
    constructor <;> grind
  refine ⟨z,hbound,?_⟩
  have der (n : ℕ) :
      iteratedDerivWithin n Real.cosh (uIcc 0 t) 0 = iteratedDeriv n Real.cosh 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht)
      Real.contDiff_cosh.contDiffAt (by simp [uIcc])
  have one : iteratedDeriv 1 Real.cosh = Real.sinh := Real.iteratedDeriv_odd_cosh 0
  have two : iteratedDeriv 2 Real.cosh = Real.cosh := Real.iteratedDeriv_even_cosh 1
  have three : iteratedDeriv 3 Real.cosh = Real.sinh := Real.iteratedDeriv_odd_cosh 1
  have four : iteratedDeriv 4 Real.cosh = Real.cosh := Real.iteratedDeriv_even_cosh 2
  rw [taylor_within_apply] at eq
  simp only [der, smul_eq_mul] at eq
  norm_num [Finset.sum_range_succ, Nat.factorial, one,two,three,four] at eq
  linarith

theorem H2_holds : H2 := by
  intro a ha ε he
  obtain ⟨δ,hδ,close⟩ := Metric.continuousAt_iff.mp (Real.continuous_cosh.continuousAt
    (x := 0)) (ε/a^2) (by positivity)
  refine ⟨δ/a,by positivity,?_⟩
  intro t ht
  obtain ⟨z,hz,e⟩ := cosh_four (a*t)
  rw [abs_mul,abs_of_pos ha] at hz
  have small : |z| < δ := hz.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ ha).mp ht)
  have near := close (x := z) (by simpa [Real.dist_eq] using small)
  rw [Real.dist_eq, Real.cosh_zero] at near
  have lim : |a^2*Real.cosh z-1| ≤ |a^2-1|+ε := by
    rw [show a^2*Real.cosh z-1 = a^2-1 + (Real.cosh z-1)*a^2 by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg a)]
    exact add_le_add le_rfl ((lt_div_iff₀ (by positivity : 0 < a^2)).mp near).le
  rw [e,show (12*(a*t)^2+Real.cosh z*(a*t)^4)/a^2-(12*t^2+t^4) =
      (a^2*Real.cosh z-1)*t^4 by field_simp; ring,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^4)]
  exact mul_le_mul_of_nonneg_right lim (by positivity)

lemma edist_finite {X : Type} [PseudoEMetricSpace X] [PreconnectedSpace X] (x y : X) :
    edist x y ≠ ⊤ := by
  have cl : IsClopen (Metric.eball y ⊤) := by
    refine ⟨isOpen_compl_iff.mp ?_, Metric.isOpen_eball⟩
    apply EMetric.isOpen_iff.mpr
    intro z hz
    refine ⟨⊤,by simp,?_⟩
    intro w hw e
    apply hz
    change edist z y < ⊤
    apply lt_of_le_of_lt (edist_triangle z w y)
    rw [edist_comm z w]
    exact ENNReal.add_lt_top.mpr ⟨hw,e⟩
  have all := cl.eq_univ ⟨y,by simp⟩
  exact ne_of_lt (show x ∈ Metric.eball y ⊤ by rw [all]; trivial)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M] [ConnectedSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]

lemma dist_properties (g : SmoothMetric (M := M)) :
    let d := riemannianDistance g
    (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = d y x) ∧
      ∀ x y z, d x z ≤ d x y + d y z := by
  let : RiemannianBundle (fun p : M ↦ TangentSpace (𝓡 3) p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (𝓡 3) p) :=
    ⟨⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric (𝓡 3) M
  refine ⟨fun _ _ => ENNReal.toReal_nonneg,?_,?_⟩
  · intro x y
    change (edist x y).toReal = (edist y x).toReal
    rw [edist_comm]
  · intro x y z
    change (edist x z).toReal ≤ (edist x y).toReal + (edist y z).toReal
    rw [← ENNReal.toReal_add (edist_finite x y) (edist_finite y z)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨edist_finite x y,edist_finite y z⟩)
      (edist_triangle x y z)

/-- Compare two sums of coshes at one scale. -/
lemma one_side {a ε K r : ℝ} (ha : 0 < a) (hk : |a^2-1| ≤ K)
    (approx : ∀ t : ℝ, |t| < r →
      |24*(Real.cosh (a*t)-1)/a^2-(12*t^2+t^4)| ≤ (|a^2-1|+ε)*t^4)
    {u v w z : ℝ} (hu : |u| < r) (hv : |v| < r) (hw : |w| < r) (hz : |z| < r)
    (h : Real.cosh (a*u) + Real.cosh (a*v) ≤ Real.cosh (a*w) + Real.cosh (a*z)) :
    let P := fun t : ℝ => 12*t^2+t^4
    P u + P v - P w - P z ≤ (K+ε)*(u^4+v^4+w^4+z^4) := by
  have scale : 0 < 24/a^2 := by positivity
  have bound (t : ℝ) (small : |t| < r) :
      |24*(Real.cosh (a*t)-1)/a^2-(12*t^2+t^4)| ≤ (K+ε)*t^4 :=
    (approx t small).trans (mul_le_mul_of_nonneg_right (add_le_add_left hk _) (by positivity))
  dsimp only
  simp only [div_eq_mul_inv] at bound scale
  linarith only [(abs_le.mp (bound u hu)).1,(abs_le.mp (bound v hv)).1,
    (abs_le.mp (bound w hw)).2,(abs_le.mp (bound z hz)).2,mul_le_mul_of_nonneg_left h scale.le]

lemma pair_identity (a u v : ℝ) : Real.cosh (a*(u+v)) + Real.cosh (a*(u-v)) =
    2 * Real.cosh (a*u) * Real.cosh (a*v) := by
  rw [mul_add,mul_sub,Real.cosh_add,Real.cosh_sub]
  ring

/-- The local best fourth-order constant is controlled pointwise, without any
uniformity assumption on the comparison radii. -/
lemma local_control (h : H2) (g : SmoothMetric (M := M)) (p : M)
    {k l : ℝ} (hk : 0 < k) (kl : k ≤ l) :
    let d := riemannianDistance g
    let Q := fun p : M => {K : ℝ | 0 ≤ K ∧ ∃ r : ℝ, 0 < r ∧
          ∀ x y : M, d p x < r → d p y < r →
            ∃ m : M, d x m = d x y / 2 ∧ d y m = d x y / 2 ∧ ∀ z : M, d p z < r →
              let u := d x y / 2
              let v := d z m
              let w := d z x
              let t := d z y
              let P := fun b : ℝ => 12*b^2+b^4
              |P (u+v)+P (u-v)-P w-P t| ≤ K*((u+v)^4+(u-v)^4+w^4+t^4)}
    (∃ r : ℝ, 0 < r ∧ ∀ x y : M, d p x < r → d p y < r →
      ∃ m : M, d x m = d x y / 2 ∧ d y m = d x y / 2 ∧ ∀ z : M, d p z < r →
        2 * Real.cosh (k * (d x y / 2)) * Real.cosh (k * d z m) ≤
          Real.cosh (k * d z x) + Real.cosh (k * d z y) ∧
        Real.cosh (l * d z x) + Real.cosh (l * d z y) ≤
          2 * Real.cosh (l * (d x y / 2)) * Real.cosh (l * d z m)) →
    (Q p).Nonempty ∧ 0 ≤ sInf (Q p) ∧ sInf (Q p) ≤ |l^4/k^2-1|+|k^2-1| := by
  intro d Q
  rintro ⟨r,hr,H⟩
  let K := |l^4/k^2-1|+|k^2-1|
  have hk' : |k^2-1| ≤ K := le_add_of_nonneg_left (abs_nonneg _)
  have hl' : |l^2-1| ≤ K := by
    have h1 := pow_le_pow_left₀ hk.le kl 2
    have h2 : l^2 ≤ l^4/k^2 := (le_div_iff₀ (by positivity : 0 < k^2)).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg l)])
    have h3 : |l^4/k^2-1| ≤ K := le_add_of_nonneg_right (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hk').1],by linarith [(abs_le.mp h3).2]⟩
  obtain ⟨nn,comm,tri⟩ := dist_properties g
  change ∀ x y, 0 ≤ d x y at nn
  change ∀ x y, d x y = d y x at comm
  change ∀ x y z, d x z ≤ d x y + d y z at tri
  have mem (ε : ℝ) (he : 0 < ε) : K+ε ∈ Q p := by
    obtain ⟨s,hs,f⟩ := h k hk ε he
    obtain ⟨t,ht,F⟩ := h l (hk.trans_le kl) ε he
    let R := min r (min s t / 4)
    have Rr : R ≤ r := min_le_left ..
    have RS : 4*R ≤ min s t := by linarith [show R ≤ min s t / 4 from min_le_right ..]
    refine ⟨by dsimp [K]; positivity,R,by dsimp [R]; positivity,?_⟩
    intro x y hx hy
    obtain ⟨m,mx,my,wit⟩ := H x y (hx.trans_le Rr) (hy.trans_le Rr)
    refine ⟨m,mx,my,?_⟩
    intro z hz
    obtain ⟨lower,upper⟩ := wit z (hz.trans_le Rr)
    let u := d x y / 2
    let v := d z m
    have zx : d z x < 2*R := by linarith only [tri z p x,comm z p,hx,hz]
    have zy : d z y < 2*R := by linarith only [tri z p y,comm z p,hy,hz]
    have hu : u < R := by dsimp [u]; linarith only [tri x p y,comm x p,hx,hy]
    have hv : v < 3*R := by
      change d x m = u at mx
      dsimp [v]
      linarith only [tri z x m,mx,zx,hu]
    have nu : 0 ≤ u := div_nonneg (nn x y) (by norm_num)
    have nv : 0 ≤ v := nn z m
    have A : |u+v| < min s t := abs_lt.mpr (by constructor <;> linarith only [nu,nv,hu,hv,RS])
    have B : |u-v| < min s t := abs_lt.mpr (by constructor <;> linarith only [nu,nv,hu,hv,RS])
    have C : |d z x| < min s t := by rw [abs_of_nonneg (nn ..)]; linarith only [zx,RS,nn z x]
    have D : |d z y| < min s t := by rw [abs_of_nonneg (nn ..)]; linarith only [zy,RS,nn z y]
    rw [← pair_identity k u v] at lower
    rw [← pair_identity l u v] at upper
    have pos := one_side hk hk' f (lt_min_iff.mp A).1 (lt_min_iff.mp B).1
      (lt_min_iff.mp C).1 (lt_min_iff.mp D).1 lower
    have neg := one_side (hk.trans_le kl) hl' F (lt_min_iff.mp C).2 (lt_min_iff.mp D).2
      (lt_min_iff.mp A).2 (lt_min_iff.mp B).2 upper
    apply abs_le.mpr
    constructor
    · dsimp only [u,v] at neg ⊢
      linarith only [neg]
    · exact pos
  have ne : (Q p).Nonempty := ⟨_,mem 1 one_pos⟩
  have lb : ∀ v ∈ Q p, 0 ≤ v := fun _ e => e.1
  exact ⟨ne,le_csInf ne lb,le_of_forall_pos_le_add fun ε he => csInf_le ⟨0,lb⟩ (mem ε he)⟩


theorem main : H1 → H2 → OMA.R_mo_483679_R1.H2 := by
  intro stable h q hq M _ _ _ _ _ _ _ V
  obtain ⟨δ,hδ,step⟩ := stable q hq M V
  refine ⟨δ,hδ,?_⟩
  intro g input
  apply step
  obtain ⟨κ,l,curv,r,hr,pack⟩ := input
  intro d Q
  have point (p : M) : (Q p).Nonempty ∧ 0 ≤ sInf (Q p) ∧
      sInf (Q p) ≤ |l p ^ 4 / κ p ^ 2 - 1| + |κ p ^ 2 - 1| :=
    local_control h g.val p (curv p).1 (curv p).2.1 (curv p).2.2
  refine ⟨fun p => (point p).1,?_⟩
  intro ε he
  let ρ := min ε r / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨small,below⟩ := lt_min_iff.mp (half_lt_self (lt_min he hr))
  refine ⟨ρ,hρ,small,?_⟩
  intro s separated
  obtain ⟨vol,cost⟩ := pack s (fun _ => ρ) (fun _ _ => ⟨hρ,below⟩) separated
  constructor
  · simpa only [Finset.sum_const,nsmul_eq_mul] using vol
  · apply le_trans _ cost
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (point x).2.1 (point x).2.2 (by linarith)) (by positivity)

end OMA.R_mo_483679_R1_H2_R1
