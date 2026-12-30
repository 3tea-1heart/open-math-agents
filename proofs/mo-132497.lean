import OMAStatements.S_mo_132497
import Mathlib

/-!
# 虚时间 Benjamin–Ono 方程相似剖面的单侧解析延拓

对任意满足题设的剖面，证明它一定能延拓到上半平面。首先从独立收敛的
对称截断构造两个解析原函数 P 和 Q。其导数 U 和 V 在实轴上分别为
(i f - g)/4 和 (-i f - g)/4，其中 g 是题设的 Hilbert 变换。

剖面方程给出一个线性系统，可将下半平面的 exp Q 延拓成整函数 v。
证明 v 具有零型的二次增长界后，用 (v′/v)′ 的平方在简单零点 p
的留数 -p/8 控制圆环中的零点数，最后排除所有零点。因此 v′/v
在整个上半平面解析，和 U 一起给出所求延拓。
-/

open OMA.S_mo_132497 MeasureTheory Filter Topology Complex Set Metric
open scoped Real
noncomputable section
namespace BO
def Up := {z : ℂ | 0 < z.im}
def Down := {z : ℂ | z.im < 0}
def V2 (v : ℂ → ℂ) := deriv (fun z => deriv v z / v z)
def SimpleV (v : ℂ → ℂ) := Differentiable ℂ v ∧ ∀ z, v z = 0 → z ∈ Up ∧ deriv v z ≠ 0
def SmallV (v : ℂ → ℂ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ R → ‖v z‖ ≤ Real.exp (ε * R^2)
def Zeros (v : ℂ → ℂ) (R : ℝ) (s : Finset ℂ) := ∀ z : ℂ, z ∈ s ↔ ‖z‖ ≤ R ∧ v z = 0
def RatioEq (v P : ℂ → ℂ) (k : ℂ) : Prop :=
  DifferentiableOn ℂ P Up ∧ ∀ z ∈ Up,
    let r := fun w => v w * Complex.exp (-P w)
    deriv (deriv r) z = z / 2 * deriv r z + (k - 2 * deriv (deriv P) z) * r z
def UpperSmall (P : ℂ → ℂ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ R → 0 < z.im → ‖P z‖ ≤ ε * R^3 / z.im
def LowerSmall (v : ℂ → ℂ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ R → z.im < 0 → ‖v z‖ ≤ Real.exp (ε * R^3 / (-z.im))
def LiftBound (v : ℂ → ℂ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
  ∀ x y t M : ℝ, |x| ≤ R → 0 < t → t ≤ y → y ≤ R → 0 ≤ M →
    (∀ z ∈ closedBall ((x : ℂ) + t * I) (t / 2), ‖v z‖ ≤ Real.exp M) →
    ‖v ((x : ℂ) + y * I)‖ ≤ Real.exp (M + ε * R^2 * (R/t)^4)
def ClosedUp := {z : ℂ | 0 ≤ z.im}
def ClosedDown := {z : ℂ | z.im ≤ 0}
def Splits (f g : ℝ → ℂ) (P Q U V : ℂ → ℂ) : Prop :=
  UpperSmall P ∧ LowerSmall (fun z => Complex.exp (Q z)) ∧
  ContinuousOn P ClosedUp ∧ ContinuousOn U ClosedUp ∧
  ContinuousOn Q ClosedDown ∧ ContinuousOn V ClosedDown ∧
  (∀ z ∈ Up, HasDerivAt P (U z) z) ∧ (∀ z ∈ Down, HasDerivAt Q (V z) z) ∧
  (∀ x : ℝ, HasDerivAt (fun t : ℝ => Q t) (V x) x) ∧
  (∀ x : ℝ, U x = (I * f x - g x) / 4) ∧ (∀ x : ℝ, V x = (-I * f x - g x) / 4)
abbrev Vec := ℂ × ℂ
abbrev Mat := Vec →L[ℂ] Vec
def SolveLinear : Prop := ∀ (A : ℂ → Mat), ContinuousOn A ClosedUp → DifferentiableOn ℂ A Up →
  ∀ b : Vec, b ≠ 0 → ∃ Y : ℂ → Vec, ContinuousOn Y ClosedUp ∧ (∀ z ∈ ClosedUp, Y z ≠ 0) ∧
    (∀ z ∈ Up, HasDerivAt Y (A z (Y z)) z) ∧
    ∀ w : ℝ → Vec, w 0 = b → (∀ t : ℝ, HasDerivAt w (A t (w t)) t) → ∀ t : ℝ, Y t = w t
def CInt (f : ℝ → ℂ) (a b : ℝ) (z : ℂ) : ℂ := ∫ y in a..b, f y / (z - y)
def CLoc (f : ℝ → ℂ) (x t : ℝ) := CInt f (x-1) (x-t) x + CInt f (x+t) (x+1) x
def COut (f : ℝ → ℂ) (x a b : ℝ) := CInt f a (x-1) x + CInt f (x+1) b x
def Center (f g L : ℝ → ℂ) : Prop := ∀ x : ℝ,
  Tendsto (CLoc f x) (𝓝[>] (0 : ℝ)) (𝓝 (L x)) ∧
  Tendsto (fun R : ℝ => COut f x (x-R) (x+R)) atTop (𝓝 ((Real.pi : ℂ)*g x - L x))
def Fixed (f g L : ℝ → ℂ) : Prop := ∀ x : ℝ,
  Tendsto (fun R : ℝ => COut f x (-R) R) atTop (𝓝 ((Real.pi : ℂ)*g x - L x))
def Growth (G : ℝ → ℂ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ y : ℝ, |y| ≤ R → ‖G y‖ ≤ ε*R^2) ∧
  Tendsto (fun R : ℝ => (G R + G (-R)) / (R : ℂ)) atTop (𝓝 0)
def Away (z : ℂ) := z.im ≠ 0
def Approx (f : ℝ → ℂ) (A : ℂ → ℂ) : Prop := ∀ x : ℝ, ∃ B : ℂ → ℂ,
  ContinuousAt B (x : ℂ) ∧ (∀ᶠ z in 𝓝 (x : ℂ), Away z → A z = CInt f (x-1) (x+1) z + B z) ∧
  Tendsto (fun R : ℝ => COut f x (-R) R) atTop (𝓝 (B x))
def Raw (f : ℝ → ℂ) (F A : ℂ → ℂ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ R → Away z → ‖F z‖ ≤ ε * R^3 / |z.im|) ∧
  (∀ z : ℂ, Away z → HasDerivAt F (A z) z) ∧ Approx f A
def Trace (A : ℂ → ℂ) (a : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, Tendsto (fun t : ℝ => A ((x : ℂ) + t * I)) (𝓝[>] (0 : ℝ)) (𝓝 (a x))
def Slow (A : ℂ → ℂ) : Prop :=
  ∀ x : ℝ, Tendsto (fun z => (z.im : ℂ) * deriv A z) (𝓝[Up] (x : ℂ)) (𝓝 0)
def Edge (F A : ℂ → ℂ) (a : ℝ → ℂ) : Prop :=
  ∃ P U : ℂ → ℂ, EqOn P F Up ∧ EqOn U A Up ∧ ContinuousOn P ClosedUp ∧
    ContinuousOn U ClosedUp ∧ (∀ x : ℝ, HasDerivAt (fun t : ℝ => P t) (a x) x) ∧
    ∀ x : ℝ, U x = a x
def DTrace (F : ℂ → ℂ) (a : ℝ → ℂ) : Prop :=
  ∃ P : ℂ → ℂ, EqOn P F Up ∧ ContinuousOn P ClosedUp ∧
    ∀ x : ℝ, HasDerivAt (fun t : ℝ => P t) (a x) x
def C2 (G : ℝ → ℂ) (a b : ℝ) (z : ℂ) := ∫ y in a..b, -G y / (z - y)^2
def T2 (G : ℝ → ℂ) (a b : ℝ) (z : ℂ) := C2 G (-b) (-a) z + C2 G a b z
def T1 (G : ℝ → ℂ) (a b : ℝ) (z : ℂ) := CInt G (-b) (-a) z + CInt G a b z
def Moments (G : ℝ → ℂ) : Prop := ∀ x : ℂ, x = 0 ∨ x = 1 → ∃ l, Tendsto (fun R : ℝ => T2 G 3 R x) atTop (𝓝 l)
def Tails (G : ℝ → ℂ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in atTop, ∀ b : ℝ, a ≤ b → ∀ z : ℂ, ‖z‖ ≤ a/2 →
  ‖T1 G a b z - T1 G a b I‖ ≤ ε * (max 1 ‖z‖)^2
def Primitive (G : ℝ → ℂ) (R : ℝ) (z : ℂ) := CInt G (-R) R z - CInt G (-R) R I
def TailLimit (G : ℝ → ℂ) (F : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, Away z → Tendsto (fun R : ℝ => Primitive G R z) atTop (𝓝 (F z))) ∧
  (∀ x : ℝ, ∃ D : ℂ → ℂ, DifferentiableAt ℂ D (x : ℂ) ∧
    (∀ᶠ z in 𝓝 (x : ℂ), Away z → deriv F z = C2 G (x-1) (x+1) z + D z) ∧
    Tendsto (fun R : ℝ => C2 G (-R) (x-1) x + C2 G (x+1) R x) atTop (𝓝 (D x)))
def ray (h : ℂ → Vec) (z : ℂ) := ∫ t in (0 : ℝ)..1, z • h (t • z)
def RayHol : Prop := ∀ h : ℂ → Vec, ContinuousOn h ClosedUp → DifferentiableOn ℂ h Up →
  ContinuousOn (ray h) ClosedUp ∧ DifferentiableOn ℂ (ray h) Up
def Construct : Prop := ∀ A : ℂ → Mat, ContinuousOn A ClosedUp → DifferentiableOn ℂ A Up →
  ∀ b : Vec, ∃ Y : ℂ → Vec, ContinuousOn Y ClosedUp ∧ DifferentiableOn ℂ Y Up ∧
    ∀ z ∈ ClosedUp, Y z = b + ∫ t in (0 : ℝ)..1, z • A (t • z) (Y (t • z))

-- 固定一个截断半径后，分别证明局部主值和远端积分收敛。
namespace Cut

private theorem limit_left {α β : Type*} {F : Filter α} {G : Filter β}
    [NeBot F] [NeBot G] (u : α → ℂ) (v : β → ℂ) (c : ℂ)
    (h : Tendsto (fun p : α × β => u p.1 + v p.2) (F ×ˢ G) (𝓝 c)) :
    ∃ a, Tendsto u F (𝓝 a) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.mp
    ((Metric.tendsto_nhds.mp h) (ε / 2) (by positivity))
  obtain ⟨b, hbb⟩ := hb.exists
  refine ⟨u '' {a | pa a}, ?_, ?_⟩
  · change {a | u a ∈ u '' {a | pa a}} ∈ F
    exact ha.mono fun a hpa => ⟨a, hpa, rfl⟩
  · rintro _ ⟨a, hpa, rfl⟩ _ ⟨a', hpa', rfl⟩
    have h1 := hab hpa hbb
    have h2 := hab hpa' hbb
    calc
      dist (u a) (u a') = dist (u a + v b) (u a' + v b) := by simp
      _ ≤ dist (u a + v b) c + dist c (u a' + v b) := dist_triangle _ _ _
      _ < ε := by rw [dist_comm c]; linarith

private theorem limits_of_sum {α β : Type*} {F : Filter α} {G : Filter β}
    [NeBot F] [NeBot G] (u : α → ℂ) (v : β → ℂ) (c : ℂ)
    (h : Tendsto (fun p : α × β => u p.1 + v p.2) (F ×ˢ G) (𝓝 c)) :
    ∃ a, Tendsto u F (𝓝 a) ∧ Tendsto v G (𝓝 (c - a)) := by
  obtain ⟨a, ha⟩ := limit_left u v c h
  have hs : Tendsto (fun p : β × α => v p.1 + u p.2) (G ×ˢ F) (𝓝 c) := by
    simpa only [Function.comp_def, add_comm] using
      h.comp (tendsto_snd.prodMk tendsto_fst)
  obtain ⟨b, hb⟩ := limit_left v u c hs
  have he : a + b = c := tendsto_nhds_unique
    ((ha.comp tendsto_fst).add (hb.comp tendsto_snd)) h
  refine ⟨a, ha, ?_⟩
  have hb' : b = c - a := by linear_combination he
  rw [← hb']
  exact hb

private theorem kernel_integrable (f : ℝ → ℂ) (hf : Continuous f)
    (x a b : ℝ) (hab : a ≤ b) (hx : x ∉ Icc a b) :
    IntervalIntegrable (fun y : ℝ => f y / ((x : ℂ) - y)) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  apply hf.continuousOn.div (continuous_const.sub Complex.continuous_ofReal).continuousOn
  intro y hy hxy
  have he : x = y := Complex.ofReal_injective (sub_eq_zero.mp hxy)
  exact hx (he ▸ hy)

private theorem split_integral (f : ℝ → ℂ) (hf : Continuous f)
    (x t R : ℝ) (ht : 0 < t) (ht1 : t < 1) (hR : 1 < R) :
    (∫ y in {y : ℝ | t < |x-y| ∧ |x-y| < R}, f y / ((x-y : ℝ) : ℂ)) =
      CLoc f x t + COut f x (x-R) (x+R) := by
  have hset : {y : ℝ | t < |x-y| ∧ |x-y| < R} =
      Ioo (x-R) (x-t) ∪ Ioo (x+t) (x+R) := by
    ext y
    simp only [mem_ofPred_eq, mem_union, mem_Ioo, abs_lt, lt_abs]
    constructor
    · rintro ⟨h | h, h1, h2⟩ <;> [left; right] <;> constructor <;> linarith
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl (by linarith), by linarith, by linarith⟩
      · exact ⟨Or.inr (by linarith), by linarith, by linarith⟩
  have hi (a b : ℝ) (hab : a ≤ b) (hx : x ∉ Icc a b) :=
    kernel_integrable f hf x a b hab hx
  have hiL := hi (x-R) (x-t) (by linarith) (by intro h; have := h.2; linarith)
  have hiR := hi (x+t) (x+R) (by linarith) (by intro h; have := h.1; linarith)
  have hi1 := hi (x-R) (x-1) (by linarith) (by intro h; have := h.2; linarith)
  have hi2 := hi (x-1) (x-t) (by linarith) (by intro h; have := h.2; linarith)
  have hi3 := hi (x+t) (x+1) (by linarith) (by intro h; have := h.1; linarith)
  have hi4 := hi (x+1) (x+R) (by linarith) (by intro h; have := h.1; linarith)
  rw [hset]
  simp only [Complex.ofReal_sub]
  rw [setIntegral_union]
  · rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (show x-R ≤ x-t by linarith),
      ← intervalIntegral.integral_of_le (show x+t ≤ x+R by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      ← intervalIntegral.integral_add_adjacent_intervals hi3 hi4]
    unfold CLoc COut CInt
    ring
  · apply Set.disjoint_left.mpr
    intro y hy hy'
    have := hy.2
    have := hy'.1
    linarith
  · exact measurableSet_Ioo
  · exact hiL.1.mono_set Ioo_subset_Ioc_self
  · exact hiR.1.mono_set Ioo_subset_Ioc_self

theorem centered (f g : ℝ → ℂ) (hf : Continuous f) (h : IsHilbertTransform f g) :
    ∃ L, Center f g L := by
  have hall : ∀ x : ℝ, ∃ a,
      Tendsto (CLoc f x) (𝓝[>] (0 : ℝ)) (𝓝 a) ∧
      Tendsto (fun R : ℝ => COut f x (x-R) (x+R)) atTop
        (𝓝 ((Real.pi : ℂ) * g x - a)) := by
    intro x
    apply limits_of_sum
    have hscaled := (h x).const_mul (Real.pi : ℂ)
    have heq : (fun p : ℝ × ℝ => (Real.pi : ℂ) *
        (((1 / Real.pi : ℝ) : ℂ) *
          ∫ y in {y : ℝ | p.1 < |x-y| ∧ |x-y| < p.2},
            f y / ((x-y : ℝ) : ℂ))) =ᶠ[𝓝[>] (0 : ℝ) ×ˢ atTop]
        (fun p => CLoc f x p.1 + COut f x (x-p.2) (x+p.2)) := by
      have ht : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 := by
        exact (show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
          (nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)))
      filter_upwards [ht.prod_mk (eventually_gt_atTop (1 : ℝ))] with p hp
      rw [← split_integral f hf x p.1 p.2 hp.1.1 hp.1.2 hp.2]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
    exact hscaled.congr' heq
  choose L hL using hall
  exact ⟨L, hL⟩

end Cut

-- 由各中心的对称积分控制原函数的平移增量，得到次二次增长并移回固定截断。
namespace Shift

set_option maxHeartbeats 800000 in
private theorem slope_zero {H d : ℝ → ℂ}
    (hd : ∀ᶠ t in atTop, HasDerivAt H (d t) t)
    (ht : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => H t / (t : ℂ)) atTop (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero] at ht ⊢
  intro ε hε
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hd.and (ht (ε / 4) (by positivity)))
  let A := max a 1
  have hA : 0 ≤ A := le_trans zero_le_one (le_max_right _ _)
  filter_upwards [eventually_ge_atTop A,
    eventually_gt_atTop (4 * ‖H A‖ / ε)] with t htA htB
  have ht0 : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) htA
  have hb : ‖H t - H A‖ ≤ (ε / 4) * (t - A) := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := H) (f' := d) (s := Ici A) (x := A) (y := t)
      (fun u (hu : u ∈ Ici A) => (ha u (le_trans (le_max_left _ _) hu)).1.hasDerivWithinAt)
      (fun u (hu : u ∈ Ici A) => (ha u (le_trans (le_max_left _ _) hu)).2.le)
      (convex_Ici A) (show A ∈ Ici A from le_refl A) htA
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htA)] using h
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  apply (div_lt_iff₀ ht0).2
  have hn := norm_le_norm_sub_add (H t) (H A)
  have hC : 4 * ‖H A‖ < t * ε := (div_lt_iff₀ hε).1 htB
  nlinarith [mul_nonneg hε.le hA]

set_option maxHeartbeats 800000 in
private theorem kernel_cont {f : ℝ → ℂ} (hf : Continuous f) {x y : ℝ}
    (hy : y ≠ x) : ContinuousAt (fun t : ℝ => f t / ((x : ℂ) - t)) y := by
  exact hf.continuousAt.div (continuous_const.sub Complex.continuous_ofReal).continuousAt
    (sub_ne_zero.mpr (by exact_mod_cast hy.symm))

set_option maxHeartbeats 800000 in
private theorem kernel_int {f : ℝ → ℂ} (hf : Continuous f) (x a b : ℝ)
    (h : ∀ y ∈ uIcc a b, y ≠ x) :
    IntervalIntegrable (fun y : ℝ => f y / ((x : ℂ) - y)) volume a b := by
  exact (show ContinuousOn (fun y : ℝ => f y / ((x : ℂ) - y)) (uIcc a b)
    from fun y hy => (kernel_cont hf (h y hy)).continuousWithinAt).intervalIntegrable

set_option maxHeartbeats 800000 in
private theorem center_deriv {f : ℝ → ℂ} (hf : Continuous f) (x t : ℝ) (ht : 1 < t) :
    HasDerivAt (fun R : ℝ => COut f x (x-R) (x+R))
      ((f (x-t) - f (x+t)) / (t : ℂ)) t := by
  have hl : IntervalIntegrable (fun y : ℝ => f y / ((x : ℂ) - y)) volume (x-t) (x-1) :=
    kernel_int hf x _ _ (by
      intro y hy
      rw [uIcc_of_le (by linarith)] at hy
      exact ne_of_lt (by linarith [hy.2]))
  have hr : IntervalIntegrable (fun y : ℝ => f y / ((x : ℂ) - y)) volume (x+1) (x+t) :=
    kernel_int hf x _ _ (by
      intro y hy
      rw [uIcc_of_le (by linarith)] at hy
      exact ne_of_gt (by linarith [hy.1]))
  have hml := kernel_cont hf (show x-t ≠ x by linarith)
  have hmr := kernel_cont hf (show x+t ≠ x by linarith)
  have dl := (intervalIntegral.integral_hasDerivAt_left hl
    (hf.measurable.div (measurable_const.sub Complex.continuous_ofReal.measurable)).aestronglyMeasurable.stronglyMeasurableAtFilter hml).scomp t ((hasDerivAt_id t).const_sub x)
  have dr := (intervalIntegral.integral_hasDerivAt_right hr
    (hf.measurable.div (measurable_const.sub Complex.continuous_ofReal.measurable)).aestronglyMeasurable.stronglyMeasurableAtFilter hmr).scomp t ((hasDerivAt_id t).const_add x)
  have hh : HasDerivAt (fun R : ℝ => COut f x (x-R) (x+R))
      (f (x-t) / ((x : ℂ) - (x-t)) + f (x+t) / ((x : ℂ) - (x+t))) t := by
    simpa only [COut, CInt, Function.comp_def, neg_smul, one_smul, neg_neg, ofReal_sub, ofReal_add] using! dl.add dr
  convert hh using 1
  rw [sub_sub_cancel, show (x : ℂ) - (x+t) = -(t : ℂ) by ring, div_neg]
  ring

set_option maxHeartbeats 800000 in
private theorem symmetric_sublinear {f g L G : ℝ → ℂ}
    (hf : Continuous f) (hc : Center f g L)
    (hG : ∀ y, HasDerivAt G (f y) y) (x : ℝ) :
    Tendsto (fun t : ℝ => (G (x+t) + G (x-t)) / (t : ℂ)) atTop (𝓝 0) := by
  let C := fun t : ℝ => COut f x (x-t) (x+t)
  let c : ℂ := (Real.pi : ℂ) * g x - L x
  let B := fun t : ℝ => G (x+t) + G (x-t)
  have hC : Tendsto C atTop (𝓝 c) := (hc x).2
  have hD : ∀ᶠ t in atTop, HasDerivAt
      (fun t : ℝ => B t + (t : ℂ) * (C t - c)) (C t - c) t := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have db := ((hG (x+t)).scomp t ((hasDerivAt_id t).const_add x)).add
      ((hG (x-t)).scomp t ((hasDerivAt_id t).const_sub x))
    have dc := center_deriv hf x t ht
    have dt := ((hasDerivAt_id t).ofReal_comp).mul (dc.sub_const c)
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_trans zero_lt_one ht))
    convert! db.add dt using 1
    simp only [C, one_smul, neg_smul, ofReal_one, one_mul, id_eq]
    field_simp
    ring
  have hs := slope_zero hD (by simpa using hC.sub_const c)
  have hh := hs.sub (by simpa using hC.sub_const c)
  simp only [sub_self] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp [B]
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  field_simp
  ring

set_option maxHeartbeats 800000 in
private theorem shifted_ratio {H : ℝ → ℂ}
    (h : Tendsto (fun t : ℝ => H t / (t : ℂ)) atTop (𝓝 0)) (a : ℝ) :
    Tendsto (fun t : ℝ => H (t+a) / (t : ℂ)) atTop (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_inv, ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have hq : Tendsto (fun t : ℝ => ((t+a : ℝ) : ℂ) / (t : ℂ)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℂ))).add (hi.const_mul (a : ℂ))
    simp only [mul_zero, add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
    push_cast
    field_simp
  have hh := (h.comp (tendsto_atTop_add_const_right atTop a tendsto_id)).mul hq
  simp only [zero_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (-a)] with t ht
  have hta : ((t+a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show t+a ≠ 0 by linarith)
  dsimp
  field_simp

set_option maxHeartbeats 800000 in
private theorem increment_sublinear {G : ℝ → ℂ}
    (h : ∀ x : ℝ, Tendsto (fun t : ℝ => (G (x+t) + G (x-t)) / (t : ℂ))
      atTop (𝓝 0)) (a : ℝ) :
    Tendsto (fun t : ℝ => (G (t+a) - G t) / (t : ℂ)) atTop (𝓝 0) := by
  have hh := (shifted_ratio (h (a/2)) (a/2)).sub (h 0)
  simp only [sub_self] at hh
  convert hh using 1
  ext t
  have h1 : a/2+(t+a/2) = t+a := by ring
  have h2 : a/2-(t+a/2) = -t := by ring
  simp only [h1, h2, zero_add, zero_sub]
  ring

set_option maxHeartbeats 800000 in
private theorem quadratic_bound {G : ℝ → ℂ} (hG : Continuous G)
    (h : Tendsto (fun t : ℝ => (G (t+1) - G t) / (t : ℂ)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 ≤ y → ‖G y‖ ≤ M + δ*y^2 := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 ((NormedAddGroup.tendsto_nhds_zero.1 h) δ hδ)
  let A : ℝ := max a 1
  have hA : 1 ≤ A := le_max_right _ _
  have hs (t : ℝ) (ht : A ≤ t) : ‖G (t+1) - G t‖ ≤ δ*t := by
    have hh := ha t (le_trans (le_max_left _ _) ht)
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (hA.trans ht)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] at hh
    exact ((div_lt_iff₀ ht0).1 hh).le
  obtain ⟨M, hM⟩ := (isCompact_Icc.image (s := Icc (0 : ℝ) (A+1)) hG).isBounded.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg (G 0)).trans (hM _ ⟨0, ⟨le_rfl, by linarith⟩, rfl⟩)
  refine ⟨M, hM0, ?_⟩
  have hi : ∀ n : ℕ, ∀ u : ℝ, A ≤ u → u ≤ A+1 →
      ‖G (u+n)‖ ≤ M + δ*(u+n)^2 := by
    intro n
    induction n with
    | zero =>
      intro u hu hu'
      simpa only [Nat.cast_zero, add_zero] using
        (hM (G u) ⟨u, ⟨by linarith, hu'⟩, rfl⟩).trans
          (le_add_of_nonneg_right (mul_nonneg hδ.le (sq_nonneg u)))
    | succ n ih =>
      intro u hu hu'
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hh := hs (u+n) (by linarith)
      have hh' := norm_le_norm_sub_add (G (u+n+1)) (G (u+n))
      have ih' := ih u hu hu'
      rw [Nat.cast_succ]
      convert (show ‖G (u+n+1)‖ ≤ M + δ*(u+n+1)^2 by
        nlinarith [mul_nonneg hδ.le (show 0 ≤ u+n by linarith)]) using 1 <;> ring
  intro y hy
  by_cases hyA : y ≤ A+1
  · exact (hM _ ⟨y, ⟨hy, hyA⟩, rfl⟩).trans
      (le_add_of_nonneg_right (mul_nonneg hδ.le (sq_nonneg y)))
  · let n : ℕ := ⌊y-A⌋₊
    have hya : 0 ≤ y-A := by linarith
    have hn : (n : ℝ) ≤ y-A := Nat.floor_le hya
    have hn' : y-A < (n : ℝ)+1 := Nat.lt_floor_add_one (y-A)
    convert hi n (y-n) (by linarith) (by linarith) using 1 <;> ring

set_option maxHeartbeats 800000 in
private theorem growth_of_symmetric {G : ℝ → ℂ} (hG : Continuous G)
    (h : ∀ x : ℝ, Tendsto (fun t : ℝ => (G (x+t) + G (x-t)) / (t : ℂ))
      atTop (𝓝 0)) : Growth G := by
  constructor
  · intro ε hε
    have hε2 : 0 < ε/2 := by positivity
    obtain ⟨M, hM, hp⟩ := quadratic_bound hG (increment_sublinear h 1) (ε/2) hε2
    have hn : ∀ x : ℝ, Tendsto
        (fun t : ℝ => (G (-(x+t)) + G (-(x-t))) / (t : ℂ)) atTop (𝓝 0) := by
      intro x
      convert h (-x) using 1
      ext t
      congr 1
      rw [add_comm]
      congr 1 <;> ring
    obtain ⟨N, hN, hm⟩ := quadratic_bound (hG.comp continuous_neg)
      (increment_sublinear (G := fun y => G (-y)) hn 1) (ε/2) hε2
    let C := max M N
    have hC : 0 ≤ C := hM.trans (le_max_left _ _)
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2*C/ε)] with R hR hRC
    intro y hy
    have hy2 : y^2 ≤ R^2 := by nlinarith [abs_le.mp hy, sq_abs y]
    have hCy : ‖G y‖ ≤ C + ε/2*y^2 := by
      by_cases h0 : 0 ≤ y
      · have hh := hp y h0
        have hMC : M ≤ C := le_max_left _ _
        linarith
      · have hh := hm (-y) (by linarith)
        simp only [Function.comp_def, neg_neg, neg_sq] at hh
        have hNC : N ≤ C := le_max_right _ _
        linarith
    have hCR : 2*C ≤ R*ε := (div_le_iff₀ hε).1 hRC
    have hRR : R ≤ R^2 := by nlinarith
    have he := mul_le_mul_of_nonneg_left hy2 hε2.le
    nlinarith [mul_le_mul_of_nonneg_left hRR hε.le]
  · simpa only [zero_add, zero_sub] using h 0

set_option maxHeartbeats 800000 in
private theorem cint_parts {f G : ℝ → ℂ} (hf : Continuous f)
    (hG : ∀ y, HasDerivAt G (f y) y) (x a b : ℝ)
    (ha : ∀ y ∈ uIcc a b, y ≠ x) :
    CInt f a b x = (G b-G a) / ((x : ℂ)-b) -
      ∫ y in a..b, (G y-G a) / ((x : ℂ)-y)^2 := by
  have hd (y : ℝ) (hy : y ∈ uIcc a b) :
      HasDerivAt (fun t : ℝ => ((x : ℂ)-t)⁻¹) (((x : ℂ)-y)^2)⁻¹ y := by
    have hne : (x : ℂ)-(y : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ha y hy).symm)
    simpa using! (((hasDerivAt_id y).ofReal_comp).const_sub (x : ℂ)).inv hne
  have hi : IntervalIntegrable (fun y : ℝ => (((x : ℂ)-y)^2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact ((continuous_const.sub Complex.continuous_ofReal).continuousOn.pow 2).inv₀
      (by
        intro y hy
        change ((x : ℂ)-(y : ℂ))^2 ≠ 0
        exact pow_ne_zero 2 (sub_ne_zero.mpr (by exact_mod_cast (ha y hy).symm)))
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd
    (fun y (_ : y ∈ uIcc a b) => (hG y).sub_const (G a)) hi (hf.intervalIntegrable a b)
  simpa only [CInt, sub_self, mul_zero, sub_zero, div_eq_mul_inv, mul_comm] using hh

set_option maxHeartbeats 800000 in
private theorem cint_bound {f G : ℝ → ℂ} (hf : Continuous f)
    (hG : ∀ y, HasDerivAt G (f y) y) (x a b r M : ℝ) (hr : 0 < r)
    (hd : ∀ y ∈ uIcc a b, r ≤ |x-y|)
    (hM : ∀ y ∈ uIcc a b, ‖G y‖ ≤ M) :
    ‖CInt f a b x‖ ≤ ‖G b-G a‖ / r + (2*M/r^2)*|b-a| := by
  have hn (y : ℝ) (hy : y ∈ uIcc a b) : y ≠ x := by
    intro he
    have hh := hd y hy
    simp [he] at hh
    linarith
  rw [cint_parts hf hG x a b hn]
  have hmain : ‖(G b-G a) / ((x : ℂ)-b)‖ ≤ ‖G b-G a‖/r := by
    rw [norm_div, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hr (hd b right_mem_uIcc)
  have htail : ‖∫ y in a..b, (G y-G a) / ((x : ℂ)-y)^2‖ ≤ (2*M/r^2)*|b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    have hy' : y ∈ uIcc a b := uIoc_subset_uIcc hy
    have hnum : ‖G y-G a‖ ≤ 2*M := (norm_sub_le _ _).trans
      (by linarith [hM y hy', hM a left_mem_uIcc])
    have hh := hd y hy'
    have hden : r^2 ≤ |x-y|^2 := by nlinarith [abs_nonneg (x-y)]
    rw [norm_div, norm_pow, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hr) hden).trans
      (div_le_div_of_nonneg_right hnum (sq_nonneg r))
  exact (norm_sub_le _ _).trans (add_le_add hmain htail)

set_option maxHeartbeats 800000 in
private theorem short_tail_zero {f G : ℝ → ℂ} (hf : Continuous f)
    (hG : ∀ y, HasDerivAt G (f y) y) (hg : Growth G)
    (u : ℝ → ℝ) (hu : ∀ R, |u R| = |R|) (x a : ℝ)
    (hi : Tendsto (fun R : ℝ => (G (u R+a)-G (u R))/(R : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ => CInt f (u R) (u R+a) x) atTop (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  let δ : ℝ := ε/(128*(|a|+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδa : 32*δ*|a| < ε/4 := by
    dsimp [δ]
    have hd : 0 < 128*(|a|+1) := by positivity
    apply (mul_lt_mul_iff_left₀ hd).mp
    field_simp
    nlinarith [abs_nonneg a]
  have hh := (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 by norm_num)).eventually (hg.1 δ hδ)
  filter_upwards [eventually_gt_atTop (2*(|x|+|a|)+1), hh,
    (NormedAddGroup.tendsto_nhds_zero.1 hi) (ε/8) (by positivity)] with R hR hbound hinc
  simp only [id_eq] at hbound
  have hR0 : 0 < R := by linarith [abs_nonneg x, abs_nonneg a]
  have hU : |u R| = R := (hu R).trans (abs_of_pos hR0)
  have hyb (y : ℝ) (hy : y ∈ uIcc (u R) (u R+a)) : |y-u R| ≤ |a| := by
    rcases mem_uIcc.1 hy with hy | hy <;>
      apply abs_le.2 <;> constructor <;> linarith [le_abs_self a, neg_abs_le a]
  have hxy (y : ℝ) (hy : y ∈ uIcc (u R) (u R+a)) : R/2 ≤ |x-y| := by
    have h1 := abs_add_le (u R-y) (y-x)
    have h2 := abs_add_le (u R-x) x
    have h3 := hyb y hy
    rw [show u R-y+(y-x) = u R-x by ring, abs_sub_comm (u R) y,
      abs_sub_comm y x] at h1
    rw [sub_add_cancel, hU] at h2
    linarith
  have hGY (y : ℝ) (hy : y ∈ uIcc (u R) (u R+a)) : ‖G y‖ ≤ δ*(2*R)^2 := by
    apply hbound y
    have hh := abs_add_le (y-u R) (u R)
    rw [sub_add_cancel, hU] at hh
    have hh' := hyb y hy
    linarith [abs_nonneg x]
  have he := cint_bound hf hG x (u R) (u R+a) (R/2) (δ*(2*R)^2)
    (by positivity) hxy hGY
  have hn : ‖G (u R+a)-G (u R)‖ < ε/8*R := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0] at hinc
    exact (div_lt_iff₀ hR0).1 hinc
  have hm : ‖G (u R+a)-G (u R)‖/(R/2) < ε/4 := by
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith
  have hid : (2*(δ*(2*R)^2)/(R/2)^2)*|u R+a-u R| = 32*δ*|a| := by
    rw [show u R+a-u R = a by ring]
    field_simp
    <;> ring
  rw [hid] at he
  linarith

set_option maxHeartbeats 800000 in
private theorem fixed_of_symmetric {f g L G : ℝ → ℂ}
    (hf : Continuous f) (hc : Center f g L) (hG : ∀ y, HasDerivAt G (f y) y)
    (hg : Growth G)
    (h : ∀ x : ℝ, Tendsto (fun t : ℝ => (G (x+t)+G (x-t))/(t : ℂ)) atTop (𝓝 0)) :
    Fixed f g L := by
  intro x
  have hp := short_tail_zero hf hG hg (fun R => R) (fun R => rfl) x x
    (increment_sublinear h x)
  have hn : ∀ z : ℝ, Tendsto
      (fun t : ℝ => (G (-(z+t))+G (-(z-t)))/(t : ℂ)) atTop (𝓝 0) := by
    intro z
    convert h (-z) using 1
    ext t
    congr 1
    rw [add_comm]
    congr 1 <;> ring
  have hin : Tendsto (fun R : ℝ => (G (-R+x)-G (-R))/(R : ℂ)) atTop (𝓝 0) := by
    simpa only [neg_add, neg_neg] using increment_sublinear (G := fun y => G (-y)) hn (-x)
  have hm := short_tail_zero hf hG hg (fun R => -R) (fun R => abs_neg R) x x hin
  have hh := ((hc x).2.add hm).sub hp
  simp only [add_zero, sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (|x|+2)] with R hR
  have il (a b : ℝ) (ha : a < x) (hb : b < x) :
      IntervalIntegrable (fun y : ℝ => f y / ((x : ℂ)-y)) volume a b := by
    apply kernel_int hf
    intro y hy
    exact ne_of_lt (lt_of_le_of_lt hy.2 (max_lt ha hb))
  have ir (a b : ℝ) (ha : x < a) (hb : x < b) :
      IntervalIntegrable (fun y : ℝ => f y / ((x : ℂ)-y)) volume a b := by
    apply kernel_int hf
    intro y hy
    exact ne_of_gt (lt_of_lt_of_le (lt_min ha hb) hy.1)
  have el := intervalIntegral.integral_add_adjacent_intervals
    (il (-R) (x-R) (by linarith [neg_abs_le x]) (by linarith [abs_nonneg x]))
    (il (x-R) (x-1) (by linarith [abs_nonneg x]) (by linarith))
  have er := intervalIntegral.integral_add_adjacent_intervals
    (ir (x+1) R (by linarith) (by linarith [le_abs_self x]))
    (ir R (x+R) (by linarith [le_abs_self x]) (by linarith [abs_nonneg x]))
  change COut f x (x-R) (x+R) + CInt f (-R) (-R+x) x - CInt f R (R+x) x =
    COut f x (-R) R
  rw [show -R+x = x-R by ring, show R+x = x+R by ring]
  dsimp [COut, CInt]
  linear_combination el - er

set_option maxHeartbeats 800000 in
theorem fixed (f g L : ℝ → ℂ) (hf : Continuous f) (hc : Center f g L) :
    Fixed f g L ∧ ∃ G : ℝ → ℂ, (∀ x, HasDerivAt G (f x) x) ∧ Growth G := by
  let G : ℝ → ℂ := fun x => ∫ y in (0 : ℝ)..x, f y
  have hG : ∀ x, HasDerivAt G (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hs := symmetric_sublinear hf hc hG
  have hg := growth_of_symmetric (show Continuous G from
    continuous_iff_continuousAt.2 (fun x => (hG x).continuousAt)) hs
  exact ⟨fixed_of_symmetric hf hc hG hg hs, G, hG, hg⟩

end Shift

-- 分部积分把远端积分改写成原函数的二阶核积分。
namespace IBP

private theorem integral_parts (f G : ℝ → ℂ) (hf : Continuous f)
    (hd : ∀ x, HasDerivAt G (f x) x) (a b : ℝ) (z : ℂ)
    (hz : ∀ y ∈ uIcc a b, z - (y : ℂ) ≠ 0) :
    CInt f a b z = C2 G a b z + G b / (z-b) - G a / (z-a) := by
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hc : ContinuousOn (fun y : ℝ => z - (y : ℂ)) (uIcc a b) :=
    continuous_const.continuousOn.sub Complex.continuous_ofReal.continuousOn
  have h₁ : IntervalIntegrable (fun y : ℝ => f y / (z-y)) volume a b := (hf.continuousOn.div hc hz).intervalIntegrable
  have h₂ : IntervalIntegrable (fun y : ℝ => -G y / (z-y)^2) volume a b := (hG.neg.continuousOn.div (hc.pow 2)
    (fun y hy => pow_ne_zero 2 (hz y hy))).intervalIntegrable
  have H : (∫ y in a..b, f y / (z-y) - -G y / (z-y)^2) =
      G b / (z-b) - G a / (z-a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (h₁.sub h₂)
    intro y hy
    convert! (hd y).div ((hasDerivAt_id y).ofReal_comp.const_sub z) (hz y hy) using 1 <;>
      simp only [id_eq, Complex.ofReal_one] <;>
      field_simp [hz y hy] <;> ring
  rw [intervalIntegral.integral_sub h₁ h₂] at H
  unfold CInt C2
  linear_combination H

private theorem quadratic_decay (G : ℝ → ℂ) (hg : Growth G)
    (s : ℝ → ℝ) (hs : ∀ R : ℝ, 0 ≤ R → |s R| ≤ R) :
    Tendsto (fun R : ℝ => G (s R) / (R : ℂ)^2) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hg.1 (ε/2) (by positivity), eventually_gt_atTop (0 : ℝ)] with R hR hpos
  rw [dist_zero_right, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hpos]
  apply lt_of_le_of_lt ((div_le_iff₀ (sq_pos_of_pos hpos)).mpr (hR (s R) (hs R hpos.le)))
  linarith

private theorem endpoint_limit (G : ℝ → ℂ) (hg : Growth G) (x : ℝ) :
    Tendsto (fun R : ℝ => G R / ((x : ℂ)-R) - G (-R) / ((x : ℂ)+R))
      atTop (𝓝 0) := by
  have hi : Tendsto (fun R : ℝ => (R : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).ofReal
  have hx : Tendsto (fun R : ℝ => (x : ℂ) / R) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hi.const_mul (x : ℂ)
  have hp := quadratic_decay G hg (fun R => R) (fun R hR => by simp [abs_of_nonneg hR])
  have hm := quadratic_decay G hg (fun R => -R) (fun R hR => by simp [abs_of_nonneg hR])
  have hd₁ : Tendsto (fun R : ℝ => (x : ℂ) / ((x : ℂ)/R-1)) atTop (𝓝 (-x : ℂ)) := by
    simpa only [Pi.div_apply, zero_sub, div_neg, div_one] using! (tendsto_const_nhds (x := (x : ℂ))).div (hx.sub_const 1) (by norm_num : (0 : ℂ)-1 ≠ 0)
  have hd₂ : Tendsto (fun R : ℝ => (x : ℂ) / ((x : ℂ)/R+1)) atTop (𝓝 (x : ℂ)) := by
    simpa only [Pi.div_apply, zero_add, div_one] using! (tendsto_const_nhds (x := (x : ℂ))).div (hx.add_const 1) (by norm_num : (0 : ℂ)+1 ≠ 0)
  have hh := (hg.2.neg.add (hp.mul hd₁)).add (hm.mul hd₂)
  simp only [neg_zero, zero_mul, add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (|x|+1)] with R hR
  have hpos : 0 < R := by have := abs_nonneg x; linarith
  have hr : (R : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
  have hsub : (x : ℂ) - R ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show x ≠ R by have := le_abs_self x; linarith)
  have hadd : (x : ℂ) + R ≠ 0 := by
    rw [← Complex.ofReal_add, Complex.ofReal_ne_zero]
    have := neg_abs_le x
    linarith
  have hdsub : (x : ℂ)/R-1 ≠ 0 := by
    rw [div_sub_one hr]
    exact div_ne_zero hsub hr
  have hdadd : (x : ℂ)/R+1 ≠ 0 := by
    rw [div_add_one hr]
    exact div_ne_zero hadd hr
  change -((G R + G (-R)) / (R : ℂ)) +
    G R / (R : ℂ)^2 * ((x : ℂ) / ((x : ℂ)/R-1)) +
    G (-R) / (R : ℂ)^2 * ((x : ℂ) / ((x : ℂ)/R+1)) = _
  field_simp [hr, hsub, hadd, hdsub, hdadd]
  ring

private theorem real_ne (x y : ℝ) (h : x ≠ y) : (x : ℂ) - y ≠ 0 := by
  exact sub_ne_zero.mpr (by exact_mod_cast h)

private theorem outside_parts (f G : ℝ → ℂ) (hf : Continuous f)
    (hd : ∀ x, HasDerivAt G (f x) x) (x a b R : ℝ)
    (ha : a < x) (hb : x < b) (hRa : -R ≤ a) (hRb : b ≤ R) :
    CInt f (-R) a x + CInt f b R x =
      (C2 G (-R) a x + C2 G b R x) +
      (G R / ((x : ℂ)-R) - G (-R) / ((x : ℂ)+R)) +
      (G a / ((x : ℂ)-a) - G b / ((x : ℂ)-b)) := by
  rw [integral_parts f G hf hd (-R) a x (by
    intro y hy
    rw [uIcc_of_le hRa] at hy
    exact real_ne x y (by linarith [hy.2])),
    integral_parts f G hf hd b R x (by
      intro y hy
      rw [uIcc_of_le hRb] at hy
      exact real_ne x y (by linarith [hy.1]))]
  push_cast
  ring

private theorem split_outside (f : ℝ → ℂ) (hf : Continuous f)
    (x R : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hR : 3 ≤ R) :
    COut f x (-R) R = CInt f (-R) (-3) x + CInt f 3 R x +
      (CInt f (-3) (x-1) x + CInt f (x+1) 3 x) := by
  have hi (a b : ℝ) (hab : a ≤ b) (habx : b < x ∨ x < a) :
      IntervalIntegrable (fun y : ℝ => f y / ((x : ℂ)-y)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    refine hf.continuousOn.div
      (continuous_const.continuousOn.sub Complex.continuous_ofReal.continuousOn) ?_
    intro y hy
    rw [uIcc_of_le hab] at hy
    apply real_ne x y
    rcases habx with hb | ha <;> linarith [hy.1, hy.2]
  have hleft := intervalIntegral.integral_add_adjacent_intervals
    (hi (-R) (-3) (by linarith) (Or.inl (by linarith)))
    (hi (-3) (x-1) (by linarith) (Or.inl (by linarith)))
  have hright := intervalIntegral.integral_add_adjacent_intervals
    (hi (x+1) 3 (by linarith) (Or.inr (by linarith)))
    (hi 3 R hR (Or.inr (by linarith)))
  unfold COut CInt
  linear_combination -hleft - hright

private theorem moments_real (f g L G : ℝ → ℂ) (hf : Continuous f)
    (hd : ∀ x, HasDerivAt G (f x) x) (hg : Growth G) (h : Fixed f g L)
    (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    ∃ l, Tendsto (fun R : ℝ => T2 G 3 R x) atTop (𝓝 l) := by
  let J := CInt f (-3) (x-1) x + CInt f (x+1) 3 x
  let K := G (-3) / ((x : ℂ)-(-3 : ℝ)) - G 3 / ((x : ℂ)-3)
  refine ⟨(Real.pi : ℂ)*g x - L x - J - K, ?_⟩
  have ht := (((h x).sub_const J).sub (endpoint_limit G hg x)).sub_const K
  simp only [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with R hR
  have ho := outside_parts f G hf hd x (-3) 3 R (by linarith) (by linarith)
    (by linarith) hR
  have hs := split_outside f hf x R hx₀ hx₁ hR
  dsimp [J, K, T2]
  push_cast at ho ⊢
  linear_combination hs + ho

theorem moments (f g L G : ℝ → ℂ) (hf : Continuous f)
    (hd : ∀ x, HasDerivAt G (f x) x) (hg : Growth G) (h : Fixed f g L) : Moments G := by
  intro x hx
  rcases hx with rfl | rfl
  · simpa using moments_real f g L G hf hd hg h 0 (by norm_num) (by norm_num)
  · simpa using moments_real f g L G hf hd hg h 1 (by norm_num) (by norm_num)

theorem approx (f G : ℝ → ℂ) (F : ℂ → ℂ) (hf : Continuous f)
    (hd : ∀ x, HasDerivAt G (f x) x) (hg : Growth G) (hl : TailLimit G F) :
    Approx f (deriv F) := by
  intro x
  obtain ⟨D, hD, heq, hlim⟩ := hl.2 x
  let K : ℂ → ℂ := fun z => G (x-1) / (z-(x-1 : ℝ)) - G (x+1) / (z-(x+1 : ℝ))
  let B : ℂ → ℂ := fun z => D z + K z
  refine ⟨B, ?_, ?_, ?_⟩
  · apply hD.continuousAt.add
    exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (real_ne x (x-1) (by linarith))).sub
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (real_ne x (x+1) (by linarith)))
  · filter_upwards [heq] with z hz
    intro hza
    have hi := integral_parts f G hf hd (x-1) (x+1) z (by
      intro y hy he
      apply hza
      simpa using congrArg Complex.im he)
    rw [hz hza]
    dsimp [B, K]
    linear_combination -hi
  · have ht : Tendsto (fun R : ℝ =>
        (C2 G (-R) (x-1) x + C2 G (x+1) R x) +
        (G R / ((x : ℂ)-R) - G (-R) / ((x : ℂ)+R)) + K x)
        atTop (𝓝 (B x)) := by
      simpa only [add_zero, B] using (hlim.add (endpoint_limit G hg x)).add_const (K x)
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (|x|+2)] with R hR
    exact (outside_parts f G hf hd x (x-1) (x+1) R (by linarith) (by linarith)
      (by have := neg_abs_le x; linarith) (by have := le_abs_self x; linarith)).symm

end IBP

-- 用中心 0 和 1 的两个极限消去核在无穷远的前两项。
namespace TailsG

private def q (w y : ℂ) : ℂ := -1 / (w-y)^2
private def c (z : ℂ) : ℂ := (z^2-Complex.I^2)/2
private def k (z y : ℂ) : ℂ :=
  (z-y)⁻¹ - (Complex.I-y)⁻¹ - (z-Complex.I)*q 0 y - c z*(q 1 y-q 0 y)

private lemma sep {w y : ℂ} (hy : 0 < ‖y‖) (hw : ‖w‖ ≤ ‖y‖/2) :
    ‖y‖/2 ≤ ‖w-y‖ ∧ w-y ≠ 0 := by
  have h := norm_sub_norm_le y w
  rw [norm_sub_rev] at h
  have h' : ‖y‖/2 ≤ ‖w-y‖ := by linarith
  exact ⟨h', norm_pos_iff.mp (by linarith)⟩

private lemma cubic_bound {w y : ℂ} (hy : 0 < ‖y‖) (hw : ‖w‖ ≤ ‖y‖/2) :
    ‖w^3 / (y^3*(w-y))‖ ≤ 2*‖w‖^3 / ‖y‖^4 := by
  have hs := (sep hy hw).1
  simp only [norm_div, norm_mul, norm_pow]
  calc
    ‖w‖^3 / (‖y‖^3*‖w-y‖) ≤ ‖w‖^3 / (‖y‖^3*(‖y‖/2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hs (by positivity))
    _ = 2*‖w‖^3 / ‖y‖^4 := by field_simp

private lemma coeff_bound (z : ℂ) :
    ‖z-Complex.I‖ ≤ 2 * max 1 ‖z‖ ∧ ‖c z‖ ≤ (max 1 ‖z‖)^2 := by
  have hm : 1 ≤ max 1 ‖z‖ := le_max_left _ _
  have hz : ‖z‖ ≤ max 1 ‖z‖ := le_max_right _ _
  constructor
  · calc
      ‖z-Complex.I‖ ≤ ‖z‖+‖Complex.I‖ := norm_sub_le _ _
      _ ≤ 2 * max 1 ‖z‖ := by rw [norm_I]; linarith
  · have h := norm_sub_le (z^2) (Complex.I^2)
    simp only [norm_pow, norm_I, one_pow] at h
    have hz2 : ‖z‖^2 ≤ (max 1 ‖z‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hz _
    dsimp [c]
    rw [norm_div]
    have ht : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
    rw [ht]
    nlinarith [sq_nonneg (max 1 ‖z‖-1)]

private lemma kernel_bound {z y : ℂ} (hy : 2 ≤ ‖y‖) (hz : ‖z‖ ≤ ‖y‖/2) :
    ‖k z y‖ ≤ 20*(max 1 ‖z‖)^3 / ‖y‖^4 := by
  have yp : 0 < ‖y‖ := by linarith
  have y0 : y ≠ 0 := norm_pos_iff.mp yp
  have zi := (sep yp hz).2
  have hi : ‖Complex.I‖ ≤ ‖y‖/2 := by rw [norm_I]; linarith
  have h1 : ‖(1 : ℂ)‖ ≤ ‖y‖/2 := by rw [norm_one]; linarith
  have yi := (sep yp hi).2
  have y1 := (sep yp h1).2
  have e : k z y = z^3/(y^3*(z-y)) - Complex.I^3/(y^3*(Complex.I-y)) -
      c z*((2-3*y)/(y^3*(1-y)^2)) := by
    dsimp [k, q, c]
    field_simp [y0, zi, yi, y1]
    <;> ring
  have he : ‖(2-3*y)/(y^3*(1-y)^2)‖ ≤ 16/‖y‖^4 := by
    have hn : ‖(2 : ℂ)-3*y‖ ≤ 4*‖y‖ := by
      have hn := norm_sub_le (2 : ℂ) (3*y)
      norm_num [norm_mul] at hn
      linarith
    have hd := (sep yp h1).1
    have hd2 : (‖y‖/2)^2 ≤ ‖(1 : ℂ)-y‖^2 :=
      pow_le_pow_left₀ (by positivity) hd _
    rw [norm_div, norm_mul, norm_pow, norm_pow]
    calc
      ‖(2 : ℂ)-3*y‖ / (‖y‖^3*‖(1 : ℂ)-y‖^2) ≤
          (4*‖y‖) / (‖y‖^3*(‖y‖/2)^2) :=
        div_le_div₀ (by positivity) hn (by positivity)
          (mul_le_mul_of_nonneg_left hd2 (by positivity))
      _ = 16/‖y‖^4 := by field_simp <;> ring
  have hm : 1 ≤ max 1 ‖z‖ := le_max_left _ _
  have hzm : ‖z‖ ≤ max 1 ‖z‖ := le_max_right _ _
  have hm2 : (max 1 ‖z‖)^2 ≤ (max 1 ‖z‖)^3 := by
    nlinarith [mul_nonneg (sq_nonneg (max 1 ‖z‖)) (sub_nonneg.mpr hm)]
  have hm3 : 1 ≤ (max 1 ‖z‖)^3 := one_le_pow₀ hm
  have hz3 : ‖z‖^3 ≤ (max 1 ‖z‖)^3 := pow_le_pow_left₀ (norm_nonneg _) hzm _
  rw [e]
  calc
    ‖z^3/(y^3*(z-y)) - Complex.I^3/(y^3*(Complex.I-y)) - c z*((2-3*y)/(y^3*(1-y)^2))‖ ≤
        ‖z^3/(y^3*(z-y))‖ + ‖Complex.I^3/(y^3*(Complex.I-y))‖ +
          ‖c z‖*‖(2-3*y)/(y^3*(1-y)^2)‖ := by
      calc
        _ ≤ ‖z^3/(y^3*(z-y)) - Complex.I^3/(y^3*(Complex.I-y))‖ +
            ‖c z*((2-3*y)/(y^3*(1-y)^2))‖ := norm_sub_le _ _
        _ ≤ _ := by
          rw [norm_mul]
          exact add_le_add
            (norm_sub_le (z^3/(y^3*(z-y))) (Complex.I^3/(y^3*(Complex.I-y)))) le_rfl
    _ ≤ 2*‖z‖^3/‖y‖^4 + 2/‖y‖^4 + (max 1 ‖z‖)^2*(16/‖y‖^4) := by
      gcongr
      · exact cubic_bound yp hz
      · simpa using cubic_bound yp hi
      · exact (coeff_bound z).2
    _ ≤ 20*(max 1 ‖z‖)^3/‖y‖^4 := by
      apply (le_div_iff₀ (by positivity : 0 < ‖y‖^4)).2
      field_simp
      nlinarith

private lemma quot_int (G : ℝ → ℂ) (hG : Continuous G) {a b : ℝ} (w : ℂ)
    (hs : ∀ y ∈ uIcc a b, w-(y : ℂ) ≠ 0) (n : ℕ) :
    IntervalIntegrable (fun y : ℝ => G y/(w-y)^n) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact hG.continuousOn.div ((continuous_const.sub Complex.continuous_ofReal).pow n).continuousOn
    (fun y hy => pow_ne_zero _ (hs y hy))

private lemma split_c2 (G : ℝ → ℂ) (hG : Continuous G) {a b : ℝ}
    (ha : 3 ≤ a) (hab : a ≤ b) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    T2 G a b w = T2 G 3 b w - T2 G 3 a w := by
  have hs : ∀ y : ℝ, 3 ≤ |y| → w-(y : ℂ) ≠ 0 := by
    intro y hy
    apply (sep (by simpa using (show 0 < |y| by linarith)) ?_).2
    simpa only [Complex.norm_real, Real.norm_eq_abs] using (show ‖w‖ ≤ |y|/2 by linarith)
  have hp (l u : ℝ) (hl : 3 ≤ l) (hlu : l ≤ u) :
      IntervalIntegrable (fun y : ℝ => -G y/(w-y)^2) volume l u := by
    apply quot_int (fun y => -G y) hG.neg w _ 2
    intro y hy
    rw [uIcc_of_le hlu] at hy
    exact hs y (le_trans hl (hy.1.trans (le_abs_self _)))
  have hn (l u : ℝ) (hu : u ≤ -3) (hlu : l ≤ u) :
      IntervalIntegrable (fun y : ℝ => -G y/(w-y)^2) volume l u := by
    apply quot_int (fun y => -G y) hG.neg w _ 2
    intro y hy
    rw [uIcc_of_le hlu] at hy
    exact hs y (by rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2])
  have ep := intervalIntegral.integral_add_adjacent_intervals
    (hp 3 a le_rfl ha) (hp a b ha hab)
  have en := intervalIntegral.integral_add_adjacent_intervals
    (hn (-b) (-a) (by linarith) (by linarith))
    (hn (-a) (-3) (by linarith) (by linarith))
  dsimp [T2, C2]
  linear_combination ep + en

private lemma moment_small (G : ℝ → ℂ) (hG : Continuous G) (hm : Moments G)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a : ℝ in atTop, ∀ b : ℝ, a ≤ b →
      ‖T2 G a b 0‖ ≤ η ∧ ‖T2 G a b 1‖ ≤ η := by
  have aux (w : ℂ) (hw : w=0 ∨ w=1) :
      ∀ᶠ a : ℝ in atTop, ∀ b : ℝ, a ≤ b → ‖T2 G a b w‖ ≤ η := by
    obtain ⟨l, hl⟩ := hm w hw
    have hn : ∀ᶠ a : ℝ in atTop, ‖T2 G 3 a w-l‖ < η/2 := by
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hl (η/2) (by positivity))
    obtain ⟨A, hA⟩ := eventually_atTop.1 hn
    filter_upwards [eventually_ge_atTop (max 3 A)] with a ha
    intro b hab
    have h3 : 3 ≤ a := (le_max_left _ _).trans ha
    have hAa : A ≤ a := (le_max_right _ _).trans ha
    have wn : ‖w‖ ≤ 1 := by rcases hw with rfl | rfl <;> norm_num
    rw [split_c2 G hG h3 hab wn]
    have e : T2 G 3 b w-T2 G 3 a w = (T2 G 3 b w-l)-(T2 G 3 a w-l) := by ring
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith [hA a hAa, hA b (hAa.trans hab)])
  filter_upwards [aux 0 (Or.inl rfl), aux 1 (Or.inr rfl)] with a ha hb
  exact fun b hab => ⟨ha b hab, hb b hab⟩

private lemma remainder_formula (G : ℝ → ℂ) (hG : Continuous G) {a b : ℝ} (z : ℂ)
    (hs : ∀ y ∈ uIcc a b, 2 ≤ |y| ∧ ‖z‖ ≤ |y|/2) :
    (∫ y in a..b, G y*k z y) = CInt G a b z - CInt G a b Complex.I -
      (z-Complex.I)*C2 G a b 0 - c z*(C2 G a b 1-C2 G a b 0) := by
  have hn (w : ℂ) (hw : w=z ∨ ‖w‖ ≤ 1) : ∀ y ∈ uIcc a b, w-(y : ℂ) ≠ 0 := by
    intro y hy
    obtain ⟨hy2, hzy⟩ := hs y hy
    apply (sep (by simpa using (show 0 < |y| by linarith)) ?_).2
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rcases hw with rfl | hw
    · exact hzy
    · linarith
  have iz : IntervalIntegrable (fun y : ℝ => G y/(z-y)) volume a b := by
    simpa using quot_int G hG z (hn z (Or.inl rfl)) 1
  have ii : IntervalIntegrable (fun y : ℝ => G y/(Complex.I-y)) volume a b := by
    simpa using quot_int G hG Complex.I (hn _ (Or.inr (by simp))) 1
  have i0 := quot_int (fun y => -G y) hG.neg 0 (hn 0 (Or.inr (by simp))) 2
  have i1 := quot_int (fun y => -G y) hG.neg 1 (hn 1 (Or.inr (by simp))) 2
  have e : (fun y : ℝ => G y*k z y) = (fun y : ℝ =>
      G y/(z-y)-G y/(Complex.I-y)-(z-Complex.I)*(-G y/(0-y)^2)-
      c z*((-G y/(1-y)^2)-(-G y/(0-y)^2))) := by
    funext y
    dsimp [k, q]
    simp only [div_eq_mul_inv]
    ring
  rw [e, intervalIntegral.integral_sub ((iz.sub ii).sub (i0.const_mul _))
      ((i1.sub i0).const_mul _),
    intervalIntegral.integral_sub (iz.sub ii) (i0.const_mul _),
    intervalIntegral.integral_sub iz ii]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i1 i0,
    CInt, C2]

private lemma integral_bound {a b C : ℝ} {f : ℝ → ℂ}
    (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hf : ∀ y ∈ Icc a b, ‖f y‖ ≤ C*(1/y^2)) :
    ‖∫ y in a..b, f y‖ ≤ C/a := by
  have hn : ∀ y ∈ uIcc a b, y ≠ 0 := by
    rw [uIcc_of_le hab]
    intro y hy
    linarith [hy.1]
  have hi : IntervalIntegrable (fun y : ℝ => 1/y^2) volume a b :=
    (continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun y hy => pow_ne_zero _ (hn y hy))).intervalIntegrable
  have hv : (∫ y : ℝ in a..b, 1/y^2) = 1/a-1/b := by
    have hzero : (0 : ℝ) ∉ uIcc a b := by
      rw [uIcc_of_le hab]
      intro h
      linarith [h.1]
    convert integral_zpow (a := a) (b := b) (n := -2)
      (Or.inr ⟨by norm_num, hzero⟩) using 1 <;>
      norm_num [zpow_neg, one_div] <;> ring
  calc
    ‖∫ y in a..b, f y‖ ≤ ∫ y in a..b, C*(1/y^2) :=
      intervalIntegral.norm_integral_le_of_norm_le hab
        (Filter.Eventually.of_forall fun y hy => hf y ⟨hy.1.le, hy.2⟩) (hi.const_mul C)
    _ = C*(1/a-1/b) := by rw [intervalIntegral.integral_const_mul, hv]
    _ ≤ C/a := by
      have hb : 0 < b := ha.trans_le hab
      calc
        C*(1/a-1/b) = C/a-C/b := by ring
        _ ≤ C/a := sub_le_self _ (div_nonneg hC hb.le)

private lemma remainder_bound (G : ℝ → ℂ) {a b δ : ℝ} (ha : 2 ≤ a)
    (hab : a ≤ b) (hd : 0 ≤ δ)
    (hg : ∀ y : ℝ, a ≤ |y| → ‖G y‖ ≤ δ*|y|^2)
    {z : ℂ} (hz : ‖z‖ ≤ a/2) :
    ‖∫ y in -b..-a, G y*k z y‖ + ‖∫ y in a..b, G y*k z y‖ ≤
      40*δ*(max 1 ‖z‖)^3/a := by
  have hn (y : ℝ) (hy : a ≤ |y|) :
      ‖G y*k z y‖ ≤ (20*δ*(max 1 ‖z‖)^3)*(1/|y|^2) := by
    have hy0 : 0 < |y| := by linarith
    have hk : ‖k z (y : ℂ)‖ ≤ 20*(max 1 ‖z‖)^3/|y|^4 := by
      have hys : 2 ≤ ‖(y : ℂ)‖ := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using ha.trans hy
      have hzs : ‖z‖ ≤ ‖(y : ℂ)‖/2 := by
        simp only [Complex.norm_real, Real.norm_eq_abs]
        linarith
      simpa only [Complex.norm_real, Real.norm_eq_abs] using kernel_bound hys hzs
    rw [norm_mul]
    calc
      ‖G y‖*‖k z (y : ℂ)‖ ≤ (δ*|y|^2)*(20*(max 1 ‖z‖)^3/|y|^4) :=
        mul_le_mul (hg y hy) hk (norm_nonneg _) (by positivity)
      _ = (20*δ*(max 1 ‖z‖)^3)*(1/|y|^2) := by field_simp
  have hp : ‖∫ y in a..b, G y*k z y‖ ≤ (20*δ*(max 1 ‖z‖)^3)/a := by
    apply integral_bound (by linarith) hab (by positivity)
    intro y hy
    have yp : 0 ≤ y := by linarith [hy.1]
    simpa only [abs_of_nonneg yp] using hn y (by simpa only [abs_of_nonneg yp] using hy.1)
  have hm : ‖∫ y in -b..-a, G y*k z y‖ ≤ (20*δ*(max 1 ‖z‖)^3)/a := by
    rw [← intervalIntegral.integral_comp_neg]
    apply integral_bound (by linarith) hab (by positivity)
    intro y hy
    have yp : 0 ≤ y := by linarith [hy.1]
    simpa only [abs_neg, abs_of_nonneg yp] using hn (-y)
      (by simpa only [abs_neg, abs_of_nonneg yp] using hy.1)
  calc
    _ ≤ (20*δ*(max 1 ‖z‖)^3)/a + (20*δ*(max 1 ‖z‖)^3)/a := add_le_add hm hp
    _ = _ := by ring

theorem tails (G : ℝ → ℂ) (hG : Continuous G) (hg : Growth G) (hm : Moments G) : Tails G := by
  intro ε hε
  have hd : 0 < ε/100 := by positivity
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hg.1 (ε/100) hd)
  filter_upwards [eventually_ge_atTop (max 3 A), moment_small G hG hm (η := ε/10) (by positivity)]
    with a ha hmom
  intro b hab z hz
  have ha3 : 3 ≤ a := (le_max_left _ _).trans ha
  have haA : A ≤ a := (le_max_right _ _).trans ha
  have hap : 0 < a := by linarith
  have growth : ∀ y : ℝ, a ≤ |y| → ‖G y‖ ≤ (ε/100)*|y|^2 := by
    intro y hy
    exact hA |y| (haA.trans hy) y le_rfl
  have hs (y : ℝ) (hy : a ≤ |y|) : 2 ≤ |y| ∧ ‖z‖ ≤ |y|/2 := by
    constructor <;> linarith
  have ep := remainder_formula G hG z (a := a) (b := b) (by
    intro y hy
    rw [uIcc_of_le hab] at hy
    exact hs y (hy.1.trans (le_abs_self _)))
  have en := remainder_formula G hG z (a := -b) (b := -a) (by
    intro y hy
    rw [uIcc_of_le (neg_le_neg hab)] at hy
    apply hs
    rw [abs_of_nonpos (by linarith [hy.2])]
    linarith [hy.2])
  have er : T1 G a b z-T1 G a b Complex.I =
      (z-Complex.I)*T2 G a b 0+c z*(T2 G a b 1-T2 G a b 0)+
        ((∫ y in -b..-a, G y*k z y)+(∫ y in a..b, G y*k z y)) := by
    dsimp [T1, T2]
    linear_combination -en-ep
  have hr := remainder_bound G (by linarith : 2 ≤ a) hab (le_of_lt hd) growth hz
  obtain ⟨h0, h1⟩ := hmom b hab
  have hm1 : 1 ≤ max 1 ‖z‖ := le_max_left _ _
  have hm2 : max 1 ‖z‖ ≤ (max 1 ‖z‖)^2 := by nlinarith
  have hma : max 1 ‖z‖ ≤ a/2 := max_le (by linarith) hz
  have hc := coeff_bound z
  have hmomdiff : ‖T2 G a b 1-T2 G a b 0‖ ≤ 2*(ε/10) :=
    (norm_sub_le _ _).trans (by linarith)
  have hr' : 40*(ε/100)*(max 1 ‖z‖)^3/a ≤ (ε/5)*(max 1 ‖z‖)^2 := by
    apply (div_le_iff₀ hap).2
    have hh := mul_le_mul_of_nonneg_left hma
      (show 0 ≤ (ε/5)*(max 1 ‖z‖)^2 by positivity)
    nlinarith
  rw [er]
  calc
    _ ≤ ‖(z-Complex.I)*T2 G a b 0‖ + ‖c z*(T2 G a b 1-T2 G a b 0)‖ +
        (‖∫ y in -b..-a, G y*k z y‖+‖∫ y in a..b, G y*k z y‖) := by
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (2*max 1 ‖z‖)*(ε/10)+(max 1 ‖z‖)^2*(2*(ε/10))+
        (ε/5)*(max 1 ‖z‖)^2 := by
      simp only [norm_mul]
      exact add_le_add (add_le_add
        (mul_le_mul hc.1 h0 (norm_nonneg _) (by positivity))
        (mul_le_mul hc.2 hmomdiff (norm_nonneg _) (by positivity))) (hr.trans hr')
    _ ≤ ε*(max 1 ‖z‖)^2 := by
      have hh := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ ε/5 by positivity)
      nlinarith [sq_nonneg (max 1 ‖z‖)]

end TailsG

-- 归一化 Cauchy 积分在实轴外局部一致收敛。
namespace LimG

open scoped Interval

lemma intable (G : ℝ → ℂ) (hG : Continuous G) {a b : ℝ} {z : ℂ}
    (hz : ∀ y ∈ uIcc a b, z ≠ (y : ℂ)) :
    IntervalIntegrable (fun y => G y / (z - y)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact hG.continuousOn.div (continuous_const.sub Complex.continuous_ofReal).continuousOn
    (fun y hy => sub_ne_zero.mpr (hz y hy))

lemma cint_deriv (G : ℝ → ℂ) (hG : Continuous G) {a b : ℝ} {z : ℂ}
    (hz : ∀ y ∈ uIcc a b, z ≠ (y : ℂ)) : HasDerivAt (CInt G a b) (C2 G a b z) z := by
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_uIcc.exists_isMinOn (nonempty_uIcc : (uIcc a b).Nonempty)
    ((continuous_const : Continuous (fun _ : ℝ => z)).sub Complex.continuous_ofReal).norm.continuousOn
  let d := ‖z - (y₀ : ℂ)‖ / 2
  have hd : 0 < d := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz y₀ hy₀)))
  have hb : ∀ w ∈ ball z d, ∀ y ∈ uIcc a b, d ≤ ‖w - (y : ℂ)‖ := by
    intro w hw y hy
    have hm' : ‖z - (y₀ : ℂ)‖ ≤ ‖z - (y : ℂ)‖ := hmin hy
    have hm : 2*d ≤ ‖z - (y : ℂ)‖ := by dsimp [d]; linarith
    have hw' : ‖z - w‖ < d := by simpa [dist_eq_norm, norm_sub_rev] using hw
    have htri : ‖z - (y : ℂ)‖ ≤ ‖z - w‖ + ‖w - (y : ℂ)‖ := by
      simpa only [dist_eq_norm] using dist_triangle z w (y : ℂ)
    linarith
  have hn : ∀ w ∈ ball z d, ∀ y ∈ uIcc a b, w - (y : ℂ) ≠ 0 := by
    intro w hw y hy
    exact norm_pos_iff.mp (hd.trans_le (hb w hw y hy))
  have hcont (w : ℂ) : AEStronglyMeasurable (fun y : ℝ => G y / (w - y))
      (volume.restrict (Ι a b)) :=
    (hG.measurable.div (measurable_const.sub Complex.continuous_ofReal.measurable)).aestronglyMeasurable
  have hcont' : AEStronglyMeasurable (fun y : ℝ => -G y / (z - y)^2)
      (volume.restrict (Ι a b)) :=
    (hG.measurable.neg.div ((measurable_const.sub Complex.continuous_ofReal.measurable).pow_const 2)).aestronglyMeasurable
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w y => G y / (w - y)) (F' := fun w y => -G y / (w - y)^2)
    (bound := fun y => ‖G y‖ / d^2) (ball_mem_nhds z hd)
    (Filter.Eventually.of_forall hcont) (intable G hG hz) hcont' ?_
    ((hG.norm.div_const (d^2)).intervalIntegrable a b) ?_).2
  · exact Filter.Eventually.of_forall fun y hy w hw => by
      simp only [norm_div, norm_neg, norm_pow]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hd)
        (pow_le_pow_left₀ hd.le (hb w hw y (uIoc_subset_uIcc hy)) 2)
  · exact Filter.Eventually.of_forall fun y hy w hw => by
      simpa using! (hasDerivAt_const w (G y)).div ((hasDerivAt_id w).sub_const (y : ℂ))
        (hn w hw y (uIoc_subset_uIcc hy))

lemma away_ne {z : ℂ} (hz : Away z) (y : ℝ) : z ≠ (y : ℂ) := by
  intro h
  exact hz (by simpa [h])

lemma cint_add (G : ℝ → ℂ) (hG : Continuous G) {a b c : ℝ} {z : ℂ}
    (hab : ∀ y ∈ uIcc a b, z ≠ (y : ℂ)) (hbc : ∀ y ∈ uIcc b c, z ≠ (y : ℂ)) :
    CInt G a b z + CInt G b c z = CInt G a c z :=
  intervalIntegral.integral_add_adjacent_intervals (intable G hG hab) (intable G hG hbc)

lemma primitive_diff (G : ℝ → ℂ) (hG : Continuous G) (a b : ℝ) {z : ℂ} (hz : Away z) :
    Primitive G b z - Primitive G a z = T1 G a b z - T1 G a b I := by
  have hi : Away I := by simp [Away]
  have he (w : ℂ) (hw : Away w) :
      CInt G (-b) b w = CInt G (-b) (-a) w + CInt G (-a) a w + CInt G a b w := by
    rw [cint_add G hG (fun y _ => away_ne hw y) (fun y _ => away_ne hw y),
      cint_add G hG (fun y _ => away_ne hw y) (fun y _ => away_ne hw y)]
  unfold Primitive T1
  rw [he z hz, he I hi]
  ring

lemma uniform_cauchy (G : ℝ → ℂ) (ht : Tails G) (H : ℝ → ℂ → ℂ) (s : Set ℂ)
    (M : ℝ) (hM : ∀ z ∈ s, ‖z‖ ≤ M)
    (hinc : ∀ᶠ a : ℝ in atTop, ∀ b, a ≤ b → ∀ z ∈ s,
      H b z - H a z = T1 G a b z - T1 G a b I) :
    UniformCauchySeqOn H atTop s := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  let C := (max 1 M)^2
  have hC : 0 < C := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((ht (ε / 2 / C) (div_pos (half_pos hε) hC)).and (hinc.and (eventually_ge_atTop (2 * M))))
  refine ⟨N, ?_⟩
  have hbound (a b : ℝ) (ha : N ≤ a) (hab : a ≤ b) (z : ℂ) (hz : z ∈ s) :
      ‖H b z - H a z‖ < ε := by
    rcases hN a ha with ⟨htail, hi, hsize⟩
    rw [hi b hab z hz]
    have h := htail b hab z (by linarith [hM z hz])
    have hm : (max 1 ‖z‖)^2 ≤ C :=
      pow_le_pow_left₀ (by positivity) (max_le_max_left 1 (hM z hz)) 2
    have hh := mul_le_mul_of_nonneg_left hm (le_of_lt (div_pos (half_pos hε) hC))
    have he : ε / 2 / C * C = ε / 2 := div_mul_cancel₀ _ (ne_of_gt hC)
    linarith
  intro a ha b hb z hz
  rcases le_total a b with hab | hba
  · simpa [dist_eq_norm, norm_sub_rev] using hbound a b ha hab z hz
  · simpa [dist_eq_norm] using hbound b a hb hba z hz

lemma uniform_limit {H : ℝ → ℂ → ℂ} {s : Set ℂ} (h : UniformCauchySeqOn H atTop s) :
    TendstoUniformlyOn H (fun z => limUnder atTop (fun R => H R z)) atTop s :=
  h.tendstoUniformlyOn_of_tendsto fun z hz => (h.cauchySeq hz).tendsto_limUnder

lemma primitive_uniform (G : ℝ → ℂ) (hG : Continuous G) (ht : Tails G)
    (s : Set ℂ) (M : ℝ) (hM : ∀ z ∈ s, ‖z‖ ≤ M) (hs : ∀ z ∈ s, Away z) :
    TendstoUniformlyOn (Primitive G)
      (fun z => limUnder atTop (fun R => Primitive G R z)) atTop s := by
  apply uniform_limit
  exact uniform_cauchy G ht (Primitive G) s M hM
    (Filter.Eventually.of_forall fun a b _ z hz => primitive_diff G hG a b (hs z hz))

lemma primitive_holo (G : ℝ → ℂ) (hG : Continuous G) (ht : Tails G) :
    (∀ z : ℂ, Away z → DifferentiableAt ℂ
      (fun z => limUnder atTop (fun R => Primitive G R z)) z) ∧
    (∀ z : ℂ, Away z → Tendsto (fun R => Primitive G R z) atTop
      (𝓝 (limUnder atTop (fun R => Primitive G R z)))) := by
  have hopen : IsOpen {z : ℂ | Away z} :=
    isOpen_ne_fun Complex.continuous_im continuous_const
  have hu (M : ℝ) := primitive_uniform G hG ht
    ({z : ℂ | Away z} ∩ ball 0 M) M
    (fun z hz => (by simpa using hz.2 : ‖z‖ < M).le) (fun _ hz => hz.1)
  constructor
  · intro z hz
    have hmem : z ∈ {z : ℂ | Away z} ∩ ball 0 (‖z‖ + 1) := ⟨hz, by simp⟩
    have hd : ∀ᶠ R : ℝ in atTop,
        DifferentiableOn ℂ (Primitive G R) ({z : ℂ | Away z} ∩ ball 0 (‖z‖ + 1)) := by
      exact Filter.Eventually.of_forall fun R w hw =>
        ((cint_deriv G hG (fun y _ => away_ne hw.1 y)).sub_const
          (CInt G (-R) R I)).differentiableAt.differentiableWithinAt
    exact ((hu (‖z‖ + 1)).tendstoLocallyUniformlyOn.differentiableOn hd
      (hopen.inter isOpen_ball)).differentiableAt ((hopen.inter isOpen_ball).mem_nhds hmem)
  · intro z hz
    exact (hu (‖z‖ + 1)).tendsto_at ⟨hz, by simp⟩

def Outer (G : ℝ → ℂ) (x R : ℝ) (z : ℂ) :=
  CInt G (-R) (x-1) z + CInt G (x+1) R z - CInt G (-R) R I

def V (x : ℝ) : Set ℂ := ball (x : ℂ) (1/2)

lemma v_ne (x : ℝ) {z : ℂ} (hz : z ∈ V x) {y : ℝ}
    (hy : y ≤ x - 1 ∨ x + 1 ≤ y) : z ≠ (y : ℂ) := by
  intro h
  have hh : |y-x| < 1/2 := by
    simpa [V, h, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hz
  rcases hy with hy | hy <;> rcases abs_lt.mp hh with ⟨h1,h2⟩ <;> linarith

lemma left_ne (x : ℝ) {z : ℂ} (hz : z ∈ V x) {a b : ℝ}
    (ha : a ≤ x-1) (hb : b ≤ x-1) : ∀ y ∈ uIcc a b, z ≠ (y : ℂ) := by
  intro y hy
  exact v_ne x hz (Or.inl (hy.2.trans (max_le ha hb)))

lemma right_ne (x : ℝ) {z : ℂ} (hz : z ∈ V x) {a b : ℝ}
    (ha : x+1 ≤ a) (hb : x+1 ≤ b) : ∀ y ∈ uIcc a b, z ≠ (y : ℂ) := by
  intro y hy
  exact v_ne x hz (Or.inr ((le_min ha hb).trans hy.1))

lemma cutoff (x R : ℝ) (hR : |x| + 2 ≤ R) : -R ≤ x-1 ∧ x+1 ≤ R := by
  constructor <;> linarith [le_abs_self x, neg_abs_le x]

lemma outer_deriv (G : ℝ → ℂ) (hG : Continuous G) (x R : ℝ)
    (hR : |x| + 2 ≤ R) {z : ℂ} (hz : z ∈ V x) :
    HasDerivAt (Outer G x R) (C2 G (-R) (x-1) z + C2 G (x+1) R z) z := by
  exact ((cint_deriv G hG (left_ne x hz (cutoff x R hR).1 le_rfl)).add
    (cint_deriv G hG (right_ne x hz le_rfl (cutoff x R hR).2))).sub_const _

lemma outer_diff (G : ℝ → ℂ) (hG : Continuous G) (x a b : ℝ)
    (ha : |x| + 2 ≤ a) (hab : a ≤ b) {z : ℂ} (hz : z ∈ V x) :
    Outer G x b z - Outer G x a z = T1 G a b z - T1 G a b I := by
  have hb := ha.trans hab
  have h1 := cint_add G hG (left_ne x hz (cutoff x b hb).1 (cutoff x a ha).1)
    (left_ne x hz (cutoff x a ha).1 le_rfl)
  have h2 := cint_add G hG (right_ne x hz le_rfl (cutoff x a ha).2)
    (right_ne x hz (cutoff x a ha).2 (cutoff x b hb).2)
  have hi : Away I := by simp [Away]
  have h3 := cint_add G hG (a := -b) (b := -a) (c := a) (z := I)
    (fun y _ => away_ne hi y) (fun y _ => away_ne hi y)
  have h4 := cint_add G hG (a := -b) (b := a) (c := b) (z := I)
    (fun y _ => away_ne hi y) (fun y _ => away_ne hi y)
  unfold Outer T1
  linear_combination -h1 - h2 + h3 + h4

lemma outer_uniform (G : ℝ → ℂ) (hG : Continuous G) (ht : Tails G) (x : ℝ) :
    TendstoUniformlyOn (Outer G x)
      (fun z => limUnder atTop (fun R => Outer G x R z)) atTop (V x) := by
  apply uniform_limit
  apply uniform_cauchy G ht (Outer G x) (V x) (|x| + 1)
  · intro z hz
    have h := norm_add_le (z - (x : ℂ)) (x : ℂ)
    have hz' : ‖z - (x : ℂ)‖ < 1/2 := by simpa [V, dist_eq_norm] using hz
    simp only [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h
    linarith
  · filter_upwards [eventually_ge_atTop (|x| + 2)] with a ha b hab z hz
    exact outer_diff G hG x a b ha hab hz

lemma primitive_outer (G : ℝ → ℂ) (hG : Continuous G) (x R : ℝ)
    {z : ℂ} (hz : Away z) :
    Primitive G R z = CInt G (x-1) (x+1) z + Outer G x R z := by
  have h1 := cint_add G hG (a := -R) (b := x-1) (c := x+1) (z := z)
    (fun y _ => away_ne hz y) (fun y _ => away_ne hz y)
  have h2 := cint_add G hG (a := -R) (b := x+1) (c := R) (z := z)
    (fun y _ => away_ne hz y) (fun y _ => away_ne hz y)
  unfold Primitive Outer
  linear_combination -h1 - h2

theorem limit (G : ℝ → ℂ) (hG : Continuous G) (ht : Tails G) :
    ∃ F, (∀ z : ℂ, Away z → DifferentiableAt ℂ F z) ∧ TailLimit G F := by
  let F : ℂ → ℂ := fun z => limUnder atTop (fun R => Primitive G R z)
  obtain ⟨hF, hlim⟩ := primitive_holo G hG ht
  refine ⟨F, hF, hlim, ?_⟩
  intro x
  let H : ℂ → ℂ := fun z => limUnder atTop (fun R => Outer G x R z)
  have hu : TendstoUniformlyOn (Outer G x) H atTop (V x) := outer_uniform G hG ht x
  have ho : IsOpen (V x) := isOpen_ball
  have hx : (x : ℂ) ∈ V x := mem_ball_self (by norm_num)
  have hh : ∀ᶠ R : ℝ in atTop, DifferentiableOn ℂ (Outer G x R) (V x) := by
    filter_upwards [eventually_ge_atTop (|x| + 2)] with R hR z hz
    exact (outer_deriv G hG x R hR hz).differentiableAt.differentiableWithinAt
  have hH : DifferentiableOn ℂ H (V x) := hu.tendstoLocallyUniformlyOn.differentiableOn hh ho
  have he : ∀ z ∈ V x, Away z → F z = CInt G (x-1) (x+1) z + H z := by
    intro z hz hza
    apply tendsto_nhds_unique (hlim z hza)
    exact (tendsto_const_nhds.add (hu.tendsto_at hz)).congr'
      (Filter.Eventually.of_forall fun R => (primitive_outer G hG x R hza).symm)
  refine ⟨deriv H, (hH.deriv ho).differentiableAt (ho.mem_nhds hx), ?_, ?_⟩
  · filter_upwards [ho.mem_nhds hx] with z hz hza
    have ha : IsOpen {w : ℂ | Away w} := isOpen_ne_fun Complex.continuous_im continuous_const
    have he' : F =ᶠ[𝓝 z] (fun w => CInt G (x-1) (x+1) w + H w) := by
      filter_upwards [ho.mem_nhds hz, ha.mem_nhds hza] with w hw hwa
      exact he w hw hwa
    rw [he'.deriv_eq]
    exact ((cint_deriv G hG (fun y _ => away_ne hza y)).add
      (hH.differentiableAt (ho.mem_nhds hz)).hasDerivAt).deriv
  · apply ((hu.tendstoLocallyUniformlyOn.deriv hh ho).tendsto_at hx).congr'
    filter_upwards [eventually_ge_atTop (|x| + 2)] with R hR
    exact (outer_deriv G hG x R hR hx).deriv

end LimG

-- 估计归一化原函数在远处的增长。
namespace GrowF

lemma denom (z : ℂ) (hz : Away z) (y : ℝ) : z - (y : ℂ) ≠ 0 := by
  intro h
  apply hz
  have := congrArg Complex.im h
  simpa using this

lemma integrable (G : ℝ → ℂ) (hc : Continuous G) (z : ℂ) (hz : Away z)
    (a b : ℝ) : IntervalIntegrable (fun y : ℝ => G y / (z - y)) volume a b := by
  exact (hc.div (continuous_const.sub Complex.continuous_ofReal)
    (denom z hz)).intervalIntegrable a b

lemma primitive_sub (G : ℝ → ℂ) (hc : Continuous G) (a b : ℝ)
    (z : ℂ) (hz : Away z) :
    Primitive G b z - Primitive G a z = T1 G a b z - T1 G a b I := by
  have hI : Away I := by simp [Away]
  have add (w : ℂ) (hw : Away w) :
      CInt G (-b) b w = CInt G (-b) (-a) w + CInt G (-a) a w + CInt G a b w := by
    unfold CInt
    rw [intervalIntegral.integral_add_adjacent_intervals
      (integrable G hc w hw (-b) (-a)) (integrable G hc w hw (-a) a),
      intervalIntegral.integral_add_adjacent_intervals
      (integrable G hc w hw (-b) a) (integrable G hc w hw a b)]
  unfold Primitive T1
  rw [add z hz, add I hI]
  ring

lemma cint_bound (G : ℝ → ℂ) (R C : ℝ) (hR : 0 ≤ R) (z : ℂ)
    (h : ∀ y : ℝ, |y| ≤ 2 * R → ‖G y / (z - y)‖ ≤ C) :
    ‖CInt G (-(2*R)) (2*R) z‖ ≤ C * (4*R) := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -(2*R)) (b := 2*R) (f := fun y : ℝ => G y / (z-y))
    (C := C) (fun y hy => h y (by
      rw [Set.uIoc_of_le (by linarith)] at hy
      exact abs_le.mpr ⟨le_of_lt hy.1, hy.2⟩))
  simpa only [CInt, show 2*R - -(2*R) = 4*R by ring,
    abs_of_nonneg (by positivity : 0 ≤ 4*R)] using hb

theorem grow (G : ℝ → ℂ) (F : ℂ → ℂ) (hc : Continuous G) (hg : Growth G)
    (ht : Tails G) (hl : TailLimit G F) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ R → Away z →
      ‖F z‖ ≤ ε * R^3 / |z.im| := by
  intro ε hε
  let δ := ε / 32
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨A, hA⟩ := (eventually_atTop.1 (hg.1 δ hδ))
  obtain ⟨B, hB⟩ := (eventually_atTop.1 (ht δ hδ))
  let S := max 1 A
  have hS : 1 ≤ S := le_max_left _ _
  have hAS : A ≤ S := le_max_right _ _
  filter_upwards [eventually_ge_atTop (max (max 1 S) (max (S^2) B))] with R hR
  have hR1 : 1 ≤ R := (le_max_left 1 S).trans ((le_max_left _ _).trans hR)
  have hSR : S ≤ R := (le_max_right 1 S).trans ((le_max_left _ _).trans hR)
  have hS2R : S^2 ≤ R := (le_max_left (S^2) B).trans ((le_max_right _ _).trans hR)
  have hBR : B ≤ R := (le_max_right (S^2) B).trans ((le_max_right _ _).trans hR)
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  intro z hz hza
  have him : 0 < |z.im| := abs_pos.mpr hza
  have himR : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hz
  have htail : ‖F z - Primitive G (2*R) z‖ ≤ δ * R^2 := by
    apply le_of_tendsto (((hl.1 z hza).sub_const (Primitive G (2*R) z)).norm)
    filter_upwards [eventually_ge_atTop (2*R)] with b hb
    rw [primitive_sub G hc (2*R) b z hza]
    have hh := hB (2*R) (by linarith) b hb z (by linarith)
    exact hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (max_le hR1 hz) 2) hδ.le)
  have hmain : ‖CInt G (-(2*R)) (2*R) z‖ ≤ 16*δ*R^3 / |z.im| := by
    have hh := cint_bound G R (δ*(2*R)^2 / |z.im|) hR0.le z (by
      intro y hy
      rw [norm_div]
      have hd : |z.im| ≤ ‖z - (y : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm (z - (y : ℂ))
      exact div_le_div₀ (by positivity) (hA (2*R) (by linarith) y hy) him hd)
    convert hh using 1 <;> ring
  have hconst : ‖CInt G (-(2*R)) (2*R) I‖ ≤ 8*δ*R^2 := by
    have hh := cint_bound G R (2*δ*R) hR0.le I (by
      intro y hy
      have hd1 : 1 ≤ ‖I - (y : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm (I - (y : ℂ))
      have hdy : |y| ≤ ‖I - (y : ℂ)‖ := by
        simpa using Complex.abs_re_le_norm (I - (y : ℂ))
      rw [norm_div]
      by_cases hyS : |y| ≤ S
      · calc
          ‖G y‖ / ‖I - (y : ℂ)‖ ≤ (δ*S^2) / 1 :=
            div_le_div₀ (by positivity) (hA S hAS y hyS) zero_lt_one hd1
          _ ≤ 2*δ*R := by
            simp only [div_one]
            have := mul_le_mul_of_nonneg_left hS2R hδ.le
            nlinarith
      · have hy0 : 0 < |y| := by linarith
        calc
          ‖G y‖ / ‖I - (y : ℂ)‖ ≤ (δ*|y|^2) / |y| :=
            div_le_div₀ (by positivity) (hA |y| (by linarith) y le_rfl) hy0 hdy
          _ = δ*|y| := by field_simp
          _ ≤ 2*δ*R := by nlinarith)
    convert hh using 1 <;> ring
  have hsum : ‖F z‖ ≤ δ*R^2 + (16*δ*R^3/|z.im| + 8*δ*R^2) := by
    calc
      ‖F z‖ ≤ ‖F z - Primitive G (2*R) z‖ + ‖Primitive G (2*R) z‖ :=
        by simpa only [sub_add_cancel] using
          norm_add_le (F z - Primitive G (2*R) z) (Primitive G (2*R) z)
      _ ≤ δ*R^2 + (‖CInt G (-(2*R)) (2*R) z‖ + ‖CInt G (-(2*R)) (2*R) I‖) :=
        add_le_add htail (norm_sub_le _ _)
      _ ≤ _ := add_le_add le_rfl (add_le_add hmain hconst)
  apply hsum.trans
  apply (le_div_iff₀ him).2
  have hmul : R^2 * |z.im| ≤ R^3 := by
    calc
      R^2 * |z.im| ≤ R^2 * R := mul_le_mul_of_nonneg_left himR (sq_nonneg R)
      _ = R^3 := by ring
  have heq : (δ*R^2 + (16*δ*R^3/|z.im| + 8*δ*R^2)) * |z.im| =
      9*δ*(R^2*|z.im|) + 16*δ*R^3 := by field_simp; ring
  rw [heq]
  have hh := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 9*δ by positivity)
  have hp : 0 ≤ δ*R^3 := by positivity
  dsimp [δ] at *
  nlinarith

end GrowF

-- 以局部主值计算 Cauchy 积分在两侧的竖直极限。
namespace Jump

private def q (t y : ℝ) : ℝ := t / (t ^ 2 + y ^ 2)

private lemma q_cont {t : ℝ} (ht : 0 < t) : Continuous (q t) := by
  unfold q
  exact continuous_const.div (continuous_const.add (continuous_id.pow 2))
    (fun y => ne_of_gt (by positivity))

private lemma q_integral {t : ℝ} (ht : 0 < t) :
    (∫ y in (0 : ℝ)..1, q t y) = Real.arctan (1 / t) := by
  have hd (y : ℝ) : HasDerivAt (fun y : ℝ => Real.arctan (y / t)) (q t y) y := by
    convert ((hasDerivAt_id y).div_const t).arctan using 1
    <;> dsimp [q]
    <;> field_simp [ht.ne']
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    ((q_cont ht).intervalIntegrable 0 1)

private lemma q_mass : Tendsto (fun t : ℝ => ∫ y in (0 : ℝ)..1, q t y)
    (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  refine (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
    tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [one_div, Function.comp_apply] using (q_integral ht).symm

private lemma q_zero (h : ℝ → ℝ) (hh : Continuous h) (h0 : h 0 = 0) :
    Tendsto (fun t : ℝ => ∫ y in (0 : ℝ)..1, q t y * h y)
      (𝓝[>] 0) (𝓝 0) := by
  let p : ℝ → ℝ → ℝ := fun t y => (2 / Real.pi) * q t y
  have hp : Tendsto (fun t : ℝ => ∫ y in Ioc (0 : ℝ) 1, p t y)
      (𝓝[>] 0) (𝓝 1) := by
    have hm := q_mass.const_mul (2 / Real.pi)
    have he : (2 / Real.pi) * (Real.pi / 2) = 1 := by
      field_simp
    rw [he] at hm
    simpa only [p, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul] using hm
  have hu : ∀ u : Set ℝ, IsOpen u → 0 ∈ u →
      TendstoUniformlyOn p 0 (𝓝[>] 0) (Ioc 0 1 \ u) := by
    intro u huo hu0
    obtain ⟨δ, hδ, hδu⟩ := Metric.isOpen_iff.mp huo 0 hu0
    apply tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hz : Tendsto (fun t : ℝ => (2 / Real.pi) * t / δ ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (hi.const_mul (2 / Real.pi)).div_const (δ ^ 2)
    filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp hz).2 ε hε] with t ht hte y hy
    change 0 < t at ht
    have hδy : δ ≤ y := by
      by_contra hn
      apply hy.2
      apply hδu
      simpa [Real.dist_eq, abs_of_pos hy.1.1] using (lt_of_not_ge hn)
    have hden : δ ^ 2 ≤ t ^ 2 + y ^ 2 := by nlinarith [sq_nonneg t]
    have hb : p t y ≤ (2 / Real.pi) * t / δ ^ 2 := by
      dsimp [p, q]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hp0 : 0 ≤ p t y := by dsimp [p, q]; positivity
    simpa only [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_of_nonneg hp0]
      using hb.trans_lt hte
  have hz := tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto_aux
    (μ := volume) (l := 𝓝[>] (0 : ℝ)) (x₀ := 0)
    (s := Ioc (0 : ℝ) 1) (t := Ioc (0 : ℝ) 1) (φ := p) (g := h)
    measurableSet_Ioc measurableSet_Ioc (Subset.refl _) self_mem_nhdsWithin
    (by filter_upwards [self_mem_nhdsWithin] with t ht y hy; change 0 < t at ht; dsimp [p, q]; positivity)
    hu hp
    (by filter_upwards [self_mem_nhdsWithin] with t ht
        exact (continuous_const.mul (q_cont ht)).aestronglyMeasurable)
    ((hh.intervalIntegrable 0 1).1)
    (by simpa only [h0] using
      ((hh.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds))
  have hz' := hz.const_mul (Real.pi / 2)
  have he : (Real.pi / 2) * (2 / Real.pi) = 1 := by field_simp
  simp only [smul_eq_mul, p, mul_assoc, integral_const_mul] at hz'
  simp only [← mul_assoc, he, one_mul, mul_zero] at hz'
  simpa only [intervalIntegral.integral_of_le zero_le_one] using hz'

private def k (s b t y : ℝ) : ℂ := ((s * t : ℝ) : ℂ) * I + ((b * y : ℝ) : ℂ)

private lemma sign_abs {s : ℝ} (hs : s = 1 ∨ s = -1) : |s| = 1 := by
  rcases hs with rfl | rfl <;> norm_num

private lemma k_bounds {s b t y : ℝ} (hs : s = 1 ∨ s = -1)
    (hb : b = 1 ∨ b = -1) (ht : 0 < t) (hy : 0 ≤ y) :
    t ≤ ‖k s b t y‖ ∧ y ≤ ‖k s b t y‖ := by
  constructor
  · simpa [k, abs_mul, sign_abs hs, abs_of_pos ht] using abs_im_le_norm (k s b t y)
  · simpa [k, abs_mul, sign_abs hb, abs_of_nonneg hy] using abs_re_le_norm (k s b t y)

private lemma k_ne {s b t y : ℝ} (hs : s = 1 ∨ s = -1) (ht : 0 < t) :
    k s b t y ≠ 0 := by
  intro he
  have := congrArg Complex.im he
  simp [k] at this
  rcases hs with rfl | rfl <;> simp_all

private lemma k_cont {s b t : ℝ} (hs : s = 1 ∨ s = -1) (ht : 0 < t)
    {h : ℝ → ℂ} (hh : Continuous h) : Continuous (fun y => h y / k s b t y) := by
  apply hh.div
  · unfold k; fun_prop
  · exact fun y => k_ne hs ht

private lemma inner_bound {s b t y : ℝ} (hs : s = 1 ∨ s = -1)
    (hb : b = 1 ∨ b = -1) (ht : 0 < t) (hy : 0 ≤ y) (hyt : y ≤ t) (v : ℂ) :
    ‖v / k s b t y‖ ≤ (2 * q t y) * ‖v‖ := by
  have hk := (k_bounds hs hb ht hy).1
  have hd : 0 < t ^ 2 + y ^ 2 := by positivity
  have hq : 1 / t ≤ 2 * q t y := by
    unfold q
    rw [← mul_div_assoc, div_le_div_iff₀ ht hd]
    nlinarith [sq_nonneg (t - y), mul_nonneg (sub_nonneg.mpr hyt) (by linarith : 0 ≤ t + y)]
  calc
    ‖v / k s b t y‖ = ‖v‖ / ‖k s b t y‖ := norm_div _ _
    _ ≤ ‖v‖ / t := div_le_div_of_nonneg_left (norm_nonneg _) ht hk
    _ = (1 / t) * ‖v‖ := by ring
    _ ≤ (2 * q t y) * ‖v‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)

private lemma outer_bound {s b t y : ℝ} (hs : s = 1 ∨ s = -1)
    (hb : b = 1 ∨ b = -1) (ht : 0 < t) (hy : t ≤ y) (v : ℂ) :
    ‖v / k s b t y - v / ((b * y : ℝ) : ℂ)‖ ≤ (2 * q t y) * ‖v‖ := by
  have hy0 : 0 < y := ht.trans_le hy
  have hb0 : b ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  have hby : ((b * y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hb0 hy0.ne'
  have hk0 := k_ne (b := b) (y := y) hs ht
  have he : v / k s b t y - v / ((b * y : ℝ) : ℂ) =
      -((s * t : ℝ) : ℂ) * I * v / (k s b t y * ((b * y : ℝ) : ℂ)) := by
    field_simp
    simp only [k]
    ring
  rw [he]
  simp only [norm_div, norm_mul]
  simp only [norm_neg, norm_real, Real.norm_eq_abs, abs_mul, sign_abs hs,
    sign_abs hb, abs_of_pos ht, abs_of_pos hy0, norm_I, mul_one, one_mul]
  have hk := (k_bounds hs hb ht hy0.le).2
  have hd : 0 < t ^ 2 + y ^ 2 := by positivity
  have hq : t / (y * y) ≤ 2 * q t y := by
    unfold q
    rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hy0 hy0) hd]
    have hh : 0 ≤ y ^ 2 - t ^ 2 := by nlinarith
    nlinarith [mul_nonneg ht.le hh]
  calc
    t * ‖v‖ / (‖k s b t y‖ * y) ≤ t * ‖v‖ / (y * y) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hk hy0.le)
    _ = (t / (y * y)) * ‖v‖ := by ring
    _ ≤ (2 * q t y) * ‖v‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)

private def err (h : ℝ → ℂ) (s b t : ℝ) : ℂ :=
  (∫ y in (0 : ℝ)..1, h y / k s b t y) -
  ∫ y in t..1, h y / ((b * y : ℝ) : ℂ)

private lemma real_den_int {h : ℝ → ℂ} (hh : Continuous h) {b t : ℝ}
    (hb : b = 1 ∨ b = -1) (ht : 0 < t) (ht1 : t ≤ 1) :
    IntervalIntegrable (fun y : ℝ => h y / ((b * y : ℝ) : ℂ)) volume t 1 := by
  apply ContinuousOn.intervalIntegrable
  apply hh.continuousOn.div (by fun_prop)
  intro y hy
  rw [uIcc_of_le ht1] at hy
  have hb0 : b ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  exact_mod_cast mul_ne_zero hb0 (ne_of_gt (ht.trans_le hy.1))

private lemma err_bound {h : ℝ → ℂ} (hh : Continuous h) {s b t : ℝ}
    (hs : s = 1 ∨ s = -1) (hb : b = 1 ∨ b = -1) (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖err h s b t‖ ≤ 2 * ∫ y in (0 : ℝ)..1, q t y * ‖h y‖ := by
  have hc := k_cont (b := b) hs ht hh
  have hr := real_den_int hh hb ht ht1
  have hq : Continuous (fun y => (2 * q t y) * ‖h y‖) :=
    (continuous_const.mul (q_cont ht)).mul hh.norm
  have he : err h s b t = (∫ y in (0 : ℝ)..t, h y / k s b t y) +
      ∫ y in t..1, (h y / k s b t y - h y / ((b * y : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable t 1) hr,
      ← add_sub_assoc, intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t 1)]
    rfl
  rw [he]
  calc
    _ ≤ ‖∫ y in (0 : ℝ)..t, h y / k s b t y‖ +
        ‖∫ y in t..1, (h y / k s b t y - h y / ((b * y : ℝ) : ℂ))‖ := norm_add_le _ _
    _ ≤ (∫ y in (0 : ℝ)..t, (2 * q t y) * ‖h y‖) +
        ∫ y in t..1, (2 * q t y) * ‖h y‖ := by
      apply add_le_add
      · apply intervalIntegral.norm_integral_le_of_norm_le ht.le _ (hq.intervalIntegrable 0 t)
        exact ae_of_all _ (fun y hy => inner_bound hs hb ht hy.1.le hy.2 (h y))
      · apply intervalIntegral.norm_integral_le_of_norm_le ht1 _ (hq.intervalIntegrable t 1)
        exact ae_of_all _ (fun y hy => outer_bound hs hb ht hy.1.le (h y))
    _ = _ := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hq.intervalIntegrable 0 t) (hq.intervalIntegrable t 1)]
      simp only [mul_assoc, intervalIntegral.integral_const_mul]

private lemma err_zero {h : ℝ → ℂ} (hh : Continuous h) (h0 : h 0 = 0)
    {s b : ℝ} (hs : s = 1 ∨ s = -1) (hb : b = 1 ∨ b = -1) :
    Tendsto (err h s b) (𝓝[>] 0) (𝓝 0) := by
  have hz := (q_zero (fun y => ‖h y‖) hh.norm (by simp [h0])).const_mul 2
  apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hz)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  exact err_bound hh hs hb ht.1 ht.2.le

private lemma const_pair {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : 0 < t) (v : ℂ) :
    (∫ y in (0 : ℝ)..1, v / k s 1 t y) + (∫ y in (0 : ℝ)..1, v / k s (-1) t y) =
      (-2 * (s : ℂ) * I * v) * (Real.arctan (1 / t) : ℂ) := by
  rw [← intervalIntegral.integral_add
    ((k_cont (b := 1) hs ht continuous_const).intervalIntegrable 0 1)
    ((k_cont (b := -1) hs ht continuous_const).intervalIntegrable 0 1)]
  calc
    _ = ∫ y in (0 : ℝ)..1, (-2 * (s : ℂ) * I * v) * (q t y : ℂ) := by
      apply intervalIntegral.integral_congr
      intro y hy
      have hk1 := k_ne (b := 1) (y := y) hs ht
      have hk2 := k_ne (b := -1) (y := y) hs ht
      have hd : ((t ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (by positivity : 0 < t ^ 2 + y ^ 2))
      simp only [q, ofReal_div]
      field_simp
      rcases hs with rfl | rfl <;> simp only [k] <;> push_cast <;> ring_nf <;> simp [I_sq] <;> ring
    _ = _ := by rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, q_integral ht]

private lemma center_full (f : ℝ → ℂ) (hf : Continuous f) (x s t : ℝ)
    (hs : s = 1 ∨ s = -1) (ht : 0 < t) :
    CInt f (x-1) (x+1) ((x : ℂ) + ((s*t : ℝ) : ℂ)*I) =
      (∫ y in (0 : ℝ)..1, f (x-y) / k s 1 t y) +
      ∫ y in (0 : ℝ)..1, f (x+y) / k s (-1) t y := by
  let z : ℂ := (x : ℂ) + ((s*t : ℝ) : ℂ)*I
  have hc : Continuous (fun y : ℝ => f y / (z - y)) := by
    apply hf.div (by fun_prop)
    intro y he
    have hi := congrArg Complex.im he
    simp [z] at hi
    rcases hs with rfl | rfl <;> simp_all
  change (∫ y in (x-1)..(x+1), f y / (z-y)) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (x-1) x) (hc.intervalIntegrable x (x+1))]
  congr 1
  · have he := intervalIntegral.integral_comp_sub_left (fun y : ℝ => f y / (z-y)) x
      (a := 0) (b := 1)
    simp only [sub_zero] at he
    rw [← he]
    apply intervalIntegral.integral_congr
    intro y hy
    congr 1
    dsimp [z, k]
    push_cast
    ring
  · have he := intervalIntegral.integral_comp_add_left (fun y : ℝ => f y / (z-y)) x
      (a := 0) (b := 1)
    simp only [add_zero] at he
    rw [← he]
    apply intervalIntegral.integral_congr
    intro y hy
    congr 1
    dsimp [z, k]
    push_cast
    ring

private lemma center_local (f : ℝ → ℂ) (x t : ℝ) :
    CLoc f x t = (∫ y in t..1, f (x-y) / ((1 * y : ℝ) : ℂ)) +
      ∫ y in t..1, f (x+y) / (((-1) * y : ℝ) : ℂ) := by
  unfold CLoc CInt
  congr 1
  · rw [← intervalIntegral.integral_comp_sub_left (fun y : ℝ => f y / ((x : ℂ)-y)) x]
    apply intervalIntegral.integral_congr
    intro y hy
    congr 1
    push_cast
    ring
  · rw [← intervalIntegral.integral_comp_add_left (fun y : ℝ => f y / ((x : ℂ)-y)) x]
    apply intervalIntegral.integral_congr
    intro y hy
    congr 1
    push_cast
    ring

private lemma err_sub_const {h : ℝ → ℂ} (hh : Continuous h) (v : ℂ) {s b t : ℝ}
    (hs : s = 1 ∨ s = -1) (hb : b = 1 ∨ b = -1) (ht : 0 < t) (ht1 : t ≤ 1) :
    err (fun y => h y - v) s b t = err h s b t - err (fun _ => v) s b t := by
  unfold err
  simp only [sub_div]
  rw [intervalIntegral.integral_sub
      ((k_cont hs ht hh).intervalIntegrable 0 1)
      ((k_cont hs ht continuous_const).intervalIntegrable 0 1),
    intervalIntegral.integral_sub (real_den_int hh hb ht ht1)
      (real_den_int continuous_const hb ht ht1)]
  ring

private lemma err_const_pair {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : 0 < t) (v : ℂ) :
    err (fun _ => v) s 1 t + err (fun _ => v) s (-1) t =
      (-2 * (s : ℂ) * I * v) * (Real.arctan (1 / t) : ℂ) := by
  have hc := const_pair hs ht v
  unfold err
  simp only [one_mul, neg_one_mul, ofReal_neg, div_neg, intervalIntegral.integral_neg]
  linear_combination hc

private lemma full_eq (f : ℝ → ℂ) (hf : Continuous f) (x s t : ℝ)
    (hs : s = 1 ∨ s = -1) (ht : 0 < t) (ht1 : t ≤ 1) :
    CInt f (x-1) (x+1) ((x : ℂ) + ((s*t : ℝ) : ℂ)*I) =
      CLoc f x t + err (fun y => f (x-y) - f x) s 1 t +
      err (fun y => f (x+y) - f x) s (-1) t +
      (-2 * (s : ℂ) * I * f x) * (Real.arctan (1 / t) : ℂ) := by
  have hm : Continuous (fun y => f (x-y)) := hf.comp (by fun_prop)
  have hp : Continuous (fun y => f (x+y)) := hf.comp (by fun_prop)
  have he1 := err_sub_const (b := 1) hm (f x) hs (Or.inl rfl) ht ht1
  have he2 := err_sub_const (b := -1) hp (f x) hs (Or.inr rfl) ht ht1
  have he3 := err_const_pair hs ht (f x)
  rw [center_full f hf x s t hs ht, center_local]
  unfold err at he1 he2 he3 ⊢
  linear_combination -he1 - he2 + he3

theorem jump (f : ℝ → ℂ) (hf : Continuous f) (x : ℝ) (L : ℂ)
    (hl : Tendsto (CLoc f x) (𝓝[>] (0 : ℝ)) (𝓝 L)) (s : ℝ) (hs : s=1 ∨ s= -1) :
    Tendsto (fun t : ℝ => CInt f (x-1) (x+1) ((x : ℂ) + ((s*t : ℝ) : ℂ)*I))
      (𝓝[>] (0 : ℝ)) (𝓝 (L - s * (Real.pi : ℂ) * I * f x)) := by
  have hm : Continuous (fun y => f (x-y) - f x) := (hf.comp (by fun_prop)).sub continuous_const
  have hp : Continuous (fun y => f (x+y) - f x) := (hf.comp (by fun_prop)).sub continuous_const
  have hem := err_zero (b := 1) hm (by simp) hs (Or.inl rfl)
  have hep := err_zero (b := -1) hp (by simp) hs (Or.inr rfl)
  have ha : Tendsto (fun t : ℝ => (Real.arctan (1 / t) : ℂ)) (𝓝[>] 0)
      (𝓝 ((Real.pi / 2 : ℝ) : ℂ)) := by
    apply Complex.continuous_ofReal.continuousAt.tendsto.comp
    simpa only [Function.comp_def, one_div] using
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_inv_nhdsGT_zero
  have h := ((hl.add hem).add hep).add (ha.const_mul (-2 * (s : ℂ) * I * f x))
  have he : L + 0 + 0 + (-2 * (s : ℂ) * I * f x) * ((Real.pi / 2 : ℝ) : ℂ) =
      L - s * (Real.pi : ℂ) * I * f x := by push_cast; ring
  rw [he] at h
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  exact (full_eq f hf x s t hs ht.1 ht.2.le).symm

end Jump

-- 利用原剖面的连续性控制靠近实轴时导数乘以高度的极限。
namespace SlowD

private lemma sub_real_ne {z : ℂ} (hz : Away z) (t : ℝ) : z - t ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [sub_im, ofReal_im, sub_zero, zero_im] at this
  exact hz this

private lemma im_le (z : ℂ) (t : ℝ) : |z.im| ≤ ‖z - t‖ := by
  simpa using Complex.abs_im_le_norm (z - t)

private lemma cint_hd (f : ℝ → ℂ) (hf : Continuous f) (a b : ℝ)
    {z : ℂ} (hz : Away z) :
    HasDerivAt (CInt f a b) (∫ t in a..b, -f t / (z - t)^2) z := by
  have hp : 0 < |z.im| / 2 := by exact half_pos (abs_pos.mpr hz)
  have hn : {w : ℂ | |z.im| / 2 < |w.im|} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds (by dsimp; linarith)
  have hc (w : ℂ) (hw : Away w) : Continuous (fun t : ℝ => f t / (w - t)) :=
    hf.div (continuous_const.sub Complex.continuous_ofReal) (sub_real_ne hw)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w t => f t / (w - t)) (F' := fun w t => -f t / (w - t)^2)
    (bound := fun t => ‖f t‖ / (|z.im| / 2)^2) hn ?_ ((hc z hz).intervalIntegrable a b)
    ?_ ?_ ((hf.norm.div_const _).intervalIntegrable a b) ?_).2
  · filter_upwards [hn] with w hw
    exact (hc w (by intro h; simp [h] at hw; linarith)).aestronglyMeasurable
  · exact (hf.neg.div ((continuous_const.sub Complex.continuous_ofReal).pow 2)
      (fun t => pow_ne_zero _ (sub_real_ne hz t))).aestronglyMeasurable
  · filter_upwards with t ht w hw
    rw [norm_div, norm_neg, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hp)
      (pow_le_pow_left₀ hp.le ((le_of_lt hw).trans (im_le w t)) 2)
  · filter_upwards with t ht w hw
    have hw' : Away w := by intro h; simp [h] at hw; linarith
    simpa [Pi.div_def] using (hasDerivAt_const w (f t)).div ((hasDerivAt_id w).sub_const (t : ℂ))
      (sub_real_ne hw' t)

private lemma kernel_int (a b : ℝ) {z : ℂ} (hz : Away z) :
    (∫ t in a..b, -(1 : ℂ) / (z - t)^2) = (z-a)⁻¹ - (z-b)⁻¹ := by
  have hc : Continuous (fun t : ℝ => -(1 : ℂ) / (z - t)^2) :=
    continuous_const.div ((continuous_const.sub Complex.continuous_ofReal).pow 2)
      (fun t => pow_ne_zero _ (sub_real_ne hz t))
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => -(z - t)⁻¹)
      (-(1 : ℂ) / (z - t)^2) t := by
    simpa [Pi.inv_def, Pi.neg_def, div_eq_mul_inv] using (((Complex.ofRealCLM.hasDerivAt).const_sub z).inv (sub_real_ne hz t)).neg
  simpa [sub_eq_add_neg, add_comm] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable a b)

private lemma kernel_mass (a b : ℝ) {z : ℂ} (_hz : Away z) :
    (∫ t in a..b, |z.im| / (z.im^2 + (t-z.re)^2)) ≤ Real.pi := by
  have he : z.im^2 = |z.im|^2 := (sq_abs _).symm
  rw [he, intervalIntegral.integral_comp_sub_right
    (fun t : ℝ => |z.im| / (|z.im|^2 + t^2)) z.re, integral_div_sq_add_sq]
  linarith [Real.arctan_lt_pi_div_two ((b-z.re)/|z.im|),
    Real.neg_pi_div_two_lt_arctan ((a-z.re)/|z.im|)]

private lemma kernel_bound (g : ℝ → ℂ) (a b e C : ℝ) (hab : a ≤ b)
    (he : 0 ≤ e) (hC : 0 ≤ C) {z : ℂ} (hz : Away z)
    (hg : ∀ t ∈ Icc a b, ‖g t‖ ≤ e + C * (t-z.re)^2) :
    |z.im| * ‖∫ t in a..b, -g t / (z-t)^2‖ ≤ e * Real.pi + |z.im| * C * (b-a) := by
  have hpos (t : ℝ) : 0 < z.im^2 + (t-z.re)^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hz) (sq_nonneg _)
  have hn (t : ℝ) : ‖z - t‖^2 = z.im^2 + (t-z.re)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    ring
  have hc : Continuous (fun t : ℝ => e / (z.im^2 + (t-z.re)^2) + C) := by
    apply Continuous.add _ continuous_const
    exact continuous_const.div (by fun_prop) (fun t => ne_of_gt (hpos t))
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hab
    (f := fun t : ℝ => -g t / (z-t)^2) (g := fun t => e / (z.im^2 + (t-z.re)^2) + C)
    (Filter.Eventually.of_forall (fun t ht => by
      rw [norm_div, norm_neg, norm_pow, hn]
      apply (div_le_div_of_nonneg_right (hg t ⟨ht.1.le, ht.2⟩) (hpos t).le).trans
      rw [add_div]
      gcongr
      exact (div_le_iff₀ (hpos t)).mpr (by nlinarith [sq_nonneg z.im])))
    (hc.intervalIntegrable a b)
  have hki : IntervalIntegrable (fun t : ℝ => e / (z.im^2 + (t-z.re)^2)) volume a b :=
    (continuous_const.div (by fun_prop) (fun t => ne_of_gt (hpos t))).intervalIntegrable a b
  have hi' := mul_le_mul_of_nonneg_left hi (abs_nonneg z.im)
  rw [intervalIntegral.integral_add hki intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_add,
    ← intervalIntegral.integral_const_mul] at hi'
  have heq : (∫ t in a..b, |z.im| * (e / (z.im^2 + (t-z.re)^2))) =
      e * ∫ t in a..b, |z.im| / (z.im^2 + (t-z.re)^2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  rw [heq] at hi'
  calc
    _ ≤ e * (∫ t in a..b, |z.im| / (z.im^2 + (t-z.re)^2)) + |z.im| * ((b-a)*C) := hi'
    _ ≤ e * Real.pi + |z.im| * C * (b-a) := by
      nlinarith [mul_le_mul_of_nonneg_left (kernel_mass a b hz) he]

private lemma continuous_slow (B : ℂ → ℂ) (x : ℝ) (hc : ContinuousAt B (x : ℂ))
    (hd : ∀ᶠ z in 𝓝 (x : ℂ), Away z → DifferentiableAt ℂ B z) :
    Tendsto (fun z => (z.im : ℂ) * deriv B z) (𝓝[{z | Away z}] (x : ℂ)) (𝓝 0) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro e he
  obtain ⟨d, hd0, hdist⟩ := Metric.eventually_nhds_iff.mp
    ((Metric.continuousAt_iff'.mp hc (e/8) (by positivity)).and hd)
  refine ⟨d/2, by positivity, ?_⟩
  intro z hz hzdist
  have hy : 0 < |z.im| := abs_pos.mpr hz
  have hyz : |z.im| ≤ dist z (x : ℂ) := by
    simpa [dist_eq_norm] using im_le z x
  have hw (w : ℂ) (hw : w ∈ ball z (|z.im|/2)) :
      dist w (x : ℂ) < d ∧ Away w := by
    have hw' : dist w z < |z.im|/2 := hw
    constructor
    · have := dist_triangle w z (x : ℂ)
      linarith
    · intro hw0
      have hi : |z.im - w.im| ≤ dist w z := by
        simpa [dist_eq_norm, norm_sub_rev] using Complex.abs_im_le_norm (z-w)
      rw [hw0, sub_zero] at hi
      linarith
  have hdz : dist z (x : ℂ) < d := by linarith
  have hi := Complex.norm_deriv_le_div_of_mapsTo_ball
    (f := B) (R₁ := |z.im|/2) (R₂ := e/4)
    (fun w hw' => ((hdist (hw w hw').1).2 (hw w hw').2).differentiableWithinAt)
    (fun w hw' => by
      change dist (B w) (B z) ≤ e/4
      have h1 := (hdist (hw w hw').1).1
      have h2 := (hdist hdz).1
      have h3 := dist_triangle (B w) (B (x : ℂ)) (B z)
      rw [dist_comm (B (x : ℂ)) (B z)] at h3
      linarith)
    (half_pos hy)
  have hi' := (le_div_iff₀ (half_pos hy)).mp hi
  simp only [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith

private lemma kernel_cont (g : ℝ → ℂ) (hg : Continuous g) {z : ℂ} (hz : Away z) :
    Continuous (fun t : ℝ => -g t / (z-t)^2) :=
  hg.neg.div ((continuous_const.sub Complex.continuous_ofReal).pow 2)
    (fun t => pow_ne_zero _ (sub_real_ne hz t))

private lemma cint_split (f : ℝ → ℂ) (hf : Continuous f) (a b : ℝ)
    {z : ℂ} (hz : Away z) (c : ℂ) :
    deriv (CInt f a b) z = c * ((z-a)⁻¹ - (z-b)⁻¹) +
      ∫ t in a..b, -(f t-c) / (z-t)^2 := by
  rw [(cint_hd f hf a b hz).deriv]
  calc
    _ = ∫ t in a..b, c * (-(1 : ℂ) / (z-t)^2) + -(f t-c) / (z-t)^2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add
        (((kernel_cont (fun _ => 1) continuous_const hz).const_mul c).intervalIntegrable a b)
        ((kernel_cont (fun t => f t-c) (hf.sub continuous_const) hz).intervalIntegrable a b),
        intervalIntegral.integral_const_mul, kernel_int a b hz]

private lemma cint_slow (f : ℝ → ℂ) (hf : Continuous f) (a b x : ℝ)
    (hax : a < x) (hxb : x < b) :
    Tendsto (fun z => (z.im : ℂ) * deriv (CInt f a b) z)
      (𝓝[{z | Away z}] (x : ℂ)) (𝓝 0) := by
  let G : ℂ → ℂ := fun z => (z.im : ℂ) * (f z.re * ((z-a)⁻¹ - (z-b)⁻¹))
  have hG : Tendsto G (𝓝 (x : ℂ)) (𝓝 0) := by
    have ha : (x : ℂ) - a ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hax.ne'
    have hb : (x : ℂ) - b ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hxb.ne
    have hc : ContinuousAt G (x : ℂ) :=
      (Complex.continuous_ofReal.comp Complex.continuous_im).continuousAt.mul
        ((hf.comp Complex.continuous_re).continuousAt.mul
          (((continuous_id.sub continuous_const).continuousAt.inv₀ ha).sub
            ((continuous_id.sub continuous_const).continuousAt.inv₀ hb)))
    simpa [G] using hc.tendsto
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hf.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (f x)).trans (hM x ⟨hax.le, hxb.le⟩)
  apply Metric.tendsto_nhds.mpr
  intro e he
  let e₀ := e / (4 * Real.pi)
  have he₀ : 0 < e₀ := div_pos he (by positivity)
  obtain ⟨d, hd, hfsmall⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x))
    (e₀/2) (half_pos he₀)
  let C := 2*M / (d/2)^2
  have hC : 0 ≤ C := by positivity
  have hC0 : Tendsto (fun z : ℂ => |z.im| * C * (b-a)) (𝓝 (x : ℂ)) (𝓝 0) := by
    simpa [Pi.mul_def] using ((Complex.continuous_im.abs.mul continuous_const).mul
      continuous_const).tendsto (x : ℂ)
  have hr : Tendsto Complex.re (𝓝 (x : ℂ)) (𝓝 x) := by
    simpa using Complex.continuous_re.tendsto (x : ℂ)
  filter_upwards [self_mem_nhdsWithin,
    (Metric.tendsto_nhds.mp hG (e/4) (by positivity)).filter_mono nhdsWithin_le_nhds,
    (Metric.tendsto_nhds.mp hC0 (e/4) (by positivity)).filter_mono nhdsWithin_le_nhds,
    (hr.eventually (Ioo_mem_nhds hax hxb)).filter_mono nhdsWithin_le_nhds,
    (hr.eventually (ball_mem_nhds x (half_pos hd))).filter_mono nhdsWithin_le_nhds]
    with z hz hGz hCz hzab hzsmall
  have hzsmall' : |z.re-x| < d/2 := by simpa [Real.dist_eq] using hzsmall
  have hsmall : ∀ t ∈ Icc a b, ‖f t - f z.re‖ ≤ e₀ + C*(t-z.re)^2 := by
    intro t ht
    by_cases htnear : |t-z.re| < d/2
    · have htx : dist t x < d := by
        have := abs_add_le (t-z.re) (z.re-x)
        rw [sub_add_sub_cancel] at this
        rw [Real.dist_eq]
        linarith
      have hzx : dist z.re x < d := by rw [Real.dist_eq]; linarith
      have hb := dist_triangle (f t) (f x) (f z.re)
      rw [dist_comm (f x) (f z.re)] at hb
      have h1 := hfsmall htx
      have h2 := hfsmall hzx
      rw [dist_eq_norm] at hb
      have hsq : 0 ≤ C*(t-z.re)^2 := mul_nonneg hC (sq_nonneg _)
      linarith
    · have hb : ‖f t - f z.re‖ ≤ 2*M := by
        have := norm_sub_le (f t) (f z.re)
        linarith [hM t ht, hM z.re ⟨hzab.1.le, hzab.2.le⟩]
      have hsq : (d/2)^2 ≤ (t-z.re)^2 := by
        have := pow_le_pow_left₀ (by positivity : 0 ≤ d/2) (le_of_not_gt htnear) 2
        simpa only [sq_abs] using this
      have hcancel : C*(d/2)^2 = 2*M := by dsimp [C]; field_simp
      nlinarith [mul_le_mul_of_nonneg_left hsq hC]
  have hi := kernel_bound (fun t => f t - f z.re) a b e₀ C (hax.trans hxb).le
    he₀.le hC hz hsmall
  have hsum := norm_add_le (G z)
    ((z.im : ℂ) * ∫ t in a..b, -(f t-f z.re) / (z-t)^2)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hsum
  have heq : e₀ * Real.pi = e/4 := by dsimp [e₀]; field_simp
  rw [dist_zero_right] at hGz
  have hCz' : |z.im| * C * (b-a) < e/4 := by
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg (abs_nonneg _) hC) (sub_nonneg.mpr (hax.trans hxb).le))] using hCz
  rw [dist_zero_right, cint_split f hf a b hz (f z.re), mul_add]
  change ‖G z + _‖ < e
  rw [heq] at hi
  linarith

private lemma away_open : IsOpen {z : ℂ | Away z} :=
  isOpen_ne.preimage Complex.continuous_im

private lemma raw_diff (f : ℝ → ℂ) (F A : ℂ → ℂ) (h : Raw f F A)
    {z : ℂ} (hz : Away z) : DifferentiableAt ℂ A z := by
  have hF : DifferentiableOn ℂ F {w | Away w} :=
    fun w hw => (h.2.1 w hw).differentiableAt.differentiableWithinAt
  have hA : DifferentiableOn ℂ A {w | Away w} :=
    (hF.deriv away_open).congr (fun w hw => (h.2.1 w hw).deriv.symm)
  exact hA.differentiableAt (away_open.mem_nhds hz)

private lemma raw_slow (f : ℝ → ℂ) (F A : ℂ → ℂ) (hf : Continuous f)
    (h : Raw f F A) (x : ℝ) :
    Tendsto (fun z => (z.im : ℂ) * deriv A z) (𝓝[{z | Away z}] (x : ℂ)) (𝓝 0) := by
  obtain ⟨B, hB, he, _⟩ := h.2.2 x
  have hBd : ∀ᶠ z in 𝓝 (x : ℂ), Away z → DifferentiableAt ℂ B z := by
    filter_upwards [he.eventually_nhds] with z hez hz
    have hEq : B =ᶠ[𝓝 z] (fun w => A w - CInt f (x-1) (x+1) w) := by
      filter_upwards [hez, away_open.mem_nhds hz] with w hw hwa
      rw [hw hwa]
      ring
    exact ((raw_diff f F A h hz).sub
      (cint_hd f hf (x-1) (x+1) hz).differentiableAt).congr_of_eventuallyEq hEq
  have hl := (cint_slow f hf (x-1) (x+1) x (by linarith) (by linarith)).add
    (continuous_slow B x hB hBd)
  simp only [add_zero] at hl
  apply hl.congr'
  filter_upwards [he.eventually_nhds.filter_mono nhdsWithin_le_nhds,
    hBd.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hez hBz hz
  have hEq : A =ᶠ[𝓝 z] (fun w => CInt f (x-1) (x+1) w + B w) := by
    filter_upwards [hez, away_open.mem_nhds hz] with w hw hwa
    exact hw hwa
  rw [hEq.deriv_eq, deriv_fun_add (cint_hd f hf (x-1) (x+1) hz).differentiableAt (hBz hz)]
  exact (mul_add _ _ _).symm

theorem slow (f : ℝ → ℂ) (F A : ℂ → ℂ) (hf : Continuous f) (h : Raw f F A)
    (s : ℝ) (hs : s = 1 ∨ s = -1) : Slow (fun z => A (s*z)) := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  intro x
  have hm (z : ℂ) (hz : z ∈ Up) : Away ((s : ℂ)*z) := by
    change ((s : ℂ)*z).im ≠ 0
    simpa using mul_ne_zero hs0 (ne_of_gt hz)
  have ht : Tendsto (fun z : ℂ => (s : ℂ)*z) (𝓝[Up] (x : ℂ))
      (𝓝[{z | Away z}] ((s*x : ℝ) : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun z : ℂ => (s : ℂ)*z) := continuous_const.mul continuous_id
      simpa only [ofReal_mul] using (hc.tendsto (x : ℂ)).mono_left
        (y := 𝓝[Up] (x : ℂ)) nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact hm z hz
  apply ((raw_slow f F A hf h (s*x)).comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hd : HasDerivAt (fun w : ℂ => A ((s : ℂ)*w)) (deriv A ((s : ℂ)*z) * (s : ℂ)) z := by
    simpa only [mul_one, Function.comp_def] using ((raw_diff f F A h (hm z hz)).hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul (s : ℂ)))
  rw [hd.deriv]
  simp only [Function.comp_apply, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, ofReal_mul]
  ring

end SlowD

-- 从竖直极限恢复原函数的连续边界值及其实导数。
namespace EdgeD

lemma up_open : IsOpen Up := isOpen_lt continuous_const Complex.continuous_im

lemma deriv_A (F A : ℂ → ℂ) (h : ∀ z ∈ Up, HasDerivAt F (A z) z) :
    ∀ z ∈ Up, HasDerivAt A (deriv A z) z := by
  have hf : DifferentiableOn ℂ F Up := fun z hz => (h z hz).differentiableAt.differentiableWithinAt
  have ha : DifferentiableOn ℂ A Up := (hf.deriv up_open).congr (fun z hz => (h z hz).deriv.symm)
  exact fun z hz => ((ha z hz).differentiableAt (up_open.mem_nhds hz)).hasDerivAt

lemma taylor_bound (F A : ℂ → ℂ) (h : ∀ z ∈ Up, HasDerivAt F (A z) z)
    {c w v : ℂ} {r e : ℝ} (hw : w ∈ Up) (hv : v ∈ Up)
    (hwr : w ∈ ball c r) (hvr : v ∈ ball c r)
    (hb : ∀ z ∈ ball c r, z ∈ Up → z.im * ‖deriv A z‖ ≤ e) :
    ‖F v - F w - (v-w)*A w‖ ≤ e * ‖v-w‖^2 / w.im := by
  let z : ℝ → ℂ := AffineMap.lineMap w v
  have hz (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : z s ∈ ball c r ∧ z s ∈ Up := by
    refine ⟨(convex_ball c r).lineMap_mem hwr hvr hs, ?_⟩
    change 0 < (z s).im
    have he : (z s).im = (1-s)*w.im + s*v.im := by
      simp [z, AffineMap.lineMap_apply_module]
    rw [he]
    change 0 < w.im at hw
    change 0 < v.im at hv
    by_cases hs1 : s = 1
    · simpa [hs1] using hv
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)) hw)
        (mul_nonneg hs.1 hv.le)
  have hd (s : ℝ) : HasDerivAt z (v-w) s := AffineMap.hasDerivAt_lineMap
  let g : ℝ → ℂ := fun s => F (z s) + (v-z s)*A (z s)
  let gp : ℝ → ℂ := fun s => (v-z s)*(v-w)*deriv A (z s)
  have hg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt g (gp s) s := by
    have hF := (h (z s) (hz s hs).2).scomp s (hd s)
    have hA := (deriv_A F A h (z s) (hz s hs).2).scomp s (hd s)
    have he : gp s = (v-w) • A (z s) +
        (-(v-w)*A (z s) + (v-z s)*((v-w) • deriv A (z s))) := by
      simp only [gp, smul_eq_mul]
      ring
    rw [he]
    exact hF.add (((hd s).const_sub v).mul hA)
  have hgp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖gp s‖ ≤ e * ‖v-w‖^2 / w.im := by
    have hm : (1-s)*w.im ≤ (z s).im := by
      simp only [z, AffineMap.lineMap_apply_module, Complex.add_im, Complex.smul_im, smul_eq_mul]
      have := mul_nonneg hs.1 (le_of_lt hv)
      linarith
    have hnorm : (1-s)*‖deriv A (z s)‖ ≤ e / w.im := by
      apply (le_div_iff₀ hw).2
      have ht := mul_le_mul_of_nonneg_right hm (norm_nonneg (deriv A (z s)))
      have hb' := hb (z s) (hz s hs).1 (hz s hs).2
      nlinarith
    have he : v-z s = ((1-s : ℝ) : ℂ)*(v-w) := by
      simp only [z, AffineMap.lineMap_apply_module, Complex.real_smul, Complex.ofReal_sub,
        Complex.ofReal_one]
      ring
    calc
      ‖gp s‖ = ((1-s)*‖deriv A (z s)‖)*‖v-w‖^2 := by
        simp only [gp, he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hs.2)]
        ring
      _ ≤ (e / w.im)*‖v-w‖^2 := mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)
      _ = _ := by ring
  have ht := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s hs => (hg s hs).hasDerivWithinAt) (fun s hs => hgp s ⟨hs.1, hs.2.le⟩)
  simpa [g, z, sub_add_eq_sub_sub] using ht

abbrev pt (x t : ℝ) : ℂ := (x : ℂ) + t*I

@[simp] lemma pt_im (x t : ℝ) : (pt x t).im = t := by simp [pt]

lemma pt_dist (x t : ℝ) : dist (pt x t) (x : ℂ) = |t| := by
  simp [pt, dist_eq_norm]

lemma pt_tendsto (x : ℝ) : Tendsto (pt x) (𝓝[>] (0 : ℝ)) (𝓝[Up] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (pt x) := by fun_prop
    simpa [pt] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [Up] using ht

lemma closedUp_closure : ClosedUp ⊆ closure Up := by
  intro z hz
  change 0 ≤ z.im at hz
  rcases lt_or_eq_of_le hz with hp | he
  · exact subset_closure hp
  · have hz' : z = (z.re : ℂ) := by apply Complex.ext <;> simp_all
    rw [hz']
    exact mem_closure_iff_nhdsWithin_neBot.mpr (pt_tendsto z.re).neBot

lemma slow_bound (A : ℂ → ℂ) (hs : Slow A) (x e : ℝ) (he : 0 < e) :
    ∃ r > 0, ∀ z ∈ ball (x : ℂ) r, z ∈ Up → z.im * ‖deriv A z‖ ≤ e := by
  have hb := (hs x).eventually (ball_mem_nhds (0 : ℂ) he)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.mp hb
  refine ⟨r, hr, fun z hz hu => ?_⟩
  have hh : dist ((z.im : ℂ)*deriv A z) 0 < e := hb ⟨hz, hu⟩
  change 0 < z.im at hu
  simpa only [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hu] using hh.le

lemma boundary_limit (F A : ℂ → ℂ) (h : ∀ z ∈ Up, HasDerivAt F (A z) z)
    (hs : Slow A) (x : ℝ) : ∃ b : ℂ, Tendsto F (𝓝[Up] (x : ℂ)) (𝓝 b) := by
  have : NeBot (𝓝[Up] (x : ℂ)) := (pt_tendsto x).neBot
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun e he => ?_⟩
  obtain ⟨r, hr, hb⟩ := slow_bound A hs x 1 zero_lt_one
  let t := min (r/2) (e/64)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htr : t < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hte : t ≤ e/64 := min_le_right _ _
  let w := pt x t
  have hw : w ∈ Up := by simpa [w, Up] using ht
  have hwr : w ∈ ball (x : ℂ) r := by simpa [w, mem_ball, pt_dist, abs_of_pos ht] using htr
  let d := min t (e / (8*(‖A w‖+1)))
  have hd : 0 < d := lt_min ht (by positivity)
  have hdt : d ≤ t := min_le_left _ _
  have hda : d * ‖A w‖ ≤ e/8 := by
    have hd' := min_le_right t (e / (8*(‖A w‖+1)))
    have hh := (le_div_iff₀ (by positivity : 0 < 8*(‖A w‖+1))).mp hd'
    dsimp [d]
    nlinarith [norm_nonneg (A w)]
  let S := ball (x : ℂ) d ∩ Up
  refine ⟨F '' S, ?_, ?_⟩
  · apply Filter.mem_map.mpr
    exact mem_of_superset (inter_mem_nhdsWithin Up (ball_mem_nhds _ hd))
      (fun z hz => ⟨z, ⟨hz.2, hz.1⟩, rfl⟩)
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hur : u ∈ ball (x : ℂ) r := lt_trans hu.1 (lt_of_le_of_lt hdt htr)
    have hvr : v ∈ ball (x : ℂ) r := lt_trans hv.1 (lt_of_le_of_lt hdt htr)
    have huw : ‖u-w‖ ≤ 2*t := by
      have hh := dist_triangle u (x : ℂ) w
      rw [dist_comm (x : ℂ) w] at hh
      have hwx : dist w (x : ℂ) = t := by simp [w, abs_of_pos ht]
      rw [hwx, dist_eq_norm u w] at hh
      have hu' : dist u (x : ℂ) < d := hu.1
      linarith
    have hvw : ‖v-w‖ ≤ 2*t := by
      have hh := dist_triangle v (x : ℂ) w
      rw [dist_comm (x : ℂ) w] at hh
      have hwx : dist w (x : ℂ) = t := by simp [w, abs_of_pos ht]
      rw [hwx, dist_eq_norm v w] at hh
      have hv' : dist v (x : ℂ) < d := hv.1
      linarith
    have hrem (q : ℂ) (hq : q ∈ Up) (hqr : q ∈ ball (x : ℂ) r)
        (hqw : ‖q-w‖ ≤ 2*t) : ‖F q-F w-(q-w)*A w‖ ≤ 4*t := by
      have hh := taylor_bound F A h hw hq hwr hqr hb
      have hwi : w.im = t := pt_im x t
      rw [hwi, one_mul] at hh
      apply hh.trans
      apply (div_le_iff₀ ht).mpr
      nlinarith [norm_nonneg (q-w)]
    have huv : ‖u-v‖ ≤ 2*d := by
      have hh := dist_triangle u (x : ℂ) v
      rw [dist_comm (x : ℂ) v, dist_eq_norm u v] at hh
      have hu' : dist u (x : ℂ) < d := hu.1
      have hv' : dist v (x : ℂ) < d := hv.1
      linarith
    have heq : F u-F v = (F u-F w-(u-w)*A w) -
        (F v-F w-(v-w)*A w) + (u-v)*A w := by ring
    rw [dist_eq_norm, heq]
    calc
      _ ≤ ‖F u-F w-(u-w)*A w‖ + ‖F v-F w-(v-w)*A w‖ + ‖(u-v)*A w‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ 4*t + 4*t + (2*d)*‖A w‖ := by
        rw [norm_mul]
        gcongr
        · exact hrem u hu.2 hur huw
        · exact hrem v hv.2 hvr hvw
      _ < e := by nlinarith

lemma extension_continuous (F A : ℂ → ℂ) (h : ∀ z ∈ Up, HasDerivAt F (A z) z)
    (hs : Slow A) : ContinuousOn (extendFrom Up F) ClosedUp := by
  apply continuousOn_extendFrom closedUp_closure
  intro z hz
  change 0 ≤ z.im at hz
  rcases lt_or_eq_of_le hz with hp | he
  · exact ⟨F z, (h z hp).continuousAt.continuousWithinAt⟩
  · have hz' : z = (z.re : ℂ) := by apply Complex.ext <;> simp_all
    rw [hz']
    exact boundary_limit F A h hs z.re

lemma boundary_taylor (F A : ℂ → ℂ) (h : ∀ z ∈ Up, HasDerivAt F (A z) z)
    (hs : Slow A) {x y r e : ℝ} {w : ℂ} (hw : w ∈ Up)
    (hwr : w ∈ ball (x : ℂ) r) (hyr : (y : ℂ) ∈ ball (x : ℂ) r)
    (hb : ∀ z ∈ ball (x : ℂ) r, z ∈ Up → z.im * ‖deriv A z‖ ≤ e) :
    ‖extendFrom Up F y - F w - ((y : ℂ)-w)*A w‖ ≤ e * ‖(y : ℂ)-w‖^2 / w.im := by
  have hv := pt_tendsto y
  have hv' := hv.mono_right nhdsWithin_le_nhds
  have hF := (tendsto_extendFrom (boundary_limit F A h hs y)).comp hv
  have hl := ((hF.sub_const (F w)).sub ((hv'.sub_const w).mul_const (A w))).norm
  have hr := (((hv'.sub_const w).norm.pow 2).const_mul e).div_const w.im
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [hv'.eventually (isOpen_ball.mem_nhds hyr),
    hv.eventually self_mem_nhdsWithin] with u hur hu
  exact taylor_bound F A h hw hu hwr hur hb

theorem boundary (F A : ℂ → ℂ) (a : ℝ → ℂ) (h : ∀ z ∈ Up, HasDerivAt F (A z) z)
    (ht : Trace A a) (hs : Slow A) : DTrace F a := by
  let P := extendFrom Up F
  refine ⟨P, extendFrom_extends (fun z hz => (h z hz).continuousAt.continuousWithinAt),
    extension_continuous F A h hs, ?_⟩
  intro x
  apply HasDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro e he
  obtain ⟨r, hr, hb⟩ := slow_bound A hs x (e/10) (by positivity)
  have htrace := (ht x).eventually (ball_mem_nhds (a x) (by positivity : 0 < e/2))
  obtain ⟨q, hq, htrace⟩ := Metric.mem_nhdsWithin_iff.mp htrace
  let d := min (r/2) (q/2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  filter_upwards [Metric.ball_mem_nhds x hd] with y hy
  by_cases hyx : y = x
  · simp [hyx]
  let t := |y-x|
  have ht0 : 0 < t := abs_pos.mpr (sub_ne_zero.mpr hyx)
  have htd : t < d := by simpa only [mem_ball, Real.dist_eq] using hy
  have htr : t < r := lt_of_lt_of_le htd (le_trans (min_le_left _ _) (by linarith))
  have htq : t < q := lt_of_lt_of_le htd (le_trans (min_le_right _ _) (by linarith))
  let w := pt x t
  have hwi : w.im = t := pt_im x t
  have hw : w ∈ Up := by change 0 < w.im; rwa [hwi]
  have hwx : dist w (x : ℂ) = t := by simp [w, abs_of_pos ht0]
  have hwr : w ∈ ball (x : ℂ) r := by simpa only [mem_ball, hwx] using htr
  have hyx' : dist (y : ℂ) (x : ℂ) = t := by simp [t, dist_eq_norm, ← Complex.ofReal_sub]
  have hyr : (y : ℂ) ∈ ball (x : ℂ) r := by simpa only [mem_ball, hyx'] using htr
  have hxw : ‖(x : ℂ)-w‖ = t := by rw [← dist_eq_norm, dist_comm, hwx]
  have hyw : ‖(y : ℂ)-w‖ ≤ 2*t := by
    have hh := dist_triangle (y : ℂ) (x : ℂ) w
    rw [hyx', dist_comm (x : ℂ) w, hwx, dist_eq_norm] at hh
    linarith
  have hxrem : ‖P x-F w-((x : ℂ)-w)*A w‖ ≤ e/10*t := by
    have hh := boundary_taylor F A h hs hw hwr (mem_ball_self hr) hb
    rw [hxw, hwi] at hh
    apply hh.trans
    apply (div_le_iff₀ ht0).mpr
    ring_nf
    exact le_rfl
  have hyrem : ‖P y-F w-((y : ℂ)-w)*A w‖ ≤ 4*(e/10)*t := by
    have hh := boundary_taylor F A h hs hw hwr hyr hb
    rw [hwi] at hh
    apply hh.trans
    apply (div_le_iff₀ ht0).mpr
    have hh2 : ‖(y : ℂ)-w‖^2 ≤ 4*t^2 := by nlinarith [norm_nonneg ((y : ℂ)-w)]
    nlinarith [mul_le_mul_of_nonneg_left hh2 (by positivity : 0 ≤ e/10)]
  have ha : ‖A w-a x‖ ≤ e/2 := by
    have hh : dist (A (pt x t)) (a x) < e/2 :=
      htrace ⟨by simpa [mem_ball, Real.dist_eq, abs_of_pos ht0] using htq, ht0⟩
    simpa only [w, dist_eq_norm] using hh.le
  have heq : P y-P x-(y-x) • a x =
      (P y-F w-((y : ℂ)-w)*A w) - (P x-F w-((x : ℂ)-w)*A w) +
        ((y : ℂ)-x)*(A w-a x) := by
    simp only [Complex.real_smul, Complex.ofReal_sub]
    ring
  rw [heq]
  calc
    _ ≤ ‖P y-F w-((y : ℂ)-w)*A w‖ + ‖P x-F w-((x : ℂ)-w)*A w‖ +
        ‖((y : ℂ)-x)*(A w-a x)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 4*(e/10)*t + e/10*t + t*(e/2) := by
      rw [norm_mul, ← dist_eq_norm (y : ℂ) (x : ℂ), hyx']
      gcongr
    _ = e*‖y-x‖ := by rw [Real.norm_eq_abs]; dsimp [t]; ring

end EdgeD

-- 通过水平差商和最大模原理得到导数的连续延拓。
namespace EdgeC

private theorem open_up : IsOpen Up := isOpen_lt continuous_const continuous_im

private theorem continuous_A {F A : ℂ → ℂ}
    (h : ∀ z ∈ Up, HasDerivAt F (A z) z) : ContinuousOn A Up := by
  have hf : DifferentiableOn ℂ F Up := fun z hz => (h z hz).differentiableAt.differentiableWithinAt
  exact (hf.deriv open_up).continuousOn.congr (fun z hz => (h z hz).deriv.symm)

private def av (A : ℂ → ℂ) (a : ℝ → ℂ) (h : ℝ) (z : ℂ) : ℂ :=
  if 0 < z.im then ∫ t in (0 : ℝ)..1, A (z + (t * h : ℝ))
  else ∫ t in (0 : ℝ)..1, a (z.re + t * h)

private theorem av_zero (A : ℂ → ℂ) (a : ℝ → ℂ) (z : ℂ) :
    av A a 0 z = if 0 < z.im then A z else a z.re := by
  simp [av]

private theorem continuous_av_up {A : ℂ → ℂ} (ha : ContinuousOn A Up) (a : ℝ → ℂ) :
    ContinuousOn (fun p : ℝ × ℂ => av A a p.1 p.2) (univ ×ˢ Up) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun p : (univ ×ˢ Up : Set (ℝ × ℂ)) × ℝ =>
      A (p.1.val.2 + (p.2 * p.1.val.1 : ℝ))) := by
    apply ha.comp_continuous (by fun_prop)
    intro p
    simpa [Up] using p.1.property.2
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun p : (univ ×ˢ Up : Set (ℝ × ℂ)) => fun t : ℝ =>
      A (p.val.2 + (t * p.val.1 : ℝ))) hc 0 1
  convert hi using 1
  ext p
  simp [av, show 0 < p.val.2.im from p.property.2]

private theorem continuous_av_real (A : ℂ → ℂ) {a : ℝ → ℂ} (ha : Continuous a) :
    Continuous (fun p : ℝ × ℝ => av A a p.1 (p.2 : ℂ)) := by
  have hc : Continuous (fun p : (ℝ × ℝ) × ℝ => a (p.1.2 + p.2 * p.1.1)) := by fun_prop
  simpa [av] using
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1

private theorem av_eq {P A : ℂ → ℂ} {a : ℝ → ℂ}
    (h : ∀ z ∈ Up, HasDerivAt P (A z) z)
    (ha : Continuous a) (hp : ∀ x : ℝ, HasDerivAt (fun t : ℝ => P t) (a x) x)
    {r : ℝ} (hr : r ≠ 0) {z : ℂ} (hz : z ∈ ClosedUp) :
    av A a r z = (P (z + (r : ℂ)) - P z) / (r : ℂ) := by
  have hc := continuous_A h
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  apply (eq_div_iff hr').2
  rw [mul_comm]
  by_cases hy : 0 < z.im
  · simp only [av, if_pos hy]
    rw [← intervalIntegral.integral_const_mul]
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ => P (z + (s * r : ℝ)))
        ((r : ℂ) * A (z + (t * r : ℝ))) t := by
      simpa [mul_comm, Function.comp_def] using!
        (h (z + (t * r : ℝ)) (by simpa [Up] using hy)).comp t
          (((hasDerivAt_id t).mul_const r).ofReal_comp.const_add z)
    have hi : IntervalIntegrable (fun t : ℝ => (r : ℂ) * A (z + (t * r : ℝ))) volume 0 1 := by
      apply Continuous.intervalIntegrable
      exact continuous_const.mul (hc.comp_continuous (by fun_prop) (fun t => by simpa [Up] using hy))
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  · have hy0 : z.im = 0 := le_antisymm (le_of_not_gt hy) hz
    have ez : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hy0]
    rw [ez]
    simp only [av, ofReal_im, lt_self_iff_false, ↓reduceIte, ofReal_re]
    rw [← intervalIntegral.integral_const_mul]
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ => P ((z.re + s * r : ℝ) : ℂ))
        ((r : ℂ) * a (z.re + t * r)) t := by
      simpa [real_smul, mul_comm, Function.comp_def] using!
        (hp (z.re + t * r)).scomp t (((hasDerivAt_id t).mul_const r).const_add z.re)
    have hi : IntervalIntegrable (fun t : ℝ => (r : ℂ) * a (z.re + t * r)) volume 0 1 :=
      (continuous_const.mul (ha.comp (by fun_prop))).intervalIntegrable _ _
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi

private theorem max_uniform {ι : Type*} {l : Filter ι} [l.NeBot]
    {D : Set ℂ} (hD : Bornology.IsBounded D) {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    (hd : ∀ᶠ i in l, DiffContOnCl ℂ (f i) D)
    (hb : TendstoUniformlyOn f g l (frontier D))
    (hp : ∀ z ∈ closure D, Tendsto (fun i => f i z) l (𝓝 (g z))) :
    ContinuousOn g (closure D) := by
  have hu : TendstoUniformlyOn f g l (closure D) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have he := (Metric.tendstoUniformlyOn_iff.mp hb) (ε / 4) (by positivity)
    filter_upwards [hd, he] with i hdi hei
    intro z hz
    have hbnd : ∀ᶠ j in l, ‖f i z - f j z‖ ≤ ε / 2 := by
      filter_upwards [hd, he] with j hdj hej
      apply Complex.norm_le_of_forall_mem_frontier_norm_le hD (hdi.sub hdj) _ hz
      intro w hw
      have h1 := hei w hw
      have h2 := hej w hw
      dsimp
      calc
        ‖f i w - f j w‖ ≤ ‖f i w - g w‖ + ‖g w - f j w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε / 2 := by rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (f i w)] ; linarith
    have hh := le_of_tendsto (tendsto_const_nhds.sub (hp z hz)).norm hbnd
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt hh (by linarith)
  exact hu.continuousOn (hd.mono (fun i hi => hi.continuousOn)).frequently

private theorem cauchy_bound {P A : ℂ → ℂ}
    (h : ∀ z ∈ Up, HasDerivAt P (A z) z) (hc : ContinuousOn P ClosedUp) (x : ℝ) :
    ∃ C > 0, ∀ z : ℂ, |z.re - x| ≤ 2 → 0 < z.im → z.im ≤ 1 →
      ‖A z‖ ≤ C / z.im := by
  let K : Set ℂ := Icc (x - 4) (x + 4) ×ℂ Icc 0 2
  have hk : IsCompact K :=
    isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_Icc.reProdIm isClosed_Icc, (isBounded_Icc (x - 4) (x + 4)).reProdIm (isBounded_Icc 0 2)⟩
  have hkc : ContinuousOn P K := hc.mono (fun z hz => hz.2.1)
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn hkc
  refine ⟨2 * (|M| + 1), by positivity, ?_⟩
  intro z hx hy hy1
  have hball : closedBall z (z.im / 2) ⊆ Up ∩ K := by
    intro w hw
    have hw' : ‖w - z‖ ≤ z.im / 2 := mem_closedBall_iff_norm.mp hw
    have hr := (abs_re_le_norm (w - z)).trans hw'
    have hi := (abs_im_le_norm (w - z)).trans hw'
    simp only [sub_re, sub_im] at hr hi
    have hx' := abs_le.mp hx
    have hr' := abs_le.mp hr
    have hi' := abs_le.mp hi
    exact ⟨by change 0 < w.im; linarith,
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hd : DiffContOnCl ℂ P (ball z (z.im / 2)) :=
    ⟨fun w hw => (h w (hball (ball_subset_closedBall hw)).1).differentiableAt.differentiableWithinAt,
      hc.mono (fun w hw => show 0 ≤ w.im from le_of_lt (hball (closure_ball_subset_closedBall hw)).1)⟩
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < z.im / 2)
    hd (C := |M| + 1) (fun w hw => (hM w (hball (sphere_subset_closedBall hw)).2).trans
      (by linarith [le_abs_self M]))
  rw [(h z hy).deriv] at hb
  calc
    ‖A z‖ ≤ (|M| + 1) / (z.im / 2) := hb
    _ = 2 * (|M| + 1) / z.im := by ring

private def wt (x : ℝ) (z : ℂ) : ℂ := (z - (x - 1 : ℝ)) ^ 2 * (z - (x + 1 : ℝ)) ^ 2
private def box (x : ℝ) : Set ℂ := Ioo (x - 1) (x + 1) ×ℂ Ioo 0 1

private theorem closure_box (x : ℝ) :
    closure (box x) = Icc (x - 1) (x + 1) ×ℂ Icc 0 1 := by
  simp only [box, closure_reProdIm, closure_Ioo (by linarith : x - 1 ≠ x + 1),
    closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]

private theorem wt_cont (x : ℝ) : Continuous (wt x) := by unfold wt; fun_prop

private theorem wt_diff (x : ℝ) : Differentiable ℂ (wt x) := by unfold wt; fun_prop

private theorem weighted_diff {P A : ℂ → ℂ} {a : ℝ → ℂ}
    (h : ∀ z ∈ Up, HasDerivAt P (A z) z) (hc : ContinuousOn P ClosedUp)
    (ha : Continuous a) (hp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => P s) (a t) t)
    (x : ℝ) {r : ℝ} (hr : r ≠ 0) :
    DiffContOnCl ℂ (fun z => wt x z * av A a r z) (box x) := by
  have he : EqOn (fun z => wt x z * av A a r z)
      (fun z => wt x z * ((P (z + (r : ℂ)) - P z) / (r : ℂ))) (closure (box x)) := by
    intro z hz
    dsimp
    rw [av_eq h ha hp hr]
    exact (closure_box x ▸ hz).2.1
  have hd : DiffContOnCl ℂ
      (fun z => wt x z * ((P (z + (r : ℂ)) - P z) / (r : ℂ))) (box x) := by
    constructor
    · intro z hz
      apply DifferentiableAt.differentiableWithinAt
      apply (wt_diff x z).mul
      apply DifferentiableAt.div_const
      apply DifferentiableAt.sub
      · exact (h _ (by simpa [Up] using hz.2.1)).differentiableAt.comp z
          (differentiableAt_id.add_const _)
      · exact (h z hz.2.1).differentiableAt
    · apply (wt_cont x).continuousOn.mul
      apply ContinuousOn.div_const
      apply ContinuousOn.sub
      · exact hc.comp (by fun_prop) (fun z hz => by
          simpa [ClosedUp] using (closure_box x ▸ hz).2.1)
      · exact hc.mono (fun z hz => (closure_box x ▸ hz).2.1)
  exact ⟨hd.differentiableOn.congr (he.mono subset_closure), hd.continuousOn.congr he⟩

private theorem norm_wt_side {x : ℝ} {z : ℂ}
    (hs : z.re = x - 1 ∨ z.re = x + 1) (hy : 0 ≤ z.im) (hy1 : z.im ≤ 1) :
    ‖wt x z‖ ≤ 9 * z.im ^ 2 := by
  have hsmall (e : ℝ) (he : z.re = e) : ‖z - (e : ℂ)‖ = z.im := by
    rw [← abs_im_eq_norm.mpr (by simp [he]), sub_im, ofReal_im, sub_zero, abs_of_nonneg hy]
  have hlarge (e : ℝ) (he : |z.re - e| = 2) : ‖z - (e : ℂ)‖ ≤ 3 := by
    have hh := norm_le_abs_re_add_abs_im (z - (e : ℂ))
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero, abs_of_nonneg hy, he] at hh
    linarith
  rcases hs with hs | hs
  · have h1 := hsmall (x - 1) hs
    have h2 := hlarge (x + 1) (by rw [hs]; ring_nf; norm_num)
    simp only [wt, norm_mul, norm_pow, h1]
    nlinarith [norm_nonneg (z - ((x + 1 : ℝ) : ℂ)), sq_nonneg z.im,
      mul_nonneg (sq_nonneg z.im) (show 9 - ‖z - ((x + 1 : ℝ) : ℂ)‖ ^ 2 ≥ 0 by nlinarith [norm_nonneg (z - ((x + 1 : ℝ) : ℂ))])] 
  · have h1 := hsmall (x + 1) hs
    have h2 := hlarge (x - 1) (by rw [hs]; ring_nf; norm_num)
    simp only [wt, norm_mul, norm_pow, h1]
    nlinarith [norm_nonneg (z - ((x - 1 : ℝ) : ℂ)), sq_nonneg z.im,
      mul_nonneg (sq_nonneg z.im) (show 9 - ‖z - ((x - 1 : ℝ) : ℂ)‖ ^ 2 ≥ 0 by nlinarith [norm_nonneg (z - ((x - 1 : ℝ) : ℂ))])]

private theorem weighted_side_bound {A : ℂ → ℂ} (a : ℝ → ℂ) {x C : ℝ} (hC : 0 < C)
    (hb : ∀ z : ℂ, |z.re - x| ≤ 2 → 0 < z.im → z.im ≤ 1 → ‖A z‖ ≤ C / z.im)
    {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) {z : ℂ}
    (hs : z.re = x - 1 ∨ z.re = x + 1) (hy : z.im ∈ Icc (0 : ℝ) 1) :
    ‖wt x z * av A a r z‖ ≤ 9 * C * z.im := by
  have hw := norm_wt_side hs hy.1 hy.2
  by_cases hz : 0 < z.im
  · have hav : ‖av A a r z‖ ≤ C / z.im := by
      simp only [av, if_pos hz]
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := C / z.im) (f := fun t => A (z + (t * r : ℝ)))
      simp only [sub_zero, abs_one, mul_one] at hh
      apply hh
      intro t ht
      have ht' : 0 < t ∧ t ≤ 1 := by simpa using ht
      have htr : |t * r| ≤ 1 := by
        rw [abs_mul, abs_of_pos ht'.1]
        have har : |r| ≤ 1 := abs_le.mpr hr
        nlinarith [abs_nonneg r]
      have hb' := hb (z + (t * r : ℝ))
      simp only [add_im, ofReal_im, add_zero] at hb'
      apply hb'
      · simp only [add_re, ofReal_re]
        have hx : |z.re - x| ≤ 1 := by rcases hs with hs | hs <;> rw [hs] <;> ring_nf <;> norm_num
        calc
          |z.re + t * r - x| = |(z.re - x) + t * r| := by congr 1; ring
          _ ≤ |z.re - x| + |t * r| := abs_add_le _ _
          _ ≤ 2 := by linarith
      · simpa using hz
      · simpa using hy.2
    rw [norm_mul]
    calc
      ‖wt x z‖ * ‖av A a r z‖ ≤ (9 * z.im ^ 2) * (C / z.im) :=
        mul_le_mul hw hav (norm_nonneg _) (by positivity)
      _ = 9 * C * z.im := by field_simp
  · have hz0 : z.im = 0 := le_antisymm (le_of_not_gt hz) hy.1
    have hw0 : wt x z = 0 := norm_eq_zero.mp (le_antisymm (by simpa [hz0] using hw) (norm_nonneg _))
    simp [hw0, hz0]

private theorem weighted_pointwise {F A : ℂ → ℂ} {a : ℝ → ℂ}
    (h : ∀ z ∈ Up, HasDerivAt F (A z) z) (ha : Continuous a) (x : ℝ) (z : ℂ) :
    Tendsto (fun r => wt x z * av A a r z) (𝓝 (0 : ℝ)) (𝓝 (wt x z * av A a 0 z)) := by
  apply Tendsto.const_mul
  by_cases hz : 0 < z.im
  · have hh := (continuous_av_up (continuous_A h) a).comp_continuous
      (f := fun r : ℝ => (r, z)) (by fun_prop) (fun r => ⟨mem_univ _, hz⟩)
    exact hh.continuousAt
  · have hh := (continuous_av_real A ha).comp
      (continuous_id.prodMk (continuous_const (y := z.re)))
    have he : (fun r : ℝ => av A a r z) = (fun r : ℝ => av A a r (z.re : ℂ)) := by
      ext r; simp [av, hz]
    simpa only [Function.comp_def, id_eq, ← he, av, hz, ofReal_im, lt_self_iff_false,
      ↓reduceIte, ofReal_re] using (hh.continuousAt (x := (0 : ℝ))).tendsto

private theorem weighted_frontier {P A : ℂ → ℂ} {a : ℝ → ℂ}
    (h : ∀ z ∈ Up, HasDerivAt P (A z) z) (hc : ContinuousOn P ClosedUp)
    (ha : Continuous a) (x : ℝ) :
    ContinuousOn (fun p : ℝ × ℂ => wt x p.2 * av A a p.1 p.2)
      (Icc (-1 : ℝ) 1 ×ˢ frontier (box x)) := by
  let H : ℝ × ℂ → ℂ := fun p => wt x p.2 * av A a p.1 p.2
  let B : Set ℂ := Icc (x - 1) (x + 1) ×ℂ ({0} : Set ℝ)
  let T : Set ℂ := Icc (x - 1) (x + 1) ×ℂ ({1} : Set ℝ)
  let S : Set ℂ := ({x - 1, x + 1} : Set ℝ) ×ℂ Icc (0 : ℝ) 1
  have hu : ContinuousOn H (univ ×ˢ Up) :=
    ((wt_cont x).comp continuous_snd).continuousOn.mul (continuous_av_up (continuous_A h) a)
  have hb : ContinuousOn H (Icc (-1 : ℝ) 1 ×ˢ B) := by
    have hh : Continuous (fun p : ℝ × ℂ => wt x p.2 * av A a p.1 (p.2.re : ℂ)) :=
      ((wt_cont x).comp continuous_snd).mul
        ((continuous_av_real A ha).comp (continuous_fst.prodMk (continuous_re.comp continuous_snd)))
    apply hh.continuousOn.congr
    intro p hp
    have him : p.2.im = 0 := hp.2.2
    simp [H, av, him]
  have ht : ContinuousOn H (Icc (-1 : ℝ) 1 ×ˢ T) :=
    hu.mono (fun p hp => ⟨mem_univ _, by change 0 < p.2.im; rw [show p.2.im = 1 from hp.2.2]; norm_num⟩)
  obtain ⟨C, hC, hbC⟩ := cauchy_bound h hc x
  have hside : ContinuousOn H (Icc (-1 : ℝ) 1 ×ˢ S) := by
    intro p hp
    have hs : p.2.re = x - 1 ∨ p.2.re = x + 1 := by simpa [S] using hp.2.1
    have hy : p.2.im ∈ Icc (0 : ℝ) 1 := hp.2.2
    by_cases hz : 0 < p.2.im
    · exact (hu.continuousAt ((isOpen_univ.prod open_up).mem_nhds ⟨mem_univ _, hz⟩)).continuousWithinAt
    · have hy0 : p.2.im = 0 := le_antisymm (le_of_not_gt hz) hy.1
      have hp0 : H p = 0 := by
        apply norm_eq_zero.mp
        apply le_antisymm _ (norm_nonneg _)
        simpa [H, hy0] using weighted_side_bound a hC hbC hp.1 hs hy
      change Tendsto H (𝓝[Icc (-1 : ℝ) 1 ×ˢ S] p) (𝓝 (H p))
      rw [hp0]
      apply squeeze_zero_norm' (a := fun q : ℝ × ℂ => 9 * C * q.2.im)
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact weighted_side_bound a hC hbC hq.1 (by simpa [S] using hq.2.1) hq.2.2
      · simpa [hy0] using
          (((continuous_im.comp continuous_snd).const_mul (9 * C)).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds : Tendsto (fun q : ℝ × ℂ => 9 * C * q.2.im)
              (𝓝[Icc (-1 : ℝ) 1 ×ˢ S] p) (𝓝 (9 * C * p.2.im)))
  have hB : IsClosed (Icc (-1 : ℝ) 1 ×ˢ B) := isClosed_Icc.prod (isClosed_Icc.reProdIm isClosed_singleton)
  have hT : IsClosed (Icc (-1 : ℝ) 1 ×ˢ T) := isClosed_Icc.prod (isClosed_Icc.reProdIm isClosed_singleton)
  have hS : IsClosed (Icc (-1 : ℝ) 1 ×ˢ S) := isClosed_Icc.prod ((((finite_singleton (x + 1)).insert (x - 1)).isClosed).reProdIm isClosed_Icc)
  apply ((hb.union_of_isClosed ht hB hT).union_of_isClosed hside (hB.union hT) hS).mono
  intro p hp
  have hp' := hp.2
  simp only [box, frontier_reProdIm, closure_Ioo (by linarith : x - 1 ≠ x + 1),
    closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), frontier_Ioo (by linarith : x - 1 < x + 1),
    frontier_Ioo (by norm_num : (0 : ℝ) < 1), mem_union, mem_reProdIm,
    mem_insert_iff, mem_singleton_iff] at hp'
  rcases hp' with ⟨hr, hi | hi⟩ | ⟨hr, hi⟩
  · exact Or.inl (Or.inl ⟨hp.1, hr, hi⟩)
  · exact Or.inl (Or.inr ⟨hp.1, hr, hi⟩)
  · exact Or.inr ⟨hp.1, by simpa [S] using hr, hi⟩

private theorem weighted_continuous {P A : ℂ → ℂ} {a : ℝ → ℂ}
    (h : ∀ z ∈ Up, HasDerivAt P (A z) z) (hc : ContinuousOn P ClosedUp)
    (ha : Continuous a) (hp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => P s) (a t) t) (x : ℝ) :
    ContinuousOn (fun z => wt x z * av A a 0 z) (closure (box x)) := by
  have hbd : Bornology.IsBounded (box x) := (isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)
  have hcompact : IsCompact (frontier (box x)) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_frontier, hbd.closure.subset frontier_subset_closure⟩
  have hu := UniformContinuousOn.tendstoUniformlyOn
    (F := fun r z => wt x z * av A a r z)
    ((isCompact_Icc.prod hcompact).uniformContinuousOn_of_continuous (weighted_frontier h hc ha x))
    (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds (by norm_num) (by norm_num))] at hu
  apply max_uniform (l := 𝓝[≠] (0 : ℝ)) hbd
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact weighted_diff h hc ha hp x hr
  · exact fun u hu' => (hu u hu').filter_mono nhdsWithin_le_nhds
  · intro z hz
    exact (weighted_pointwise h ha x z).mono_left nhdsWithin_le_nhds

private theorem continuous_extension {P A : ℂ → ℂ} {a : ℝ → ℂ}
    (h : ∀ z ∈ Up, HasDerivAt P (A z) z) (hc : ContinuousOn P ClosedUp)
    (ha : Continuous a) (hp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => P s) (a t) t) :
    ContinuousOn (av A a 0) ClosedUp := by
  intro z hz
  by_cases hy : 0 < z.im
  · have hh : ContinuousAt A z := (continuous_A h).continuousAt (open_up.mem_nhds hy)
    apply ContinuousAt.continuousWithinAt
    apply hh.congr_of_eventuallyEq
    filter_upwards [open_up.mem_nhds hy] with w hw
    simp [av_zero, show 0 < w.im from hw]
  · have hy0 : z.im = 0 := le_antisymm (le_of_not_gt hy) hz
    have ez : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hy0]
    have hw : wt z.re z = 1 := by
      conv_lhs => arg 2; rw [ez]
      simp only [wt, ofReal_sub, ofReal_add, ofReal_one]
      ring
    have hzbox : z ∈ closure (box z.re) := by
      rw [closure_box]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hn : closure (box z.re) ∈ 𝓝[ClosedUp] z := by
      have h1 : ∀ᶠ w : ℂ in 𝓝 z, z.re - 1 < w.re :=
        (isOpen_lt continuous_const continuous_re).mem_nhds (by change z.re - 1 < z.re; linarith)
      have h2 : ∀ᶠ w : ℂ in 𝓝 z, w.re < z.re + 1 :=
        (isOpen_lt continuous_re continuous_const).mem_nhds (by change z.re < z.re + 1; linarith)
      have h3 : ∀ᶠ w : ℂ in 𝓝 z, w.im < 1 :=
        (isOpen_lt continuous_im continuous_const).mem_nhds (by change z.im < 1; linarith)
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
        h3.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw1 hw2 hw3 hw4
      rw [closure_box]
      exact ⟨⟨hw1.le, hw2.le⟩, ⟨hw4, hw3.le⟩⟩
    have hh := ((weighted_continuous h hc ha hp z.re) z hzbox).mono_of_mem_nhdsWithin hn
    have hw0 : wt z.re z ≠ 0 := by rw [hw]; norm_num
    have hh' := hh.div ((wt_cont z.re).continuousAt.continuousWithinAt) hw0
    apply hh'.congr_of_eventuallyEq
    · have he : ∀ᶠ w in 𝓝 z, wt z.re w ≠ 0 := (wt_cont z.re).continuousAt.eventually_ne hw0
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with w hw'
      exact (mul_div_cancel_left₀ (av A a 0 w) hw').symm
    · simp [hw]

theorem boundary (F A : ℂ → ℂ) (a : ℝ → ℂ)
    (h : ∀ z ∈ Up, HasDerivAt F (A z) z) (ha : Continuous a) (hd : DTrace F a) :
    Edge F A a := by
  obtain ⟨P, hPF, hc, hp⟩ := hd
  have hP : ∀ z ∈ Up, HasDerivAt P (A z) z := by
    intro z hz
    exact (h z hz).congr_of_eventuallyEq (hPF.eventuallyEq_of_mem (open_up.mem_nhds hz))
  refine ⟨P, av A a 0, hPF, ?_, hc, continuous_extension hP hc ha hp, hp, ?_⟩
  · intro z hz
    simp [av_zero, show 0 < z.im from hz]
  · intro x
    simp [av_zero]

end EdgeC

-- 径向积分保持全纯性。
namespace RayH

private theorem swap_integrals (F : ℂ → ℝ → Vec)
    (hF : Continuous F.uncurry) (c : ℝ → ℂ) (hc : Continuous c) (a b : ℝ) :
    (∫ x in a..b, ∫ t in (0 : ℝ)..1, F (c x) t) =
      ∫ t in (0 : ℝ)..1, ∫ x in a..b, F (c x) t := by
  apply intervalIntegral_intervalIntegral_swap
  have h : Continuous (fun p : ℝ × ℝ => F (c p.1) p.2) :=
    hF.comp ((hc.comp continuous_fst).prodMk continuous_snd)
  exact (h.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

private theorem wedge_swap (F : ℂ → ℝ → Vec) (hF : Continuous F.uncurry) (z w : ℂ) :
    wedgeIntegral z w (fun x => ∫ t in (0 : ℝ)..1, F x t) =
      ∫ t in (0 : ℝ)..1, wedgeIntegral z w (fun x => F x t) := by
  have hh : Continuous (fun p : ℝ × ℝ => F (p.2 + z.im * I) p.1) := by
    exact hF.comp ((continuous_ofReal.comp continuous_snd |>.add continuous_const).prodMk
      continuous_fst)
  have hv : Continuous (fun p : ℝ × ℝ => F (w.re + p.2 * I) p.1) := by
    exact hF.comp ((continuous_const.add
      ((continuous_ofReal.comp continuous_snd).mul continuous_const)).prodMk continuous_fst)
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun t x : ℝ => F (x + z.im * I) t) hh z.re w.re
  have vi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun t y : ℝ => F (w.re + y * I) t) hv z.im w.im
  simp only [wedgeIntegral]
  rw [swap_integrals F hF _ (by fun_prop), swap_integrals F hF _ (by fun_prop)]
  have hi' : IntervalIntegrable (fun t : ℝ => ∫ x in z.re..w.re,
      F (x + z.im * I) t) volume 0 1 := hi.intervalIntegrable 0 1
  have hv' : IntervalIntegrable (fun t : ℝ => I • ∫ y in z.im..w.im,
      F (w.re + y * I) t) volume 0 1 := (vi.const_smul I).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hi' hv', intervalIntegral.integral_smul]

private theorem hol_integral (F : ℂ → ℝ → Vec) (hF : Continuous F.uncurry)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun z => F z t) Up) :
    DifferentiableOn ℂ (fun z => ∫ t in (0 : ℝ)..1, F z t) Up := by
  apply (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn
    (isOpen_lt continuous_const Complex.continuous_im)).mp
  refine ⟨?_, (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1).continuousOn⟩
  intro z w hzw
  rw [wedge_swap F hF z w, wedge_swap F hF w z, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  exact (hd t (by simpa using ht)).isConservativeOn z w hzw

theorem radial : RayHol := by
  intro h hc hd
  let q : ℂ → ℂ := fun z => z.re + max z.im 0 * I
  have hq : Continuous q := by unfold q; fun_prop
  have hqm (z : ℂ) : q z ∈ ClosedUp := by
    simp only [q, ClosedUp, Set.mem_ofPred_eq, add_im, ofReal_im, mul_im,
      ofReal_re, I_im, I_re, mul_one, zero_mul, add_zero, zero_add]
    exact le_max_right _ _
  have hqe {z : ℂ} (hz : z ∈ ClosedUp) : q z = z := by
    simpa only [q, max_eq_left (show 0 ≤ z.im from hz)] using Complex.re_add_im z
  let H : ℂ → Vec := h ∘ q
  have hH : Continuous H := by
    exact continuousOn_univ.mp (hc.comp hq.continuousOn (fun z _ => hqm z))
  have hHe {z : ℂ} (hz : z ∈ ClosedUp) : H z = h z := by
    change h (q z) = h z
    rw [hqe hz]
  let F : ℂ → ℝ → Vec := fun z t => z • H (t • z)
  have hF : Continuous F.uncurry := by
    exact continuous_fst.smul (hH.comp (continuous_snd.smul continuous_fst))
  have hmem {z : ℂ} (hz : z ∈ ClosedUp) {t : ℝ} (ht : 0 ≤ t) : t • z ∈ ClosedUp := by
    change 0 ≤ (t • z).im
    simpa using mul_nonneg ht hz
  have heq : EqOn (fun z => ∫ t in (0 : ℝ)..1, F z t) (ray h) ClosedUp := by
    intro z hz
    apply intervalIntegral.integral_congr
    intro t ht
    change z • H (t • z) = z • h (t • z)
    rw [hHe (hmem hz (by simpa using ht.1))]
  have hu : Up ⊆ ClosedUp := fun z hz => (show 0 ≤ z.im from le_of_lt hz)
  refine ⟨(intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1).continuousOn.congr heq.symm, ?_⟩
  apply (hol_integral F hF ?_).congr (heq.mono hu).symm
  intro t ht
  have he : EqOn (fun z => z • h (t • z)) (fun z => F z t) Up := by
    intro z hz
    change z • h (t • z) = z • H (t • z)
    rw [hHe (hmem (hu hz) ht.1)]
  apply DifferentiableOn.congr _ he.symm
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · subst t
    simpa using (differentiableOn_id.smul_const (h 0) :
      DifferentiableOn ℂ (fun z : ℂ => z • h 0) Up)
  · apply (differentiableOn_id : DifferentiableOn ℂ (fun z : ℂ => z) Up).smul
    apply hd.comp (differentiable_id.const_smul t).differentiableOn
    intro z hz
    change 0 < (t • z).im
    simpa using mul_pos ht0 hz

end RayH

-- 在闭上半平面的紧集上对 Picard 级数求和。
namespace Pic

def term (A : ℂ → Mat) (b : Vec) : ℕ → ℂ → Vec
  | 0 => fun _ => b
  | n + 1 => ray (fun z => A z (term A b n z))

lemma regular (hr : RayHol) {A : ℂ → Mat} (hA : ContinuousOn A ClosedUp)
    (dA : DifferentiableOn ℂ A Up) (b : Vec) (n : ℕ) :
    ContinuousOn (term A b n) ClosedUp ∧ DifferentiableOn ℂ (term A b n) Up := by
  induction n with
  | zero => exact ⟨continuousOn_const, differentiableOn_const _⟩
  | succ n ih => exact hr _ (hA.clm_apply ih.1) (dA.clm_apply ih.2)

lemma smul_mem {z : ℂ} (hz : z ∈ ClosedUp) {t : ℝ} (ht : 0 ≤ t) :
    t • z ∈ ClosedUp := by
  change 0 ≤ (t • z).im
  simpa using mul_nonneg ht hz

lemma smul_norm_le {z : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖t • z‖ ≤ ‖z‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

lemma term_bound {A : ℂ → Mat} (b : Vec) {R M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ z ∈ ClosedUp, ‖z‖ ≤ R → ‖A z‖ ≤ M) (n : ℕ) :
    ∀ z ∈ ClosedUp, ‖z‖ ≤ R →
      ‖term A b n z‖ ≤ ‖b‖ * (M * ‖z‖)^n / (n.factorial : ℝ) := by
  induction n with
  | zero => intro z hz hR; simp [term]
  | succ n ih =>
    intro z hz hR
    let C := ‖b‖ * (M * ‖z‖)^(n+1) / (n.factorial : ℝ)
    have hb : ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖z • A (t • z) (term A b n (t • z))‖ ≤ C * t^n := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hz' := smul_mem hz ht.1.le
      have hR' := (smul_norm_le ht').trans hR
      calc
        _ ≤ ‖z‖ * (‖A (t • z)‖ * ‖term A b n (t • z)‖) := by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left ((A (t • z)).le_opNorm _) (norm_nonneg _)
        _ ≤ ‖z‖ * (M * (‖b‖ * (M * ‖t • z‖)^n / (n.factorial : ℝ))) := by
          gcongr
          · exact hA _ hz' hR'
          · exact ih _ hz' hR'
        _ = C * t^n := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
          dsimp [C]
          simp only [pow_succ, mul_pow]
          ring
    calc
      ‖term A b (n+1) z‖ ≤ ∫ t in (0 : ℝ)..1, C * t^n := by
        exact intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
          (Filter.Eventually.of_forall hb)
          ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable 0 1)
      _ = ‖b‖ * (M * ‖z‖)^(n+1) / ((n+1).factorial : ℝ) := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        dsimp [C]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring

lemma matrix_bound {A : ℂ → Mat} (hA : ContinuousOn A ClosedUp) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ ClosedUp, ‖z‖ ≤ R → ‖A z‖ ≤ M := by
  have hc : IsClosed ClosedUp := isClosed_le continuous_const Complex.continuous_im
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) R).inter_right hc).exists_bound_of_continuousOn
    (hA.mono inter_subset_right)
  refine ⟨max M 0, le_max_right _ _, fun z hz hR => ?_⟩
  exact (hM z ⟨by simpa using hR, hz⟩).trans (le_max_left _ _)

lemma uniform_bound {A : ℂ → Mat} (hA : ContinuousOn A ClosedUp) (b : Vec)
    (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n z, z ∈ ClosedUp → ‖z‖ ≤ R → ‖term A b n z‖ ≤ u n := by
  obtain ⟨M, hM, hMA⟩ := matrix_bound hA R
  refine ⟨fun n => ‖b‖ * (M*R)^n / (n.factorial : ℝ), ?_, ?_⟩
  · simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (M*R)).mul_left ‖b‖
  · intro n z hz hzR
    refine (term_bound b hM hMA n z hz hzR).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hM (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hzR hM) n) (norm_nonneg _)) (by positivity)

lemma summable_term {A : ℂ → Mat} (hA : ContinuousOn A ClosedUp) (b : Vec)
    {z : ℂ} (hz : z ∈ ClosedUp) : Summable (fun n => term A b n z) := by
  obtain ⟨u, hu, hb⟩ := uniform_bound hA b ‖z‖
  exact (hu.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hb n z hz le_rfl)).of_norm

theorem construct (hr : RayHol) : Construct := by
  intro A hA dA b
  let Y : ℂ → Vec := fun z => ∑' n, term A b n z
  have hreg := regular hr hA dA b
  have hopen : IsOpen Up := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨u, hu, hb⟩ := uniform_bound hA b (‖z‖+1)
    have hc : ContinuousOn Y (ClosedUp ∩ closedBall 0 (‖z‖+1)) :=
      continuousOn_tsum (fun n => (hreg n).1.mono inter_subset_left) hu
        (fun n w hw => hb n w hw.1 (by simpa using hw.2))
    exact (continuousWithinAt_inter (closedBall_mem_nhds_of_mem (by simp : z ∈ ball (0 : ℂ) (‖z‖+1)))).mp
      (hc z ⟨hz, by simp⟩)
  · intro z hz
    obtain ⟨u, hu, hb⟩ := uniform_bound hA b (‖z‖+1)
    have ho : IsOpen (Up ∩ ball 0 (‖z‖+1)) := hopen.inter isOpen_ball
    have hd : DifferentiableOn ℂ Y (Up ∩ ball 0 (‖z‖+1)) :=
      Complex.differentiableOn_tsum_of_summable_norm hu
        (fun n => (hreg n).2.mono inter_subset_left) ho
        (fun n w hw => hb n w (show 0 ≤ w.im from (show 0 < w.im from hw.1).le) (by simpa using (mem_ball_zero_iff.mp hw.2).le))
    exact (hd.differentiableAt (ho.mem_nhds ⟨hz, by simp⟩)).differentiableWithinAt
  · intro z hz
    obtain ⟨u, hu, hb⟩ := uniform_bound hA b ‖z‖
    obtain ⟨M, hM, hMA⟩ := matrix_bound hA ‖z‖
    have hpath : ContinuousOn (fun t : ℝ => t • z) (Icc 0 1) := by fun_prop
    have hmap : MapsTo (fun t : ℝ => t • z) (Icc 0 1) ClosedUp :=
      fun t ht => smul_mem hz ht.1
    have hi : HasSum (fun n => term A b (n+1) z)
        (∫ t in (0 : ℝ)..1, z • A (t • z) (Y (t • z))) := by
      apply intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ => ‖z‖ * M * u n)
      · intro n
        have hc : ContinuousOn (fun t : ℝ => z • A (t • z) (term A b n (t • z)))
            (Icc 0 1) := ((hA.clm_apply (hreg n).1).comp hpath hmap).const_smul z
        exact (hc.mono (by
          rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
      · intro n
        filter_upwards with t ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          exact ⟨(show 0 < t from (by simpa using ht.1)).le,
            (show t ≤ 1 from (by simpa using ht.2))⟩
        have hz' := hmap ht'
        have hR' := smul_norm_le (z := z) ht'
        calc
          _ ≤ ‖z‖ * (‖A (t • z)‖ * ‖term A b n (t • z)‖) := by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left ((A (t • z)).le_opNorm _) (norm_nonneg _)
          _ ≤ ‖z‖ * (M * u n) := by
            gcongr
            · exact hMA _ hz' hR'
            · exact hb n _ hz' hR'
          _ = ‖z‖ * M * u n := by ring
      · exact Filter.Eventually.of_forall fun _ _ => hu.mul_left _
      · exact intervalIntegrable_const
      · filter_upwards with t ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          exact ⟨(show 0 < t from (by simpa using ht.1)).le,
            (show t ≤ 1 from (by simpa using ht.2))⟩
        exact ((summable_term hA b (hmap ht')).hasSum.mapL (A (t • z))).const_smul z
    change (∑' n, term A b n z) = _
    rw [(summable_term hA b hz).tsum_eq_zero_add, hi.tsum_eq]
    rfl

end Pic

-- 沿射线应用线性微分方程的唯一性。
namespace Flow

lemma linear_unique_Icc {A : ℝ → Mat} {a b c : ℝ} {f g : ℝ → Vec}
    (hA : ContinuousOn A (Icc a b)) (hc : c ∈ Icc a b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf' : ∀ t ∈ Icc a b, HasDerivWithinAt f (A t (f t)) (Icc a b) t)
    (hg' : ∀ t ∈ Icc a b, HasDerivWithinAt g (A t (g t)) (Icc a b) t)
    (heq : f c = g c) : EqOn f g (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let K : NNReal := ⟨max M 0, le_max_right _ _⟩
  have hK (t : ℝ) (ht : t ∈ Icc a b) : LipschitzOnWith K (A t) univ :=
    (ContinuousLinearMap.lipschitzWith_of_opNorm_le
      ((hM t ht).trans (le_max_left _ _))).lipschitzOnWith
  intro t ht
  rcases le_total t c with htc | hct
  · exact ODE_solution_unique_of_mem_Icc_left
      (v := fun t x => A t x) (s := fun _ => univ)
      (fun u hu => hK u ⟨hu.1.le, hu.2.trans hc.2⟩)
      (hf.mono (Icc_subset_Icc_right hc.2))
      (fun u hu => (hf' u ⟨hu.1.le, hu.2.trans hc.2⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hu.1, hu.2.trans hc.2⟩))
      (fun _ _ => mem_univ _)
      (hg.mono (Icc_subset_Icc_right hc.2))
      (fun u hu => (hg' u ⟨hu.1.le, hu.2.trans hc.2⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hu.1, hu.2.trans hc.2⟩))
      (fun _ _ => mem_univ _) heq ⟨ht.1, htc⟩
  · exact ODE_solution_unique_of_mem_Icc_right
      (v := fun t x => A t x) (s := fun _ => univ)
      (fun u hu => hK u ⟨hc.1.trans hu.1, hu.2.le⟩)
      (hf.mono (Icc_subset_Icc_left hc.1))
      (fun u hu => (hf' u ⟨hc.1.trans hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hc.1.trans hu.1, hu.2⟩))
      (fun _ _ => mem_univ _)
      (hg.mono (Icc_subset_Icc_left hc.1))
      (fun u hu => (hg' u ⟨hc.1.trans hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hc.1.trans hu.1, hu.2⟩))
      (fun _ _ => mem_univ _) heq ⟨hct, ht.2⟩

lemma linear_ne_zero_Icc {A : ℝ → Mat} {a b c : ℝ} {f : ℝ → Vec}
    (hA : ContinuousOn A (Icc a b)) (hc : c ∈ Icc a b)
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ t ∈ Icc a b, HasDerivWithinAt f (A t (f t)) (Icc a b) t)
    (h0 : f c ≠ 0) : ∀ t ∈ Icc a b, f t ≠ 0 := by
  intro t ht h
  have hz (u : ℝ) : HasDerivWithinAt (fun _ : ℝ => (0 : Vec))
      (A u 0) (Icc a b) u := by simpa using hasDerivWithinAt_const u (Icc a b) (0 : Vec)
  exact h0 (linear_unique_Icc hA ht hf continuousOn_const hf' (fun u _ => hz u) h hc)

lemma boundary_unique {A : ℂ → Mat} (hA : ContinuousOn A ClosedUp)
    {f g : ℝ → Vec} (hf : ∀ t : ℝ, HasDerivAt f (A t (f t)) t)
    (hg : ∀ t : ℝ, HasDerivAt g (A t (g t)) t) (h0 : f 0 = g 0) : f = g := by
  have hAr : Continuous (fun t : ℝ => A t) := by
    apply continuousOn_univ.mp
    exact hA.comp Complex.continuous_ofReal.continuousOn (by simp [MapsTo, ClosedUp])
  funext t
  apply linear_unique_Icc (a := min 0 t) (b := max 0 t)
    hAr.continuousOn ⟨min_le_left _ _, le_max_left _ _⟩
    (fun u _ => (hf u).continuousAt.continuousWithinAt)
    (fun u _ => (hg u).continuousAt.continuousWithinAt)
    (fun u _ => (hf u).hasDerivWithinAt) (fun u _ => (hg u).hasDerivWithinAt) h0
    ⟨min_le_right _ _, le_max_right _ _⟩

lemma ray_mem_closedUp {z : ℂ} (hz : z ∈ ClosedUp) {t : ℝ} (ht : 0 ≤ t) :
    t • z ∈ ClosedUp := by
  change 0 ≤ (t • z).im
  simpa using mul_nonneg ht hz

lemma continuousOn_ray {E : Type*} [TopologicalSpace E] {F : ℂ → E}
    (hF : ContinuousOn F ClosedUp) {z : ℂ} (hz : z ∈ ClosedUp) :
    ContinuousOn (fun t : ℝ => F (t • z)) (Icc 0 1) :=
  hF.comp (by fun_prop) (fun _ ht => ray_mem_closedUp hz ht.1)

lemma ray_ne_zero {A : ℂ → Mat} {Y : ℂ → Vec}
    (hA : ContinuousOn A ClosedUp) (hY : ContinuousOn Y ClosedUp) (h0 : Y 0 ≠ 0)
    (hd : ∀ z ∈ ClosedUp, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => Y (s • z))
        (z • A (t • z) (Y (t • z))) (Icc 0 1) t) :
    ∀ z ∈ ClosedUp, Y z ≠ 0 := by
  intro z hz
  have hc : ContinuousOn (fun t : ℝ => z • A (t • z)) (Icc 0 1) :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ => z) (Icc 0 1)).smul
      (continuousOn_ray hA hz)
  have hn := linear_ne_zero_Icc hc (c := 0) (by simp)
    (continuousOn_ray hY hz) (hd z hz) (by simpa using h0) 1 (by simp)
  simpa using hn

lemma ray_boundary_eq {A : ℂ → Mat} {Y : ℂ → Vec} {b : Vec}
    (hA : ContinuousOn A ClosedUp) (hY : ContinuousOn Y ClosedUp) (h0 : Y 0 = b)
    (hd : ∀ z ∈ ClosedUp, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => Y (s • z))
        (z • A (t • z) (Y (t • z))) (Icc 0 1) t)
    {w : ℝ → Vec} (hw0 : w 0 = b) (hw : ∀ t : ℝ, HasDerivAt w (A t (w t)) t) :
    ∀ x : ℝ, Y x = w x := by
  intro x
  have hx : (x : ℂ) ∈ ClosedUp := by simp [ClosedUp]
  have hc : ContinuousOn (fun t : ℝ => (x : ℂ) • A (t • (x : ℂ))) (Icc 0 1) :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ => (x : ℂ)) (Icc 0 1)).smul
      (continuousOn_ray hA hx)
  have hw' (t : ℝ) : HasDerivAt (fun s : ℝ => w (s * x))
      ((x : ℂ) • A (t • (x : ℂ)) (w (t * x))) t := by
    simpa [Complex.real_smul, Complex.ofReal_mul, Complex.coe_smul, Function.comp_def] using!
      (hw (t * x)).scomp t ((hasDerivAt_id t).mul_const x)
  have he := linear_unique_Icc hc (c := 0) (by simp)
    (continuousOn_ray hY hx) (fun t _ => (hw' t).continuousAt.continuousWithinAt)
    (hd (x : ℂ) hx) (fun t _ => (hw' t).hasDerivWithinAt)
    (by simpa using h0.trans hw0.symm) (show (1 : ℝ) ∈ Icc 0 1 by simp)
  simpa using he

lemma radial_integral_eq {A : ℂ → Mat} {Y : ℂ → Vec} {b : Vec}
    (he : ∀ z ∈ ClosedUp,
      Y z = b + ∫ t in (0 : ℝ)..1, z • A (t • z) (Y (t • z)))
    {z : ℂ} (hz : z ∈ ClosedUp) {s : ℝ} (hs : 0 ≤ s) :
    Y (s • z) = b + ∫ t in (0 : ℝ)..s, z • A (t • z) (Y (t • z)) := by
  rw [he _ (ray_mem_closedUp hz hs)]
  congr 1
  calc
    (∫ t in (0 : ℝ)..1, (s • z) • A (t • (s • z)) (Y (t • (s • z)))) =
        ∫ t in (0 : ℝ)..1, s • (z • A ((t * s) • z) (Y ((t * s) • z))) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [smul_smul, smul_assoc]
    _ = s • ∫ t in (0 : ℝ)..1, z • A ((t * s) • z) (Y ((t * s) • z)) :=
      intervalIntegral.integral_smul _ _
    _ = ∫ t in (0 : ℝ)..s, z • A (t • z) (Y (t • z)) := by
      simpa using intervalIntegral.smul_integral_comp_mul_right
        (fun t : ℝ => z • A (t • z) (Y (t • z))) (a := 0) (b := 1) s

lemma radial_deriv_of_integral_eq {A : ℂ → Mat} {Y : ℂ → Vec} {b : Vec}
    (hA : ContinuousOn A ClosedUp) (hY : ContinuousOn Y ClosedUp)
    (he : ∀ z ∈ ClosedUp,
      Y z = b + ∫ t in (0 : ℝ)..1, z • A (t • z) (Y (t • z))) :
    ∀ z ∈ ClosedUp, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => Y (s • z))
        (z • A (t • z) (Y (t • z))) (Icc 0 1) t := by
  intro z hz t ht
  let p : ℝ → ℂ := fun s => max 0 s • z
  have hp : Continuous p := by fun_prop
  have hpm : MapsTo p univ ClosedUp := fun s _ => ray_mem_closedUp hz (le_max_left _ _)
  have ha : Continuous (fun s => A (p s)) := continuousOn_univ.mp
    (hA.comp hp.continuousOn hpm)
  have hy : Continuous (fun s => Y (p s)) := continuousOn_univ.mp
    (hY.comp hp.continuousOn hpm)
  let q : ℝ → Vec := fun s => z • A (p s) (Y (p s))
  have hq : Continuous q := (continuous_const : Continuous (fun _ : ℝ => z)).smul (ha.clm_apply hy)
  have hi : HasDerivAt (fun s => b + ∫ u in (0 : ℝ)..s, q u) (q t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      hq.stronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt).const_add b
  have heq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Y (s • z) = b + ∫ u in (0 : ℝ)..s, q u := by
    rw [radial_integral_eq he hz hs.1]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs.1] at hu
    simp [q, p, max_eq_right hu.1]
  have hd := hi.hasDerivWithinAt.congr_of_mem heq ht
  simpa [q, p, max_eq_right ht.1] using hd

lemma solution_of_integral_eq {A : ℂ → Mat} {Y : ℂ → Vec} {b : Vec}
    (hA : ContinuousOn A ClosedUp) (hY : ContinuousOn Y ClosedUp) (hb : b ≠ 0)
    (he : ∀ z ∈ ClosedUp,
      Y z = b + ∫ t in (0 : ℝ)..1, z • A (t • z) (Y (t • z)))
    (hd : ∀ z ∈ Up, HasDerivAt Y (A z (Y z)) z) :
    ContinuousOn Y ClosedUp ∧ (∀ z ∈ ClosedUp, Y z ≠ 0) ∧
      (∀ z ∈ Up, HasDerivAt Y (A z (Y z)) z) ∧
      ∀ w : ℝ → Vec, w 0 = b → (∀ t : ℝ, HasDerivAt w (A t (w t)) t) →
        ∀ t : ℝ, Y t = w t := by
  have h0 : Y 0 = b := by simpa using he 0 (by simp [ClosedUp])
  have hr := radial_deriv_of_integral_eq hA hY he
  exact ⟨hY, ray_ne_zero hA hY (h0 ▸ hb) hr, hd,
    fun _ hw0 hw => ray_boundary_eq hA hY h0 hr hw0 hw⟩

end Flow

-- 沿实轴分割矩形并应用 Morera 定理。
namespace Mora

theorem mor : ∀ v : ℂ → ℂ, Continuous v → DifferentiableOn ℂ v Up →
    DifferentiableOn ℂ v Down → Differentiable ℂ v := by
  intro v hv hu hd
  have rect (a b t : ℝ) :
      (∫ x : ℝ in a..b, v x) - (∫ x : ℝ in a..b, v (x + t * I)) +
        I • (∫ y : ℝ in 0..t, v (b + y * I)) -
        I • (∫ y : ℝ in 0..t, v (a + y * I)) = 0 := by
    have hdiff : DifferentiableOn ℂ v
        (Ioo (min a b) (max a b) ×ℂ Ioo (min 0 t) (max 0 t)) := by
      rcases le_total 0 t with ht | ht
      · apply hu.mono
        intro z hz
        exact lt_of_le_of_lt (by simpa [min_eq_left ht]) hz.2.1
      · apply hd.mono
        intro z hz
        exact lt_of_lt_of_le hz.2.2 (by simp [max_eq_left ht])
    simpa using
      integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
        v (⟨a, 0⟩ : ℂ) (⟨b, t⟩ : ℂ) hv.continuousOn hdiff
  have hc : IsConservativeOn v univ := by
    intro z w _
    rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
    have hz := rect z.re w.re z.im
    have hw := rect z.re w.re w.im
    have hi (a s t : ℝ) :
        IntervalIntegrable (fun y : ℝ => v (a + y * I)) volume s t := by
      apply Continuous.intervalIntegrable
      exact hv.comp (by fun_prop)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi w.re 0 z.im) (hi w.re z.im w.im),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hi z.re 0 z.im) (hi z.re z.im w.im)] at hw
    simp only [smul_add] at hw
    linear_combination hw - hz
  exact differentiableOn_univ.mp
    ((isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_univ).mp
      ⟨hc, hv.continuousOn⟩)

end Mora

-- 线性系统的两个分量取为 v 和 v′ + Uv。
namespace Glue

private lemma up_open : IsOpen Up := isOpen_lt continuous_const Complex.continuous_im
private lemma down_open : IsOpen Down := isOpen_lt Complex.continuous_im continuous_const

private def mat (U : ℂ → ℂ) (k z : ℂ) : Mat :=
  (-U z) • ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod 0) +
    (ContinuousLinearMap.snd ℂ ℂ ℂ).prod 0 +
    (k - 4 * U z ^ 2 - z * U z) • ((0 : Vec →L[ℂ] ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)) +
    (3 * U z + z / 2) • ((0 : Vec →L[ℂ] ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ))

private lemma mat_apply (U : ℂ → ℂ) (k z : ℂ) (a b : ℂ) :
    mat U k z (a,b) = (b - U z * a,
      (3 * U z + z / 2) * b + (k - 4 * U z ^ 2 - z * U z) * a) := by
  ext <;> simp [mat] <;> ring

theorem entire
    (mor : ∀ v : ℂ → ℂ, Continuous v → DifferentiableOn ℂ v Up →
      DifferentiableOn ℂ v Down → Differentiable ℂ v)
    (hs : SolveLinear) (f g : ℝ → ℂ) (c : ℂ) (P Q U V : ℂ → ℂ)
    (h : IsSimilaritySolution f g c) (sp : Splits f g P Q U V) :
    ∃ v : ℂ → ℂ, SimpleV v ∧ RatioEq v P (I*c/4) ∧ LowerSmall v ∧
      ∀ z ∈ ClosedDown, v z = Complex.exp (Q z) := by
  classical
  rcases sp with ⟨_, hsmall, hPc, hUc, hQc, hVc, hP, hQ, hQr, hUr, hVr⟩
  have hPd : DifferentiableOn ℂ P Up := fun z hz => (hP z hz).differentiableAt.differentiableWithinAt
  have hUd : DifferentiableOn ℂ U Up := by
    apply (hPd.deriv up_open).congr
    intro z hz
    exact (hP z hz).deriv.symm
  have hsum (t : ℝ) : U t + V t = -g t / 2 := by rw [hUr, hVr]; ring
  let k : ℂ := I*c/4
  let w : ℝ → Vec := fun t => (Complex.exp (Q t), (U t + V t) * Complex.exp (Q t))
  have hw (t : ℝ) : HasDerivAt w (mat U k t (w t)) t := by
    have he := (hQr t).cexp
    have hd : HasDerivAt (fun t : ℝ => U t + V t) (-deriv g t / 2) t := by
      convert! (h.2.2.1 t).hasDerivAt.neg.mul_const (2 : ℂ)⁻¹ using 1 <;>
        simp [hsum, div_eq_mul_inv]
    have hh := he.prodMk (hd.mul he)
    convert! hh using 1
    dsimp [w]
    rw [mat_apply]
    apply Prod.ext
    · simp only [Prod.fst]; ring
    · simp only [Prod.snd]
      have heq := h.2.2.2 t
      rw [hUr, hVr]
      dsimp [k]
      linear_combination (norm := ring_nf) -(Complex.exp (Q t) * I / 4) * heq
      simp [Complex.I_sq]
  have hAc : ContinuousOn (mat U k) ClosedUp := by
    unfold mat
    fun_prop
  have hAd : DifferentiableOn ℂ (mat U k) Up := by
    unfold mat
    fun_prop
  have hw0 : w 0 ≠ 0 := by
    intro e
    have := congrArg Prod.fst e
    exact Complex.exp_ne_zero _ this
  obtain ⟨Y, hYc, hYn, hYd, hYb⟩ := hs (mat U k) hAc hAd (w 0) hw0
  have hb (t : ℝ) : Y t = w t := hYb w rfl hw t
  let v : ℂ → ℂ := fun z => if 0 ≤ z.im then (Y z).1 else Complex.exp (Q z)
  have hreal (z : ℂ) (hz : z.im = 0) : (Y z).1 = Complex.exp (Q z) := by
    have ez : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hz]
    rw [← ez, hb]
  have hvlow (z : ℂ) (hz : z ∈ ClosedDown) : v z = Complex.exp (Q z) := by
    dsimp [v]
    split_ifs with hh
    · exact hreal z (le_antisymm hz hh)
    · rfl
  have hvup (z : ℂ) (hz : z ∈ Up) :
      v =ᶠ[𝓝 z] fun z => (Y z).1 := by
    filter_upwards [up_open.mem_nhds hz] with a ha
    exact if_pos (le_of_lt ha)
  have hvdown (z : ℂ) (hz : z ∈ Down) :
      v =ᶠ[𝓝 z] fun z => Complex.exp (Q z) := by
    filter_upwards [down_open.mem_nhds hz] with a ha
    exact if_neg (not_le.mpr ha)
  have hvc : Continuous v := by
    apply continuous_if
    · intro z hz
      have hcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
      have hn : ¬ 0 < z.im := by
        intro hp
        exact hz.2 (mem_interior_iff_mem_nhds.mpr
          (Filter.mem_of_superset (up_open.mem_nhds hp) fun a (ha : 0 < a.im) => (show a ∈ {x : ℂ | 0 ≤ x.im} from le_of_lt ha)))
      exact hreal z (le_antisymm (le_of_not_gt hn) (by have hh := hz.1; rw [hcl.closure_eq] at hh; exact hh))
    · exact hYc.fst.mono (by rw [(isClosed_le continuous_const Complex.continuous_im).closure_eq]; exact Subset.rfl)
    · apply (Complex.continuous_exp.comp_continuousOn hQc).mono
      apply closure_minimal
      · intro z hz; exact le_of_lt (not_le.mp hz)
      · exact isClosed_le Complex.continuous_im continuous_const
  have hvdUp (z : ℂ) (hz : z ∈ Up) :
      HasDerivAt v ((Y z).2 - U z * (Y z).1) z := by
    have hh := (hYd z hz).hasFDerivAt.fst.hasDerivAt
    have hh' : HasDerivAt (fun a => (Y a).1) ((Y z).2 - U z * (Y z).1) z := by
      convert! hh using 1 <;> simp [mat] <;> ring
    exact hh'.congr_of_eventuallyEq (hvup z hz)
  have hvd : Differentiable ℂ v := mor v hvc
    (fun z hz => (hvdUp z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (((hQ z hz).cexp).congr_of_eventuallyEq (hvdown z hz)).differentiableAt.differentiableWithinAt)
  have hsimple : SimpleV v := by
    refine ⟨hvd, ?_⟩
    intro z hz
    have hu : z ∈ Up := by
      by_contra hn
      have hl : z ∈ ClosedDown := (show z.im ≤ 0 from le_of_not_gt hn)
      exact Complex.exp_ne_zero (Q z) ((hvlow z hl).symm.trans hz)
    refine ⟨hu, ?_⟩
    have hfirst : (Y z).1 = 0 := (hvup z hu).eq_of_nhds.symm.trans hz
    rw [(hvdUp z hu).deriv, hfirst, mul_zero, sub_zero]
    intro hsecond
    apply hYn z (show 0 ≤ z.im from le_of_lt hu)
    exact Prod.ext hfirst hsecond
  have hratio : RatioEq v P k := by
    refine ⟨hPd, ?_⟩
    intro z hz
    let r : ℂ → ℂ := fun z => v z * Complex.exp (-P z)
    let d : ℂ → ℂ := fun z => ((Y z).2 - 2 * U z * (Y z).1) * Complex.exp (-P z)
    have hd (a : ℂ) (ha : a ∈ Up) : HasDerivAt r (d a) a := by
      have hp := (hP a ha).neg.cexp
      have hh := (hvdUp a ha).mul hp
      have hv : v a = (Y a).1 := (hvup a ha).eq_of_nhds
      convert! hh using 1
      dsimp [d]; rw [hv]; ring
    have heq : deriv r =ᶠ[𝓝 z] d := by
      filter_upwards [up_open.mem_nhds hz] with a ha
      exact (hd a ha).deriv
    have hy1 : HasDerivAt (fun a => (Y a).1) ((Y z).2 - U z * (Y z).1) z := by
      convert! (hYd z hz).hasFDerivAt.fst.hasDerivAt using 1 <;> simp [mat] <;> ring
    have hy2 : HasDerivAt (fun a => (Y a).2)
        ((3 * U z + z / 2) * (Y z).2 + (k - 4 * U z ^ 2 - z * U z) * (Y z).1) z := by
      convert! (hYd z hz).hasFDerivAt.snd.hasDerivAt using 1 <;> simp [mat] <;> ring
    have hu := hUd.hasDerivAt (up_open.mem_nhds hz)
    have hd' := (hy2.sub (((hu.const_mul 2).mul hy1))).mul (hP z hz).neg.cexp
    have hderivP : deriv (deriv P) z = deriv U z := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [up_open.mem_nhds hz] with a ha
      exact (hP a ha).deriv
    change deriv (deriv r) z = z / 2 * deriv r z + (k - 2 * deriv (deriv P) z) * r z
    have hdd := hd'.deriv
    change deriv d z = _ at hdd
    rw [heq.deriv_eq, hdd, (hd z hz).deriv, hderivP]
    dsimp [d, r]
    rw [(hvup z hz).eq_of_nhds]
    ring
  refine ⟨v, hsimple, hratio, ?_, hvlow⟩
  intro ε hε
  filter_upwards [hsmall ε hε] with R hR
  intro z hz hzi
  rw [hvlow z (show z.im ≤ 0 from le_of_lt hzi)]
  exact hR z hz hzi

end Glue

-- 沿竖线估计 v exp(-P) 及其导数。
namespace Lift

private lemma up_open : IsOpen Up := isOpen_lt continuous_const Complex.continuous_im

private def line (x s : ℝ) : ℂ := (x : ℂ) + s * I

private lemma line_im (x s : ℝ) : (line x s).im = s := by simp [line]

private lemma line_deriv {f : ℂ → ℂ} {x s : ℝ}
    (h : DifferentiableAt ℂ f (line x s)) :
    HasDerivAt (fun u : ℝ => f (line x u)) (deriv f (line x s) * I) s := by
  simpa [line] using (h.hasDerivAt.comp (s : ℂ)
    ((hasDerivAt_const (s : ℂ) (x : ℂ)).add ((hasDerivAt_id (s : ℂ)).mul_const I))).comp_ofReal

private lemma ns_deriv {f : ℝ → ℂ} {a : ℝ} {b : ℂ} (h : HasDerivAt f b a) :
    HasDerivAt (fun u => Complex.normSq (f u))
      (2 * ((f a).re * b.re + (f a).im * b.im)) a := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt a h
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt a h
  convert! (hr.pow 2).add (hi.pow 2) using 1
  · ext u; simp [Complex.normSq_apply, pow_two]
  · simp; ring

private lemma energy_algebra (a b q : ℂ) (x s : ℝ) (hs : 0 ≤ s) :
    2 * (a.re * (b * I).re + a.im * (b * I).im) +
      2 * (b.re * (((line x s) / 2 * b + q * a) * I).re +
        b.im * (((line x s) / 2 * b + q * a) * I).im) ≤
      (1 + ‖q‖) * (Complex.normSq a + Complex.normSq b) := by
  have h₁ := Complex.re_le_norm (star a * (b * I))
  have h₂ := Complex.re_le_norm (star b * ((q * a) * I))
  simp only [norm_mul, norm_star, Complex.norm_I, mul_one] at h₁ h₂
  have hab : 2 * ‖a‖ * ‖b‖ ≤ Complex.normSq a + Complex.normSq b := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hqab := mul_le_mul_of_nonneg_left hab (norm_nonneg q)
  have hn := mul_nonneg hs (Complex.normSq_nonneg b)
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im] at h₁ h₂
  simp [line, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im] at *
  nlinarith

private lemma energy_bound {r : ℂ → ℂ} {q : ℂ → ℂ} {x t y K : ℝ}
    (hr : DifferentiableOn ℂ r Up)
    (he : ∀ z ∈ Up, deriv (deriv r) z = z / 2 * deriv r z + q z * r z)
    (ht : 0 < t) (hty : t ≤ y)
    (hq : ∀ s ∈ Icc t y, ‖q (line x s)‖ ≤ K) :
    Complex.normSq (r (line x y)) + Complex.normSq (deriv r (line x y)) ≤
      (Complex.normSq (r (line x t)) + Complex.normSq (deriv r (line x t))) *
        Real.exp ((1 + K) * (y - t)) := by
  let E := fun s => Complex.normSq (r (line x s)) + Complex.normSq (deriv r (line x s))
  let D := fun s =>
    2 * ((r (line x s)).re * (deriv r (line x s) * I).re +
      (r (line x s)).im * (deriv r (line x s) * I).im) +
    2 * ((deriv r (line x s)).re * ((line x s / 2 * deriv r (line x s) + q (line x s) * r (line x s)) * I).re +
      (deriv r (line x s)).im * ((line x s / 2 * deriv r (line x s) + q (line x s) * r (line x s)) * I).im)
  have hd : ∀ s ∈ Icc t y, HasDerivAt E (D s) s := by
    intro s hs
    have hu : line x s ∈ Up := by change 0 < (line x s).im; rw [line_im]; linarith [hs.1]
    have h₁ := ns_deriv (line_deriv (hr.differentiableAt (up_open.mem_nhds hu)))
    have h₂ := ns_deriv (line_deriv ((hr.deriv up_open).differentiableAt (up_open.mem_nhds hu)))
    simpa only [E, D, he _ hu] using! h₁.add h₂
  have hb : ∀ s ∈ Ico t y, D s ≤ (1 + K) * E s + 0 := by
    intro s hs
    have hs' : s ∈ Icc t y := ⟨hs.1, hs.2.le⟩
    have h := energy_algebra (r (line x s)) (deriv r (line x s)) (q (line x s)) x s (by linarith [hs.1])
    exact (h.trans (mul_le_mul_of_nonneg_right (by linarith [hq s hs'])
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))).trans_eq (add_zero _).symm
  have h := le_gronwallBound_of_liminf_deriv_right_le
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs u hu => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt.liminf_right_slope_le hu)
    (le_refl (E t)) hb y ⟨hty, le_rfl⟩
  simpa [E, gronwallBound_ε0] using h

private lemma ball_geometry {x s R t : ℝ} (hx : |x| ≤ R) (ht : 0 < t)
    (hts : t ≤ s) (hsR : s ≤ R) {z : ℂ}
    (hz : z ∈ closedBall (line x s) (t / 2)) : ‖z‖ ≤ 3 * R ∧ t / 2 ≤ z.im := by
  have hd : ‖z - line x s‖ ≤ t / 2 := mem_closedBall_iff_norm.mp hz
  have hi := Complex.abs_im_le_norm (z - line x s)
  have hc : ‖line x s‖ ≤ 2 * R := by
    calc
      ‖line x s‖ ≤ ‖(x : ℂ)‖ + ‖(s : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + s := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le ht hts)]
      _ ≤ 2 * R := by linarith
  have hn := norm_add_le (z - line x s) (line x s)
  rw [sub_add_cancel] at hn
  simp only [Complex.sub_im, line_im] at hi
  exact ⟨by linarith, by have := (abs_le.mp (hi.trans hd)).1; linarith⟩

private lemma ball_up {x s t : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    closedBall (line x s) (t / 2) ⊆ Up := by
  intro z hz
  have hd := mem_closedBall_iff_norm.mp hz
  have hi := (abs_le.mp ((Complex.abs_im_le_norm (z - line x s)).trans hd)).1
  change 0 < z.im
  simp only [Complex.sub_im, line_im] at hi
  linarith

private lemma local_P {P : ℂ → ℂ} {δ R x s t : ℝ}
    (hδ : 0 ≤ δ) (hx : |x| ≤ R) (ht : 0 < t) (hts : t ≤ s) (hsR : s ≤ R)
    (hp : ∀ z : ℂ, ‖z‖ ≤ 3 * R → 0 < z.im → ‖P z‖ ≤ δ * (3 * R)^3 / z.im)
    {z : ℂ} (hz : z ∈ closedBall (line x s) (t / 2)) :
    ‖P z‖ ≤ 54 * δ * R^3 / t := by
  obtain ⟨hn, hi⟩ := ball_geometry hx ht hts hsR hz
  have hpz := hp z hn (by linarith)
  have hR : 0 < R := lt_of_lt_of_le (lt_of_lt_of_le ht hts) hsR
  calc
    ‖P z‖ ≤ δ * (3 * R)^3 / z.im := hpz
    _ ≤ δ * (3 * R)^3 / (t / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hi
    _ = 54 * δ * R^3 / t := by ring

private lemma second_P {P : ℂ → ℂ} {R x s t : ℝ}
    (hd : DifferentiableOn ℂ P Up) (hx : |x| ≤ R) (ht : 0 < t)
    (hts : t ≤ s) (hsR : s ≤ R)
    (hp : ∀ z : ℂ, ‖z‖ ≤ 3 * R → 0 < z.im → ‖P z‖ ≤ (3 * R)^3 / z.im) :
    ‖deriv (deriv P) (line x s)‖ ≤ 432 * (R/t)^3 := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
    (by positivity : 0 < t / 2) (hd.diffContOnCl_ball (ball_up ht hts))
    (fun z hz => local_P (P := P) (δ := 1) zero_le_one hx ht hts hsR
      (by simpa using hp) (sphere_subset_closedBall hz))
  have heq : (2 : ℝ) * (54 * 1 * R^3 / t) / (t / 2)^2 = 432 * (R/t)^3 := by
    field_simp
    ring
  calc
    _ ≤ (2 : ℝ) * (54 * 1 * R^3 / t) / (t / 2)^2 := by
      simpa [iteratedDeriv_succ, Nat.factorial] using h
    _ = _ := heq

private lemma ratio_arith {R t : ℝ} (hR : 1 ≤ R) (ht : 0 < t) (htR : t ≤ R) :
    1 ≤ R / t ∧ t⁻¹ ≤ R / t ∧ (R/t)^3 ≤ (R/t)^4 ∧ (R/t)^2 ≤ (R/t)^4 := by
  have hu : 1 ≤ R/t := (le_div_iff₀ ht).2 (by simpa using htR)
  have hi : t⁻¹ ≤ R/t := by rw [← one_div]; exact div_le_div_of_nonneg_right hR ht.le
  have hu0 : 0 ≤ R/t := by positivity
  have h2 : 1 ≤ (R/t)^2 := one_le_pow₀ hu
  have h3 : (R/t)^3 ≤ (R/t)^4 := by nlinarith [mul_nonneg (pow_nonneg hu0 3) (sub_nonneg.mpr hu)]
  have h4 : (R/t)^2 ≤ (R/t)^4 := by nlinarith [sq_nonneg ((R/t)^2 - 1)]
  exact ⟨hu, hi, h3, h4⟩

private lemma initial_energy {r : ℂ → ℂ} {x R t N : ℝ}
    (hr : DifferentiableOn ℂ r Up) (hR : 1 ≤ R) (ht : 0 < t) (htR : t ≤ R)
    (hb : ∀ z ∈ closedBall (line x t) (t/2), ‖r z‖ ≤ Real.exp N) :
    Complex.normSq (r (line x t)) + Complex.normSq (deriv r (line x t)) ≤
      Real.exp (2*N + 5*(R/t)^4) := by
  have h₀ := hb (line x t) (mem_closedBall_self (by positivity))
  have h₁ := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by positivity : 0 < t/2) (hr.diffContOnCl_ball (ball_up ht le_rfl))
    (fun z hz => hb z (sphere_subset_closedBall hz))
  obtain ⟨hu, hi, h3, h4⟩ := ratio_arith hR ht htR
  have hsq : (t⁻¹)^2 ≤ (R/t)^2 := (sq_le_sq₀ (by positivity) (by positivity)).2 hi
  have hpref : 1 + 4/t^2 ≤ Real.exp (5*(R/t)^4) := by
    have h := Real.add_one_le_exp (5*(R/t)^4)
    have h40 : 0 ≤ (R/t)^4 := by positivity
    have heq : 4/t^2 = 4*(t⁻¹)^2 := by simp [div_eq_mul_inv]
    rw [heq]
    nlinarith
  have h₀sq := (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).2 h₀
  have h₁sq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h₁
  have hE : Complex.normSq (r (line x t)) + Complex.normSq (deriv r (line x t)) ≤
      (Real.exp N)^2 * (1 + 4/t^2) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    calc
      ‖r (line x t)‖^2 + ‖deriv r (line x t)‖^2 ≤ (Real.exp N)^2 + (Real.exp N / (t/2))^2 := add_le_add h₀sq h₁sq
      _ = _ := by field_simp; ring
  calc
    _ ≤ (Real.exp N)^2 * (1 + 4/t^2) := hE
    _ ≤ (Real.exp N)^2 * Real.exp (5*(R/t)^4) := mul_le_mul_of_nonneg_left hpref (sq_nonneg _)
    _ = _ := by rw [show 2*N = N+N by ring, Real.exp_add, Real.exp_add]; ring

private lemma propagation {r q : ℂ → ℂ} {x R t y N K : ℝ}
    (hr : DifferentiableOn ℂ r Up)
    (he : ∀ z ∈ Up, deriv (deriv r) z = z/2 * deriv r z + q z * r z)
    (hR : 1 ≤ R) (ht : 0 < t) (hty : t ≤ y) (hyR : y ≤ R) (hK : 0 ≤ K)
    (hb : ∀ z ∈ closedBall (line x t) (t/2), ‖r z‖ ≤ Real.exp N)
    (hq : ∀ s ∈ Icc t y, ‖q (line x s)‖ ≤ K) :
    ‖r (line x y)‖ ≤ Real.exp (N + 5*(R/t)^4 + (1+K)*R) := by
  have hE := energy_bound hr he ht hty hq
  have h₀ := initial_energy hr hR ht (hty.trans hyR) hb
  have h₁ := hE.trans (mul_le_mul_of_nonneg_right h₀ (Real.exp_nonneg _))
  rw [← Real.exp_add] at h₁
  have ha : 2*N + 5*(R/t)^4 + (1+K)*(y-t) ≤
      2*(N + 5*(R/t)^4 + (1+K)*R) := by
    have := mul_le_mul_of_nonneg_left (show y-t ≤ R by linarith) (show 0 ≤ 1+K by linarith)
    have := mul_nonneg (show 0 ≤ 1+K by linarith) (show 0 ≤ R by linarith)
    nlinarith [pow_nonneg (show 0 ≤ R/t by positivity) 4]
  have h₂ := h₁.trans (Real.exp_le_exp.mpr ha)
  rw [show 2*(N + 5*(R/t)^4 + (1+K)*R) =
    (N + 5*(R/t)^4 + (1+K)*R) + (N + 5*(R/t)^4 + (1+K)*R) by ring, Real.exp_add,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h₂
  nlinarith [Real.exp_pos (N + 5*(R/t)^4 + (1+K)*R), sq_nonneg ‖deriv r (line x y)‖,
    norm_nonneg (r (line x y))]

private lemma absorb {ε R t c : ℝ} (hε : 0 < ε) (hR : 1 ≤ R)
    (hc : 0 ≤ c) (hbig : 2*(870+c)/ε ≤ R) (ht : 0 < t) (htR : t ≤ R) :
    2*(54*(ε/216)*R^3/t) + 5*(R/t)^4 + (1+c+864*(R/t)^3)*R ≤
      ε*R^2*(R/t)^4 := by
  obtain ⟨hu, hi, h3, h4⟩ := ratio_arith hR ht htR
  have hu0 : 0 ≤ R/t := by positivity
  have hu4 : R/t ≤ (R/t)^4 := by
    have h2 : R/t ≤ (R/t)^2 := by nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu)]
    exact h2.trans h4
  have h14 : 1 ≤ (R/t)^4 := one_le_pow₀ hu
  have hR0 : 0 ≤ R := by linarith
  have h5 := mul_le_mul_of_nonneg_right hR (show 0 ≤ 5*(R/t)^4 by positivity)
  have hb := mul_le_mul_of_nonneg_left h14 (show 0 ≤ (1+c)*R by positivity)
  have h3' := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 864*R by positivity)
  have hbig' : 870+c ≤ ε/2*R := by have := (div_le_iff₀ hε).mp hbig; nlinarith
  have hlarge := mul_le_mul_of_nonneg_right hbig' (show 0 ≤ R*(R/t)^4 by positivity)
  have hsmall := mul_le_mul_of_nonneg_left hu4 (show 0 ≤ ε/2*R^2 by positivity)
  have heq : 2*(54*(ε/216)*R^3/t) = ε/2*R^2*(R/t) := by ring
  rw [heq]
  nlinarith

theorem vertical (v P : ℂ → ℂ) (k : ℂ) (hv : SimpleV v) (he : RatioEq v P k)
    (hp : UpperSmall P) : LiftBound v := by
  intro ε hε
  have hscale : Tendsto (fun R : ℝ => 3*R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ) < 3)).2 tendsto_id
  filter_upwards [hscale.eventually (hp 1 zero_lt_one),
    hscale.eventually (hp (ε/216) (by positivity)),
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2*(870+‖k‖)/ε)] with R hP1 hPε hR hbig
  intro x y t M hx ht hty hyR hM hvb
  let r : ℂ → ℂ := fun z => v z * Complex.exp (-P z)
  let q : ℂ → ℂ := fun z => k - 2*deriv (deriv P) z
  let A : ℝ := 54*(ε/216)*R^3/t
  let K : ℝ := ‖k‖ + 864*(R/t)^3
  have htR := hty.trans hyR
  have hr : DifferentiableOn ℂ r Up :=
    hv.1.differentiableOn.mul (Complex.differentiable_exp.comp_differentiableOn he.1.neg)
  have hA : ∀ s, t ≤ s → s ≤ R → ∀ z ∈ closedBall (line x s) (t/2), ‖P z‖ ≤ A := by
    intro s hts hsR z hz
    exact local_P (by positivity) hx ht hts hsR hPε hz
  have hb : ∀ z ∈ closedBall (line x t) (t/2), ‖r z‖ ≤ Real.exp (M+A) := by
    intro z hz
    have hPe : ‖Complex.exp (-P z)‖ ≤ Real.exp A :=
      (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by simpa using hA t le_rfl htR z hz))
    calc
      ‖r z‖ = ‖v z‖ * ‖Complex.exp (-P z)‖ := norm_mul _ _
      _ ≤ Real.exp M * Real.exp A := mul_le_mul (hvb z hz) hPe (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (M+A) := (Real.exp_add _ _).symm
  have hq : ∀ s ∈ Icc t y, ‖q (line x s)‖ ≤ K := by
    intro s hs
    have hP := second_P he.1 hx ht hs.1 (hs.2.trans hyR) (by simpa using hP1)
    calc
      ‖q (line x s)‖ ≤ ‖k‖ + ‖(2:ℂ)*deriv (deriv P) (line x s)‖ := norm_sub_le _ _
      _ = ‖k‖ + 2*‖deriv (deriv P) (line x s)‖ := by simp
      _ ≤ K := by dsimp [K]; linarith
  have hprop := propagation hr (fun z hz => he.2 z hz) hR ht hty hyR
    (show 0 ≤ K by dsimp [K]; positivity) hb hq
  have hPy := hA y hty hyR (line x y) (mem_closedBall_self (by positivity))
  have hv_eq : v (line x y) = r (line x y) * Complex.exp (P (line x y)) := by
    dsimp [r]
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  calc
    ‖v ((x : ℂ) + y*I)‖ = ‖r (line x y)‖ * ‖Complex.exp (P (line x y))‖ := by
      change ‖v (line x y)‖ = _
      rw [hv_eq, norm_mul]
    _ ≤ Real.exp (M+A + 5*(R/t)^4 + (1+K)*R) * Real.exp A :=
      mul_le_mul hprop ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hPy))
        (norm_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (M + (2*A + 5*(R/t)^4 + (1+K)*R)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (M + ε*R^2*(R/t)^4) := by
      apply Real.exp_le_exp.mpr
      have ha := absorb hε hR (norm_nonneg k) hbig ht htR
      dsimp [A, K]
      linarith

end Lift

-- 用三圆定理将下半平面的增长界传递到靠近实轴的区域。
namespace Maxi

def ell (v : ℂ → ℂ) (z : ℂ) : ℝ := Real.log (max 1 ‖v z‖)

lemma ell_nonneg (v : ℂ → ℂ) (z : ℂ) : 0 ≤ ell v z :=
  Real.log_nonneg (le_max_left _ _)

lemma ell_le {v : ℂ → ℂ} {z : ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : ‖v z‖ ≤ Real.exp a) : ell v z ≤ a := by
  apply (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).2
  exact max_le (Real.one_le_exp_iff.mpr ha) h

lemma norm_le_ell (v : ℂ → ℂ) (z : ℂ) : ‖v z‖ ≤ Real.exp (ell v z) := by
  rw [ell, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact le_max_right _ _

lemma three (v : ℂ → ℂ) (hv : Differentiable ℂ v) (c : ℂ)
    (t A B : ℝ) (ht : 0 < t) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ z ∈ closedBall c t, ‖v z‖ ≤ Real.exp A)
    (hb : ∀ z ∈ closedBall c (8*t), ‖v z‖ ≤ Real.exp B) :
    ∀ z ∈ closedBall c (5*t), ‖v z‖ ≤ Real.exp (A + 7/8*B) := by
  intro z hz
  have hz' : ‖z-c‖ ≤ 5*t := by simpa [mem_closedBall, dist_eq_norm] using hz
  by_cases hi : ‖z-c‖ ≤ t
  · exact (ha z (by simpa [mem_closedBall, dist_eq_norm] using hi)).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hzt : 0 < ‖z-c‖ / t := div_pos (lt_trans ht (lt_of_not_ge hi)) ht
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  let w := Complex.log ((z-c)/(t : ℂ))
  have hw : w.re = Real.log (‖z-c‖ / t) := by
    simp [w, Complex.log_re, Complex.norm_real, abs_of_pos ht]
  have he : c + (t : ℂ) * Complex.exp w = z := by
    rw [show Complex.exp w = (z-c)/(t : ℂ) from Complex.exp_log (by
      apply div_ne_zero _ htC
      exact sub_ne_zero.mpr (by intro h; simp [h] at hi; linarith))]
    field_simp
    ring
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hw0 : 0 ≤ w.re := by
    rw [hw]
    exact Real.log_nonneg ((le_div_iff₀ ht).2 (by linarith))
  have hw5 : w.re ≤ Real.log 5 := by
    rw [hw]
    exact Real.log_le_log hzt ((div_le_iff₀ ht).2 hz')
  have hlogs : Real.log 5 ≤ (7/8:ℝ) * Real.log 8 := by
    have h := Real.log_le_log (show (0:ℝ) < 5^8 by norm_num)
      (show (5:ℝ)^8 ≤ 8^7 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith
  have hw8 : w.re ≤ Real.log 8 := by linarith
  let f : ℂ → ℂ := fun u => v (c + (t : ℂ) * Complex.exp u)
  have hf : Differentiable ℂ f := by
    apply hv.comp
    fun_prop
  have hdist (u : ℂ) : dist (c + (t : ℂ)*Complex.exp u) c = t*Real.exp u.re := by
    simp [dist_eq_norm, Complex.norm_exp, abs_of_pos ht]
  have H := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := f) hl8 (show w ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.log 8)
      from ⟨hw0, hw8⟩) hf.diffContOnCl
    (show BddAbove ((norm ∘ f) '' Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.log 8)) from by
      refine ⟨Real.exp B, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      apply hb
      rw [mem_closedBall, hdist]
      have hu' : u.re ≤ Real.log 8 := hu.2
      have := Real.exp_le_exp.mpr hu'
      rw [Real.exp_log (by norm_num : (0:ℝ)<8)] at this
      nlinarith)
    (a := Real.exp A) (b := Real.exp B)
    (by intro u hu; apply ha; rw [mem_closedBall, hdist];
        have hu' : u.re = 0 := hu; simp [hu'])
    (by intro u hu; apply hb; rw [mem_closedBall, hdist];
        have hu' : u.re = Real.log 8 := hu
        rw [hu', Real.exp_log (by norm_num : (0:ℝ)<8)]; ring_nf; exact le_rfl)
  have hθ0 : 0 ≤ w.re / Real.log 8 := div_nonneg hw0 hl8.le
  have hθ1 : w.re / Real.log 8 ≤ 7/8 := (div_le_iff₀ hl8).2 (hw5.trans hlogs)
  simp only [sub_zero, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    ← Real.exp_add] at H
  change ‖v (c+(t:ℂ)*Complex.exp w)‖ ≤ _ at H
  rw [he] at H
  exact H.trans (Real.exp_le_exp.mpr (by nlinarith))

lemma coord_bound {z c : ℂ} {r : ℝ} (h : ‖z-c‖ ≤ r) :
    |z.re-c.re| ≤ r ∧ |z.im-c.im| ≤ r :=
  ⟨(Complex.abs_re_le_norm (z-c)).trans h, (Complex.abs_im_le_norm (z-c)).trans h⟩

lemma square_norm {R : ℝ} {z : ℂ} (hz : |z.re| ≤ R ∧ |z.im| ≤ R) :
    ‖z‖ ≤ 2*R := by
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [hz.1, hz.2])

lemma square_compact (R : ℝ) : IsCompact {z : ℂ | |z.re| ≤ R ∧ |z.im| ≤ R} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_le (Complex.continuous_re.abs) continuous_const).inter
      (isClosed_le (Complex.continuous_im.abs) continuous_const)
  · apply (Metric.isBounded_iff_subset_closedBall (0:ℂ)).2
    exact ⟨2*R, fun z hz => by simpa using square_norm hz⟩

lemma local_est (v : ℂ → ℂ) (hv : Differentiable ℂ v)
    (R e M x : ℝ) (hR : 0 < R) (he : 0 ≤ e) (hM : 0 ≤ M) (hx : |x| < R)
    (hm : ∀ z : ℂ, |z.re| ≤ R → |z.im| ≤ R →
      (R-|z.re|)^4 * ell v z ≤ M)
    (hl : ∀ z : ℂ, ‖z‖ ≤ 2*R → z.im < 0 →
      ‖v z‖ ≤ Real.exp (e*(2*R)^3/(-z.im))) :
    let d := R-|x|
    let t := d/10000
    ∀ z ∈ closedBall ((x:ℂ)-(3*t:ℝ)*I) (5*t),
      ell v z ≤ e*(2*R)^3/t + (9/10:ℝ)*M/d^4 := by
  dsimp only
  let d := R-|x|
  let t := d/10000
  have hd : 0 < d := sub_pos.mpr hx
  have ht : 0 < t := by dsimp [t]; positivity
  have hdR : d ≤ R := sub_le_self _ (abs_nonneg _)
  have hdt : d = 10000*t := by dsimp [t]; ring
  let c : ℂ := (x:ℂ)-(3*t:ℝ)*I
  have hc : c.re = x ∧ c.im = -3*t := by simp [c]
  have geo (z : ℂ) (hz : z ∈ closedBall c (8*t)) :
      |z.re| ≤ R ∧ |z.im| ≤ R ∧ (999/1000:ℝ)*d ≤ R-|z.re| := by
    have hh := coord_bound (show ‖z-c‖ ≤ 8*t from by simpa [mem_closedBall, dist_eq_norm] using hz)
    rw [hc.1, hc.2] at hh
    have hr : |z.re| ≤ |x|+8*t := by
      have := abs_add_le (z.re-x) x
      rw [sub_add_cancel] at this
      linarith [hh.1]
    have hi : |z.im| ≤ 11*t := by
      have := abs_add_le (z.im-(-3*t)) (-3*t)
      rw [sub_add_cancel, abs_mul, abs_of_pos ht] at this
      norm_num at this
      have hh2 : |z.im+3*t| ≤ 8*t := by
        simpa only [neg_mul, sub_neg_eq_add] using hh.2
      linarith
    have hd' : d = R-|x| := rfl
    exact ⟨by linarith, by linarith, by linarith⟩
  have inner (z : ℂ) (hz : z ∈ closedBall c t) :
      ‖v z‖ ≤ Real.exp (e*(2*R)^3/t) := by
    have hg := geo z ((closedBall_subset_closedBall (by linarith)) hz)
    have hh := (coord_bound (show ‖z-c‖ ≤ t from by simpa [mem_closedBall, dist_eq_norm] using hz)).2
    rw [hc.2] at hh
    have hi : z.im ≤ -2*t := by have := (abs_le.mp hh).2; linarith
    apply (hl z (square_norm ⟨hg.1, hg.2.1⟩) (by linarith)).trans
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left (by positivity) ht (by linarith)
  have outer (z : ℂ) (hz : z ∈ closedBall c (8*t)) :
      ‖v z‖ ≤ Real.exp ((36/35:ℝ)*M/d^4) := by
    have hg := geo z hz
    have hp := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 999/1000*d) hg.2.2 4
    have hp' : (35/36:ℝ)*d^4 ≤ (R-|z.re|)^4 := by
      rw [mul_pow] at hp
      nlinarith [pow_nonneg hd.le 4]
    have hh := hm z hg.1 hg.2.1
    have hez := ell_nonneg v z
    have hh' := mul_le_mul_of_nonneg_right hp' hez
    have hL : ell v z ≤ (36/35:ℝ)*M/d^4 := by
      apply (le_div_iff₀ (pow_pos hd 4)).2
      nlinarith
    exact (norm_le_ell v z).trans (Real.exp_le_exp.mpr hL)
  have H := three v hv c t (e*(2*R)^3/t) ((36/35:ℝ)*M/d^4) ht
    (by positivity) (by positivity) inner outer
  intro z hz
  have hh := ell_le (by positivity) (H z hz)
  convert hh using 1
  dsimp [t, d]
  ring

lemma vertical_dist (x y q : ℝ) :
    dist ((x:ℂ)+(y:ℂ)*I) ((x:ℂ)+(q:ℂ)*I) = |y-q| := by
  rw [dist_eq_norm, show (x:ℂ)+(y:ℂ)*I-((x:ℂ)+(q:ℂ)*I) = ((y-q:ℝ):ℂ)*I by push_cast; ring]
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma finite_est (v : ℂ → ℂ) (hv : Differentiable ℂ v)
    (R e : ℝ) (hR : 0 < R) (he : 0 ≤ e)
    (hl : ∀ z : ℂ, ‖z‖ ≤ 2*R → z.im < 0 →
      ‖v z‖ ≤ Real.exp (e*(2*R)^3/(-z.im)))
    (hb : ∀ x y t M : ℝ, |x| ≤ R → 0 < t → t ≤ y → y ≤ R → 0 ≤ M →
      (∀ z ∈ closedBall ((x:ℂ)+t*I) (t/2), ‖v z‖ ≤ Real.exp M) →
      ‖v ((x:ℂ)+y*I)‖ ≤ Real.exp (M+e*R^2*(R/t)^4)) :
    ∀ z : ℂ, |z.re| ≤ R → |z.im| ≤ R →
      (R-|z.re|)^4*ell v z ≤ 10^18*e*R^6 := by
  have hc : Continuous (ell v) :=
    (continuous_const.max hv.continuous.norm).log
      (fun z => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  obtain ⟨a, ha, hmax⟩ := (square_compact R).exists_isMaxOn
    (show {z : ℂ | |z.re| ≤ R ∧ |z.im| ≤ R}.Nonempty from
      ⟨0, by simpa using hR.le⟩)
    (((continuous_const.sub Complex.continuous_re.abs).pow 4).mul hc).continuousOn
  let d := R-|a.re|
  let M := d^4*ell v a
  have hd0 : 0 ≤ d := sub_nonneg.mpr ha.1
  have hM0 : 0 ≤ M := mul_nonneg (pow_nonneg hd0 _) (ell_nonneg v a)
  have hm : ∀ z : ℂ, |z.re| ≤ R → |z.im| ≤ R →
      (R-|z.re|)^4*ell v z ≤ M := fun z hx hy => hmax ⟨hx, hy⟩
  suffices hM : M ≤ 10^18*e*R^6 from fun z hx hy => (hm z hx hy).trans hM
  by_cases hd : d = 0
  · simp [M, hd]; positivity
  have hd : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd)
  have hdR : d ≤ R := sub_le_self _ (abs_nonneg _)
  let t := d/10000
  let A := e*(2*R)^3/t
  let B := A+(9/10:ℝ)*M/d^4
  let E := e*R^2*(R/t)^4
  have ht : 0 < t := div_pos hd (by norm_num)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hlc := local_est v hv R e M a.re hR he hM0 (by dsimp [d] at hd; linarith) hm hl
  change ∀ z ∈ closedBall ((a.re:ℂ)-(3*t:ℝ)*I) (5*t), ell v z ≤ B at hlc
  have hp : ell v a ≤ B+E := by
    by_cases hy : a.im ≤ -t
    · have hn := hl a (square_norm ha) (by linarith)
      have hh : ell v a ≤ A := ell_le hA (hn.trans (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_left (by positivity) ht (by linarith))))
      exact hh.trans (by
        have hhB : 0 ≤ (9/10:ℝ)*M/d^4 := by positivity
        dsimp [B]; linarith)
    by_cases hy' : t ≤ a.im
    · have hball : ∀ z ∈ closedBall ((a.re:ℂ)+(t:ℂ)*I) (t/2), ‖v z‖ ≤ Real.exp B := by
        intro z hz
        apply (norm_le_ell v z).trans
        apply Real.exp_le_exp.mpr
        apply hlc
        rw [mem_closedBall]
        have hdc : dist ((a.re:ℂ)+(t:ℂ)*I) ((a.re:ℂ)-(3*t:ℝ)*I) = 4*t := by
          have hh := vertical_dist a.re t (-3*t)
          rw [show t-(-3*t) = 4*t by ring, abs_of_pos (show 0 < 4*t by positivity)] at hh
          simpa [sub_eq_add_neg] using hh
        have hh := dist_triangle z ((a.re:ℂ)+(t:ℂ)*I) ((a.re:ℂ)-(3*t:ℝ)*I)
        rw [hdc] at hh
        have hz' : dist z ((a.re:ℂ)+(t:ℂ)*I) ≤ t/2 := hz
        linarith
      have hh := hb a.re a.im t B ha.1 ht hy' ((le_abs_self _).trans ha.2) hB hball
      rw [Complex.re_add_im] at hh
      exact ell_le (add_nonneg hB hE) hh
    · apply (hlc a ?_).trans (le_add_of_nonneg_right hE)
      rw [mem_closedBall]
      have hh : dist a ((a.re:ℂ)-(3*t:ℝ)*I) = |a.im+3*t| := by
        have hh := vertical_dist a.re a.im (-3*t)
        rw [Complex.re_add_im] at hh
        simpa [sub_eq_add_neg] using hh
      rw [hh, abs_le]
      constructor <;> linarith
  have hmul := mul_le_mul_of_nonneg_left hp (pow_nonneg hd.le 4)
  have hBmul : d^4*B = d^4*A+(9/10:ℝ)*M := by
    dsimp [B]; field_simp [hd.ne']
  have hEmul : d^4*E = 10000^4*e*R^6 := by
    dsimp [E, t]; field_simp [hd.ne']
  have hAmul : d^4*A = 80000*e*R^3*d^3 := by
    dsimp [A, t]; field_simp [hd.ne']; ring
  have hAp : d^4*A ≤ 80000*e*R^6 := by
    rw [hAmul]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hdR 3)
      (show 0 ≤ 80000*e*R^3 by positivity)
    calc
      80000*e*R^3*d^3 ≤ 80000*e*R^3*R^3 := hh
      _ = 80000*e*R^6 := by ring
  rw [mul_add, hBmul, hEmul] at hmul
  change M ≤ _ at hmul
  have hn : 0 ≤ e*R^6 := by positivity
  nlinarith only [hmul, hAp, hn]

theorem small (v : ℂ → ℂ) (hv : SimpleV v) (hl : LowerSmall v)
    (hb : LiftBound v) : SmallV v := by
  intro ε hε
  let e := ε/(64*10^18)
  have he : 0 < e := by dsimp [e]; positivity
  have ht2 : Tendsto (fun R : ℝ => 2*R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<2)).2 tendsto_id
  filter_upwards [ht2.eventually (ht2.eventually (hl e he)),
    ht2.eventually (hb e he), eventually_gt_atTop (0:ℝ)] with R hlow hlift hR
  intro z hz
  have hx : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz
  have hy : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hz
  have H := finite_est v hv.1 (2*R) e (by positivity) he.le hlow hlift z
    (by linarith) (by linarith)
  have hp := pow_le_pow_left₀ hR.le (show R ≤ 2*R-|z.re| by linarith) 4
  have hp' := mul_le_mul_of_nonneg_right hp (ell_nonneg v z)
  have hh : ell v z ≤ ε*R^2 := by
    apply (mul_le_mul_iff_right₀ (pow_pos hR 4)).mp
    calc
      R^4*ell v z ≤ (2*R-|z.re|)^4*ell v z := hp'
      _ ≤ 10^18*e*(2*R)^6 := H
      _ = R^4*(ε*R^2) := by dsimp [e]; ring
  exact (norm_le_ell v z).trans (Real.exp_le_exp.mpr hh)

end Maxi

-- 在大圆盘内除去所有零点，对剩余因子的对数使用 Borel–Carathéodory 估计。
namespace Disk

theorem zero_ne (v : ℂ → ℂ) (hv : SimpleV v) : v 0 ≠ 0 := by
  intro h
  have := (hv.2 0 h).1
  simp [Up] at this

theorem zeros (v : ℂ → ℂ) (hv : SimpleV v) (R : ℝ) : ∃ s, Zeros v R s := by
  classical
  have ha : AnalyticOnNhd ℂ v univ := fun z _ => hv.1.analyticAt z
  have hn := ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ
  have he : ∀ᶠ z in codiscreteWithin (univ : Set ℂ), v z ≠ 0 :=
    hn.resolve_left (fun h => zero_ne v hv (h (mem_univ 0)))
  have hf := (isCompact_closedBall (0 : ℂ) R).finite_sdiff_of_mem_codiscreteWithin
    (Filter.codiscreteWithin_mono (subset_univ _) he)
  refine ⟨hf.toFinset, ?_⟩
  intro z
  simp only [Finite.mem_toFinset, Set.mem_sdiff, mem_closedBall, dist_zero_right,
    Set.mem_ofPred_eq, not_not]

theorem remove_one (v : ℂ → ℂ) (hv : SimpleV v) (p : ℂ) (hp : v p = 0) :
    SimpleV (dslope v p) ∧
    (∀ z, v z = (z-p) * dslope v p z) ∧
    (∀ z, dslope v p z = 0 ↔ v z = 0 ∧ z ≠ p) := by
  have hd : Differentiable ℂ (dslope v p) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := univ)
      (Filter.univ_mem)).mpr hv.1.differentiableOn)
  have he : ∀ z, v z = (z-p) * dslope v p z := by
    intro z
    simpa [smul_eq_mul, hp] using (sub_smul_dslope v p z).symm
  have hz : ∀ z, dslope v p z = 0 ↔ v z = 0 ∧ z ≠ p := by
    intro z
    by_cases h : z = p
    · subst z
      simp [hp, (hv.2 p hp).2]
    · rw [he z, mul_eq_zero]
      simp [sub_ne_zero.mpr h, h]
  refine ⟨⟨hd, ?_⟩, he, hz⟩
  intro z h
  have hzv := (hz z).mp h
  refine ⟨(hv.2 z hzv.1).1, ?_⟩
  have heq : v = fun z => (z-p) * dslope v p z := funext he
  have hh := ((hasDerivAt_id z).sub_const p).fun_mul (hd z).hasDerivAt
  have hder : deriv v z = dslope v p z + (z-p) * deriv (dslope v p) z := by
    calc
      deriv v z = deriv (fun w => (w-p) * dslope v p w) z := congrArg (fun f => deriv f z) heq
      _ = _ := by simpa using hh.deriv
  intro hzero
  apply (hv.2 z hzv.1).2
  simp [hder, h, hzero]

theorem factor (v : ℂ → ℂ) (hv : SimpleV v) (s : Finset ℂ)
    (hs : ∀ p ∈ s, v p = 0) :
    ∃ h : ℂ → ℂ, SimpleV h ∧
      (∀ z, v z = (∏ p ∈ s, (z-p)) * h z) ∧
      (∀ z, h z = 0 ↔ v z = 0 ∧ z ∉ s) := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => exact ⟨v, hv, by simp, by simp⟩
  | @insert p s hp ih =>
    obtain ⟨hd, he, hz⟩ := remove_one v hv p (hs p (by simp))
    obtain ⟨h, hh, hmul, hzero⟩ := ih (dslope v p) hd (by
      intro q hq
      exact (hz q).mpr ⟨hs q (by simp [hq]), fun e => hp (e ▸ hq)⟩)
    refine ⟨h, hh, ?_, ?_⟩
    · intro z
      rw [he z, hmul z, Finset.prod_insert hp]
      ring
    · intro z
      rw [hzero z, hz z]
      simp only [Finset.mem_insert, not_or]
      tauto

theorem logarithm (h : ℂ → ℂ) (hd : Differentiable ℂ h) (r : ℝ)
    (hr : 0 < r) (hn : ∀ z ∈ ball (0 : ℂ) r, h z ≠ 0) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ DifferentiableOn ℂ g (ball 0 r) ∧
      (∀ z ∈ ball 0 r, HasDerivAt g (deriv h z / h z) z) ∧
      (∀ z ∈ ball 0 r, h z = h 0 * Complex.exp (g z)) := by
  have hd' : DifferentiableOn ℂ (fun z => deriv h z / h z) (ball 0 r) :=
    hd.deriv.differentiableOn.div hd.differentiableOn hn
  obtain ⟨g, hg0, hg⟩ := hd'.isExactOn_ball.with_val_at 0 0
  have hg' : DifferentiableOn ℂ g (ball 0 r) := fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  refine ⟨g, hg0, hg', hg, ?_⟩
  have hdg : ∀ z ∈ ball (0 : ℂ) r,
      HasDerivAt (fun w => h w * Complex.exp (-g w)) 0 z := by
    intro z hz
    convert! (hd z).hasDerivAt.fun_mul ((hg z hz).neg.cexp) using 1
    field_simp [hn z hz]
    ring
  intro z hz
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
    (fun w hw => (hdg w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hdg w hw).deriv) hz (mem_ball_self hr)
  simp only [hg0, neg_zero, Complex.exp_zero, mul_one] at he
  calc
    h z = (h z * Complex.exp (-g z)) * Complex.exp (g z) := by
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = h 0 * Complex.exp (g z) := by rw [he]

theorem second_bound (g : ℂ → ℂ) (R M : ℝ) (hR : 0 < R) (hM : 0 < M)
    (hg : DifferentiableOn ℂ g (ball 0 (4*R))) (hg0 : g 0 = 0)
    (hre : ∀ z ∈ ball (0 : ℂ) (4*R), (g z).re ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ 2*R) : ‖deriv (deriv g) z‖ ≤ 12*M/R^2 := by
  have hsub : closedBall z R ⊆ ball (0 : ℂ) (4*R) := by
    intro w hw
    rw [mem_ball_zero_iff]
    have hw' : ‖w-z‖ ≤ R := mem_closedBall_iff_norm.mp hw
    have := norm_le_norm_sub_add w z
    linarith
  have hb : ∀ w ∈ closedBall z R, ‖g w‖ ≤ 6*M := by
    intro w hw
    have hw3 : ‖w‖ ≤ 3*R := by
      have := norm_le_norm_sub_add w z
      have := mem_closedBall_iff_norm.mp hw
      linarith
    have hbc := Complex.borelCaratheodory_zero hM hg hre (by linarith) (hsub hw) hg0
    apply hbc.trans
    apply (div_le_iff₀ (by linarith : 0 < 4*R-‖w‖)).mpr
    nlinarith
  have hc : DiffContOnCl ℂ g (ball z R) :=
    hg.diffContOnCl_ball hsub
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR hc
    (fun w hw => hb w (sphere_subset_closedBall hw))
  norm_num [iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial, ← mul_assoc] at he
  exact he

theorem factor_v2 (v h : ℂ → ℂ) (hv : Differentiable ℂ v)
    (hh : Differentiable ℂ h) (s : Finset ℂ)
    (he : ∀ z, v z = (∏ p ∈ s, (z-p)) * h z)
    (z : ℂ) (hz : v z ≠ 0) :
    V2 v z + ∑ p ∈ s, ((z-p)^2)⁻¹ = V2 h z := by
  have hn (w : ℂ) (hw : v w ≠ 0) :
      (∀ p ∈ s, w-p ≠ 0) ∧ h w ≠ 0 := by
    rw [he w, mul_ne_zero_iff] at hw
    exact ⟨Finset.prod_ne_zero_iff.mp hw.1, hw.2⟩
  have hfun : v = fun w => (∏ p ∈ s, (w-p)) * h w := funext he
  have hevent : (fun w => deriv v w / v w) =ᶠ[𝓝 z]
      (fun w => (∑ p ∈ s, (w-p)⁻¹) + deriv h w / h w) := by
    filter_upwards [hv.continuous.continuousAt.eventually_ne hz] with w hw
    change logDeriv v w = _
    conv_lhs => rw [hfun]
    rw [logDeriv_mul w (Finset.prod_ne_zero_iff.mpr (hn w hw).1)
      (hn w hw).2 (by fun_prop) (hh w), logDeriv_prod (hn w hw).1 (by intros; fun_prop)]
    simp [logDeriv_apply]
  have hsum : HasDerivAt (fun w => ∑ p ∈ s, (w-p)⁻¹)
      (∑ p ∈ s, -((z-p)^2)⁻¹) z := by
    apply HasDerivAt.fun_sum
    intro p hp
    simpa [neg_div, one_div] using ((hasDerivAt_id z).sub_const p).fun_inv ((hn z hz).1 p hp)
  have hlog : DifferentiableAt ℂ (fun w => deriv h w / h w) z :=
    (hh.deriv z).div (hh z) (hn z hz).2
  have hder := (hsum.fun_add hlog.hasDerivAt).deriv
  rw [V2, hevent.deriv_eq, hder]
  simp only [Finset.sum_neg_distrib, V2]
  ring

theorem factor_bound (v h : ℂ → ℂ) (hh : Differentiable ℂ h)
    (s : Finset ℂ) (A B K : ℝ) (hA : 0 ≤ A) (hAB : A < B)
    (hp : ∀ p ∈ s, ‖p‖ ≤ A)
    (he : ∀ z, v z = (∏ p ∈ s, (z-p)) * h z)
    (hv : ∀ z, ‖z‖ ≤ B → ‖v z‖ ≤ Real.exp K)
    (z : ℂ) (hz : ‖z‖ ≤ B) : ‖h z‖ ≤ Real.exp K / (B-A)^s.card := by
  have hB : 0 < B := lt_of_le_of_lt hA hAB
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hh.diffContOnCl
    (U := ball (0 : ℂ) B) ?_ (by simpa [closure_ball _ hB.ne'] using hz)
  intro w hw
  have hwB : ‖w‖ = B := by simpa [frontier_ball _ hB.ne'] using hw
  have hprod : (B-A)^s.card ≤ ∏ p ∈ s, ‖w-p‖ := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp'
      positivity
    · intro p hp'
      have := norm_le_norm_sub_add w p
      have := hp p hp'
      linarith
  apply (le_div_iff₀ (pow_pos (sub_pos.mpr hAB) _)).mpr
  calc
    ‖h w‖ * (B-A)^s.card ≤ ‖h w‖ * ∏ p ∈ s, ‖w-p‖ :=
      mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖v w‖ := by rw [he w, norm_mul, norm_prod]; ring
    _ ≤ Real.exp K := hv w hwB.le

theorem factor_origin (v h : ℂ → ℂ) (s : Finset ℂ) (A : ℝ) (_hA : 0 ≤ A)
    (hp : ∀ p ∈ s, ‖p‖ ≤ A)
    (he : v 0 = (∏ p ∈ s, (0-p)) * h 0) :
    ‖v 0‖ ≤ A^s.card * ‖h 0‖ := by
  rw [he, norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    (∏ p ∈ s, ‖(0 : ℂ)-p‖) ≤ ∏ p ∈ s, A :=
      Finset.prod_le_prod (by intros; positivity) (by simpa using hp)
    _ = A^s.card := Finset.prod_const A

theorem disk_estimates (v : ℂ → ℂ) (hv : SimpleV v) (R K : ℝ) (hR : 0 < R)
    (hg : ∀ z, ‖z‖ ≤ 12*R → ‖v z‖ ≤ Real.exp K)
    (s : Finset ℂ) (hs : Zeros v (4*R) s) :
    (s.card : ℝ) * Real.log 2 ≤ K - Real.log ‖v 0‖ ∧
    ∀ z : ℂ, ‖z‖ ≤ 2*R → v z ≠ 0 →
      ‖V2 v z + ∑ p ∈ s, ((z-p)^2)⁻¹‖ ≤
        12 * (K - Real.log ‖v 0‖ + 1) / R^2 := by
  have hp : ∀ p ∈ s, ‖p‖ ≤ 4*R := fun p hp => ((hs p).mp hp).1
  obtain ⟨h, hh, he, hn⟩ := factor v hv s (fun p hp => ((hs p).mp hp).2)
  have hv0 : 0 < ‖v 0‖ := norm_pos_iff.mpr (zero_ne v hv)
  have h0 := factor_origin v h s (4*R) (by positivity) hp (he 0)
  have hpow : 0 < (4*R)^s.card := pow_pos (by positivity) _
  have hb0 := factor_bound v h hh.1 s (4*R) (12*R) K (by positivity)
    (by linarith) hp he hg 0 (by simp; positivity)
  have hb0' : ‖h 0‖ * (8*R)^s.card ≤ Real.exp K := by
    have : 12*R-4*R = 8*R := by ring
    rw [this] at hb0
    exact (le_div_iff₀ (pow_pos (by positivity) _)).mp hb0
  have hcount : ‖v 0‖ * (2 : ℝ)^s.card ≤ Real.exp K := calc
    ‖v 0‖ * (2 : ℝ)^s.card ≤ ((4*R)^s.card * ‖h 0‖) * (2 : ℝ)^s.card :=
      mul_le_mul_of_nonneg_right h0 (by positivity)
    _ = ‖h 0‖ * (8*R)^s.card := by
      simp only [show 8*R = (4*R)*2 by ring, mul_pow]
      ring
    _ ≤ Real.exp K := hb0'
  have hc : (s.card : ℝ) * Real.log 2 ≤ K - Real.log ‖v 0‖ := by
    have := Real.log_le_log (mul_pos hv0 (pow_pos (by norm_num) _)) hcount
    rw [Real.log_mul hv0.ne' (pow_ne_zero _ (by norm_num)), Real.log_pow,
      Real.log_exp] at this
    linarith
  refine ⟨hc, ?_⟩
  have hM : 0 < K - Real.log ‖v 0‖ + 1 := by
    have : 0 ≤ (s.card : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    linarith
  have hnon : ∀ z ∈ ball (0 : ℂ) (4*R), h z ≠ 0 := by
    intro z hz hz0
    have hzz := (hn z).mp hz0
    exact hzz.2 ((hs z).mpr ⟨(mem_ball_zero_iff.mp hz).le, hzz.1⟩)
  obtain ⟨g, hg0, hgd, hgd', hge⟩ := logarithm h hh.1 (4*R) (by positivity) hnon
  have hre : ∀ z ∈ ball (0 : ℂ) (4*R), (g z).re ≤ K - Real.log ‖v 0‖ + 1 := by
    intro z hz
    have hb := factor_bound v h hh.1 s (4*R) (8*R) K (by positivity)
      (by linarith) hp he (fun w hw => hg w (by linarith)) z
      (by have := mem_ball_zero_iff.mp hz; linarith)
    rw [show 8*R-4*R = 4*R by ring] at hb
    have hb' := (le_div_iff₀ hpow).mp hb
    have hex : ‖v 0‖ * Real.exp (g z).re ≤ Real.exp K := calc
      ‖v 0‖ * Real.exp (g z).re ≤ ((4*R)^s.card * ‖h 0‖) * Real.exp (g z).re :=
        mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
      _ = ‖h z‖ * (4*R)^s.card := by rw [hge z hz, norm_mul, Complex.norm_exp]; ring
      _ ≤ Real.exp K := hb'
    have := Real.log_le_log (mul_pos hv0 (Real.exp_pos _)) hex
    rw [Real.log_mul hv0.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at this
    linarith
  intro z hz hzv
  have hz4 : z ∈ ball (0 : ℂ) (4*R) := by rw [mem_ball_zero_iff]; linarith
  have hder : deriv g =ᶠ[𝓝 z] (fun w => deriv h w / h w) := by
    filter_upwards [isOpen_ball.mem_nhds hz4] with w hw
    exact (hgd' w hw).deriv
  rw [factor_v2 v h hv.1 hh.1 s he z hzv, V2, ← hder.deriv_eq]
  exact second_bound g R _ hR hM hgd hg0 hre z hz

theorem bounds (v : ℂ → ℂ) (hv : SimpleV v) (hg : SmallV v) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ s : Finset ℂ, Zeros v (4*R) s →
      (s.card : ℝ) ≤ ε * R^2 ∧ ∀ z : ℂ, ‖z‖ ≤ 2*R → v z ≠ 0 →
      ‖V2 v z + ∑ p ∈ s, ((z-p)^2)⁻¹‖ ≤ ε := by
  let δ : ℝ := ε * min 1 (Real.log 2) / 10000
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hd1 : 10000*δ ≤ ε := by
    have := mul_le_mul_of_nonneg_left (min_le_left 1 (Real.log 2)) hε.le
    dsimp [δ]
    nlinarith
  have hd2 : 10000*δ ≤ ε*Real.log 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right 1 (Real.log 2)) hε.le
    dsimp [δ]
    nlinarith
  have ht : Tendsto (fun R : ℝ => 12*R) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id
  filter_upwards [ht.eventually (hg δ hδ), eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((|Real.log ‖v 0‖|+1)/δ)] with R hgr hR1 hlarge
  have hR : 0 < R := by linarith
  have hlarge' : |Real.log ‖v 0‖|+1 ≤ δ*R^2 := by
    have hlin := (div_le_iff₀ hδ).mp hlarge
    have hsquare : R ≤ R^2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hsquare hδ.le
    nlinarith
  have hK : δ*(12*R)^2 - Real.log ‖v 0‖ + 1 ≤ 145*δ*R^2 := by
    have := neg_le_abs (Real.log ‖v 0‖)
    nlinarith
  intro s hs
  obtain ⟨hc, hd⟩ := disk_estimates v hv R (δ*(12*R)^2) hR hgr s hs
  constructor
  · apply (mul_le_mul_iff_left₀ hl).mp
    have hx := mul_le_mul_of_nonneg_right hd2 (sq_nonneg R)
    have hh : 0 ≤ δ*R^2 := by positivity
    nlinarith
  · intro z hz hzv
    apply (hd z hz hzv).trans
    apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
    have hx := mul_le_mul_of_nonneg_right hd1 (sq_nonneg R)
    have hh : 0 ≤ δ*R^2 := by positivity
    nlinarith

end Disk

-- 用局部微分方程确定主部，再对去掉主部的函数应用 Cauchy 定理。
namespace Res

lemma local_coefficient (b w : ℂ → ℂ) (p k : ℂ)
    (hb : AnalyticAt ℂ b p) (hw : AnalyticAt ℂ w p)
    (he : (fun z => (z - p) * (deriv w z + w z ^ 2 -
      (k + 1 / 4 + z ^ 2 / 16) + 2 * deriv b z) - 2 * w z)
      =ᶠ[𝓝 p] (fun _ => 0)) :
    w p = 0 ∧ deriv (deriv b) p = p / 16 := by
  have hw0 : w p = 0 := by
    have h := he.eq_of_nhds
    linear_combination (-1 / 2 : ℂ) * h
  let A := fun z => deriv w z + w z ^ 2 -
    (k + 1 / 4 + z ^ 2 / 16) + 2 * deriv b z
  have hA : AnalyticAt ℂ A p := by
    dsimp [A]
    fun_prop
  have hAe : deriv A p = deriv (deriv w) p + 2 * w p * deriv w p -
      p / 8 + 2 * deriv (deriv b) p := by
    have ht := (((hw.deriv.differentiableAt.hasDerivAt.add
      (hw.differentiableAt.hasDerivAt.pow 2)).sub
      ((hasDerivAt_const p (k + 1 / 4)).add
      (((hasDerivAt_id p).pow 2).div_const 16))).add
      (hb.deriv.differentiableAt.hasDerivAt.const_mul 2)).deriv
    simp only [Pi.add_def, Pi.sub_def, Pi.mul_def, Pi.pow_def, id_eq] at ht
    convert ht using 1 <;> dsimp [A] <;> ring
  have hd : (fun z => A z + (z - p) * deriv A z - 2 * deriv w z)
      =ᶠ[𝓝 p] (fun _ => 0) := by
    have ha := hA.eventually_analyticAt
    have hw' := hw.eventually_analyticAt
    filter_upwards [he.deriv, ha, hw'] with z hz haz hwz
    have ht := (((hasDerivAt_id z).sub_const p).mul
      haz.differentiableAt.hasDerivAt).sub
      (hwz.differentiableAt.hasDerivAt.const_mul 2)
    have htz := ht.deriv
    simp only [Pi.add_def, Pi.sub_def, Pi.mul_def, Pi.neg_def, id_eq] at htz
    change deriv (fun z => (z - p) * A z - 2 * w z) z = _ at htz
    rw [htz, deriv_const] at hz
    simpa only [one_mul] using hz
  have hdd := hd.deriv.eq_of_nhds
  have ht := ((hA.differentiableAt.hasDerivAt.add
    (((hasDerivAt_id p).sub_const p).mul
      hA.deriv.differentiableAt.hasDerivAt)).sub
      (hw.deriv.differentiableAt.hasDerivAt.const_mul 2)).deriv
  simp only [Pi.add_def, Pi.sub_def, Pi.mul_def, Pi.neg_def, id_eq] at ht
  rw [ht, deriv_const] at hdd
  refine ⟨hw0, ?_⟩
  rw [hAe, hw0] at hdd
  linear_combination (1 / 4 : ℂ) * hdd

lemma local_log (v : ℂ → ℂ) (p : ℂ) (hv : Differentiable ℂ v)
    (hp : v p = 0) (hp' : deriv v p ≠ 0) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b p ∧
      (∀ᶠ z in 𝓝[≠] p, v z ≠ 0) ∧
      (fun z => deriv v z / v z) =ᶠ[𝓝[≠] p]
        (fun z => 1 / (z - p) + b z) := by
  let u := dslope v p
  have hu : Differentiable ℂ u :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope
      (s := Set.univ) (c := p) Filter.univ_mem).mpr hv.differentiableOn)
  have hu0 : u p ≠ 0 := by simpa [u] using hp'
  have hfac : ∀ z, v z = (z - p) * u z := by
    intro z
    simpa [smul_eq_mul, hp, u] using (sub_smul_dslope v p z).symm
  have hfac' : ∀ z, deriv v z = u z + (z - p) * deriv u z := by
    intro z
    rw [show v = (fun z => (z - p) * u z) from funext hfac]
    simpa only [one_mul, Pi.mul_def, id_eq] using
      (((hasDerivAt_id z).sub_const p).mul (hu z).hasDerivAt).deriv
  have hn := (hu p).continuousAt.eventually_ne hu0
  refine ⟨fun z => deriv u z / u z,
    (hu.deriv.analyticAt p).div (hu.analyticAt p) hu0, ?_, ?_⟩
  · filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzp
    rw [hfac]
    exact mul_ne_zero (sub_ne_zero.mpr hzp) hz
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzp
  have hzp' : z - p ≠ 0 := sub_ne_zero.mpr hzp
  rw [hfac, hfac']
  field_simp
  <;> ring

lemma local_square (v b : ℂ → ℂ) (p : ℂ) (hb : AnalyticAt ℂ b p)
    (he : (fun z => deriv v z / v z) =ᶠ[𝓝[≠] p]
      (fun z => 1 / (z - p) + b z)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      (fun z => V2 v z ^ 2) =ᶠ[𝓝[≠] p]
        (fun z => g z + (z - p) ^ (-4 : ℤ) -
          2 * deriv b p * (z - p) ^ (-2 : ℤ) -
          2 * deriv (deriv b) p / (z - p)) := by
  let B := dslope (dslope (deriv b) p) p
  have ds_analytic (f : ℂ → ℂ) (hf : AnalyticAt ℂ f p) :
      AnalyticAt ℂ (dslope f p) p := by
    obtain ⟨q, hq⟩ := hf
    exact ⟨q.fslope, hq.has_fpower_series_dslope_fslope⟩
  have hB : AnalyticAt ℂ B p := ds_analytic _ (ds_analytic _ hb.deriv)
  refine ⟨fun z => deriv b z ^ 2 - 2 * B z, hb.deriv.pow 2 |>.sub (analyticAt_const.mul hB), ?_⟩
  have hd := he.nhdsNE_deriv
  filter_upwards [hd, hb.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hbz hzp
  have hn : z - p ≠ 0 := sub_ne_zero.mpr hzp
  have ht := (((hasDerivAt_const z (1 : ℂ)).div ((hasDerivAt_id z).sub_const p) hn).add
    hbz.differentiableAt.hasDerivAt).deriv
  have hv2 : V2 v z = -(z - p)⁻¹ ^ 2 + deriv b z := by
    simp only [Pi.add_def, Pi.sub_def, Pi.div_def, id_eq] at ht
    rw [V2, hz, ht]
    simp [div_eq_mul_inv, inv_pow]
  have h1 := sub_smul_dslope (deriv b) p z
  have h2 := sub_smul_dslope (dslope (deriv b) p) p z
  simp only [smul_eq_mul, dslope_same] at h1 h2
  rw [hv2]
  dsimp [B]
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  linear_combination (2 * (z - p)^2) * h1 +
    (2 * (z - p)^3) * h2

lemma up_open : IsOpen Up := isOpen_lt continuous_const Complex.continuous_im

lemma ratio_jet (v P : ℂ → ℂ) (k : ℂ) (hv : Differentiable ℂ v)
    (he : RatioEq v P k) (z : ℂ) (hz : z ∈ Up) :
    deriv (deriv v) z = (2 * deriv P z + z / 2) * deriv v z +
      (k - deriv (deriv P) z - deriv P z ^ 2 - z / 2 * deriv P z) * v z := by
  have hP : AnalyticAt ℂ P z := he.1.analyticAt (up_open.mem_nhds hz)
  let r := fun w => v w * Complex.exp (-P w)
  have h1 : deriv r =ᶠ[𝓝 z] (fun w => deriv v w * Complex.exp (-P w) +
      v w * (Complex.exp (-P w) * -deriv P w)) := by
    filter_upwards [hP.eventually_analyticAt] with w hw
    exact ((hv w).hasDerivAt.mul hw.differentiableAt.hasDerivAt.neg.cexp).deriv
  have h2 := h1.deriv_eq
  have ht := (((hv.deriv z).hasDerivAt.mul hP.differentiableAt.hasDerivAt.neg.cexp).add
    ((hv z).hasDerivAt.mul
      (hP.differentiableAt.hasDerivAt.neg.cexp.mul
        hP.deriv.differentiableAt.hasDerivAt.neg))).deriv
  simp only [Pi.add_def, Pi.sub_def, Pi.mul_def, Pi.neg_def, id_eq] at ht
  rw [ht] at h2
  have h := he.2 z hz
  change deriv (deriv r) z = z / 2 * deriv r z +
    (k - 2 * deriv (deriv P) z) * r z at h
  rw [h2, h1.eq_of_nhds] at h
  dsimp [r] at h
  apply (mul_right_cancel₀ (Complex.exp_ne_zero (-P z)))
  linear_combination h

lemma zero_data (v P : ℂ → ℂ) (k p : ℂ) (hv : SimpleV v)
    (he : RatioEq v P k) (hp : v p = 0) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b p ∧
      (fun z => deriv v z / v z) =ᶠ[𝓝[≠] p]
        (fun z => 1 / (z - p) + b z) ∧
      deriv (deriv b) p = p / 16 := by
  obtain ⟨hpu, hp'⟩ := hv.2 p hp
  obtain ⟨b, hb, hn, hlog⟩ := local_log v p hv.1 hp hp'
  have hP : AnalyticAt ℂ P p := he.1.analyticAt (up_open.mem_nhds hpu)
  let w := fun z => deriv P z - b z + z / 4
  have hw : AnalyticAt ℂ w p := by dsimp [w]; fun_prop
  have hpoly : (fun z => (z - p) * (deriv w z + w z ^ 2 -
      (k + 1 / 4 + z ^ 2 / 16) + 2 * deriv b z) - 2 * w z)
      =ᶠ[𝓝[≠] p] (fun _ => 0) := by
    filter_upwards [hn, hlog, hlog.nhdsNE_deriv,
      hb.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hP.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (up_open.mem_nhds hpu),
      self_mem_nhdsWithin] with z hnz hlz hldz hbz hPz huz hzp
    have htz : z - p ≠ 0 := sub_ne_zero.mpr hzp
    have hq := ((hv.1.deriv z).hasDerivAt.div (hv.1 z).hasDerivAt hnz).deriv
    have ht := (((hasDerivAt_const z (1 : ℂ)).div ((hasDerivAt_id z).sub_const p) htz).add
      hbz.differentiableAt.hasDerivAt).deriv
    simp only [Pi.add_def, Pi.sub_def, Pi.div_def, id_eq] at hq ht
    rw [hq, ht] at hldz
    have hwz : deriv w z = deriv (deriv P) z - deriv b z + 1 / 4 :=
      ((hPz.deriv.differentiableAt.hasDerivAt.sub hbz.differentiableAt.hasDerivAt).add
        ((hasDerivAt_id z).div_const 4)).deriv
    have hj := ratio_jet v P k hv.1 he z huz
    have hld : deriv (deriv v) z / v z - (deriv v z / v z) ^ 2 =
        -(1 / (z - p) ^ 2) + deriv b z := by
      convert hldz using 1 <;> field_simp [hnz, htz] <;> ring
    have hjq : deriv (deriv v) z / v z =
        (2 * deriv P z + z / 2) * (deriv v z / v z) +
        (k - deriv (deriv P) z - deriv P z ^ 2 - z / 2 * deriv P z) := by
      rw [hj]
      field_simp [hnz]
      <;> ring
    rw [hjq, hlz] at hld
    rw [hwz]
    dsimp [w]
    linear_combination (norm := (field_simp [htz]; ring)) -(z - p) * hld
  have hc : ContinuousAt (fun z => (z - p) * (deriv w z + w z ^ 2 -
      (k + 1 / 4 + z ^ 2 / 16) + 2 * deriv b z) - 2 * w z) p := by
    have : AnalyticAt ℂ (fun z => (z - p) * (deriv w z + w z ^ 2 -
      (k + 1 / 4 + z ^ 2 / 16) + 2 * deriv b z) - 2 * w z) p := by fun_prop
    exact this.continuousAt
  have hc' := (hc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp hpoly
  exact ⟨b, hb, hlog, (local_coefficient b w p k hb hw hc').2⟩

lemma patch_finite (s : Finset ℂ) (f : ℂ → ℂ)
    (h : ∀ p ∈ s, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ f =ᶠ[𝓝[≠] p] g) :
    ∃ F : ℂ → ℂ, (∀ z, z ∉ s → F z = f z) ∧
      ∀ z, z ∈ s ∨ AnalyticAt ℂ f z → AnalyticAt ℂ F z := by
  classical
  let g := fun p => if hp : p ∈ s then (h p hp).choose else f
  let F := fun z => if z ∈ s then g z z else f z
  refine ⟨F, fun z hz => if_neg hz, ?_⟩
  intro p hp
  by_cases hps : p ∈ s
  · have hg : AnalyticAt ℂ (g p) p ∧ f =ᶠ[𝓝[≠] p] g p := by
      simpa only [g, dif_pos hps] using (h p hps).choose_spec
    apply hg.1.congr
    have hn : (s.erase p : Set ℂ)ᶜ ∈ 𝓝 p :=
      (s.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    have he := eventually_nhdsWithin_iff.mp hg.2
    filter_upwards [hn, he] with z hz hez
    by_cases hzp : z = p
    · subst z
      simp [F, hps]
    · have hzs : z ∉ s := by simpa [Finset.mem_erase, hzp] using hz
      simp only [F, if_neg hzs]
      exact (hez hzp).symm
  · apply (hp.resolve_left hps).congr
    have hn : (s : Set ℂ)ᶜ ∈ 𝓝 p :=
      s.finite_toSet.isClosed.isOpen_compl.mem_nhds hps
    filter_upwards [hn] with z hz
    change z ∉ s at hz
    simp [F, hz]

lemma analytic_V2 (v : ℂ → ℂ) (hv : Differentiable ℂ v) (z : ℂ)
    (hz : v z ≠ 0) : AnalyticAt ℂ (V2 v) z :=
  ((hv.deriv.analyticAt z).div (hv.analyticAt z) hz).deriv

def principal (c p z : ℂ) :=
  (z - p) ^ (-4 : ℤ) + c * (z - p) ^ (-2 : ℤ) + (-p / 8) * (z - p)⁻¹

lemma principal_analytic (c p z : ℂ) (hz : z ≠ p) :
    AnalyticAt ℂ (principal c p) z := by
  have hn : z - p ≠ 0 := sub_ne_zero.mpr hz
  have ht : AnalyticAt ℂ (fun w : ℂ => w - p) z := analyticAt_id.sub analyticAt_const
  exact ((ht.zpow hn).add (analyticAt_const.mul (ht.zpow hn))).add
    (analyticAt_const.mul (ht.inv hn))

lemma principal_integral (c p a : ℂ) {r : ℝ} (hr : 0 < r)
    (hp : p ∈ ball a r) :
    (∮ z in C(a,r), principal c p z) = (2 * (Real.pi : ℂ) * I) * (-p / 8) := by
  have hn : ∀ z ∈ sphere a r, z - p ≠ 0 := by
    intro z hz
    apply sub_ne_zero.mpr
    intro h
    subst z
    exact (ne_of_lt hp) (mem_sphere.mp hz)
  have hpow (n : ℤ) : CircleIntegrable (fun z => (z-p)^n) a r := by
    apply ContinuousOn.circleIntegrable hr.le
    intro z hz
    have ht : AnalyticAt ℂ (fun w : ℂ => w - p) z := analyticAt_id.sub analyticAt_const
    exact (ht.zpow (hn z hz)).continuousAt.continuousWithinAt
  have hm : CircleIntegrable (fun z => c * (z-p)^(-2 : ℤ)) a r := by
    apply ContinuousOn.circleIntegrable hr.le
    intro z hz
    have ht : AnalyticAt ℂ (fun w : ℂ => w - p) z := analyticAt_id.sub analyticAt_const
    exact (continuousAt_const.mul (ht.zpow (hn z hz)).continuousAt).continuousWithinAt
  have hi : CircleIntegrable (fun z => (-p/8) * (z-p)⁻¹) a r := by
    apply ContinuousOn.circleIntegrable hr.le
    intro z hz
    exact (continuousAt_const.mul
      ((continuousAt_id.sub continuousAt_const).inv₀ (hn z hz))).continuousWithinAt
  unfold principal
  rw [circleIntegral.integral_add ((hpow (-4)).fun_add hm) hi,
    circleIntegral.integral_add (hpow (-4)) hm,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_zpow_of_ne (by norm_num : (-4 : ℤ) ≠ -1),
    circleIntegral.integral_sub_zpow_of_ne (by norm_num : (-2 : ℤ) ≠ -1),
    circleIntegral.integral_sub_inv_of_mem_ball hp]
  ring

lemma finite_principal_integral (f : ℂ → ℂ) (a : ℂ) {r : ℝ} (hr : 0 < r)
    (s : Finset ℂ) (c : ℂ → ℂ)
    (hs : ∀ p ∈ s, p ∈ ball a r)
    (ha : ∀ z ∈ closedBall a r, z ∉ s → AnalyticAt ℂ f z)
    (hl : ∀ p ∈ s, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      f =ᶠ[𝓝[≠] p] (fun z => g z + principal (c p) p z)) :
    (∮ z in C(a,r), f z) = (2 * (Real.pi : ℂ) * I) * (∑ p ∈ s, -p / 8) := by
  classical
  let S := fun z => ∑ p ∈ s, principal (c p) p z
  let F := fun z => f z - S z
  have hS (z : ℂ) (hz : z ∉ s) : AnalyticAt ℂ S z := by
    apply Finset.analyticAt_fun_sum
    intro p hp
    exact principal_analytic _ _ _ (ne_of_mem_of_not_mem hp hz).symm
  have hlocal : ∀ p ∈ s, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ F =ᶠ[𝓝[≠] p] g := by
    intro p hp
    obtain ⟨g, hg, he⟩ := hl p hp
    let T := fun z => ∑ q ∈ s.erase p, principal (c q) q z
    have hT : AnalyticAt ℂ T p := by
      apply Finset.analyticAt_fun_sum
      intro q hq
      exact principal_analytic _ _ _ (Finset.mem_erase.mp hq).1.symm
    refine ⟨fun z => g z - T z, hg.sub hT, ?_⟩
    filter_upwards [he] with z hz
    have hsum := Finset.sum_erase_add s (fun q => principal (c q) q z) hp
    dsimp [F, S, T]
    rw [← hsum, hz]
    ring
  obtain ⟨G, hG, hGa⟩ := patch_finite s F hlocal
  have hGD : ∀ z ∈ closedBall a r, AnalyticAt ℂ G z := by
    intro z hz
    apply hGa
    by_cases hzs : z ∈ s
    · exact Or.inl hzs
    · exact Or.inr ((ha z hz hzs).sub (hS z hzs))
  have hb : ∀ z ∈ sphere a r, z ∉ s := by
    intro z hz hzs
    exact (ne_of_lt (hs z hzs)) (mem_sphere.mp hz)
  have hGc : ContinuousOn G (closedBall a r) :=
    fun z hz => (hGD z hz).continuousAt.continuousWithinAt
  have hGi : (∮ z in C(a,r), G z) = 0 := by
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
      Set.countable_empty hGc (fun z hz => (hGD z (ball_subset_closedBall hz.1)).differentiableAt)
  have hSc : ContinuousOn S (sphere a r) :=
    fun z hz => (hS z (hb z hz)).continuousAt.continuousWithinAt
  have heq : (∮ z in C(a,r), f z) = ∮ z in C(a,r), G z + S z := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    change f z = G z + S z
    rw [hG z (hb z hz)]
    dsimp [F]
    ring
  rw [heq, circleIntegral.integral_add
    (hGc.mono sphere_subset_closedBall |>.circleIntegrable hr.le)
    (hSc.circleIntegrable hr.le), hGi, zero_add]
  have hpi : ∀ p ∈ s, CircleIntegrable (principal (c p) p) a r := by
    intro p hp
    apply ContinuousOn.circleIntegrable hr.le
    intro z hz
    exact (principal_analytic _ _ _ (by
      intro heq
      subst z
      exact hb p hz hp)).continuousAt.continuousWithinAt
  rw [show S = (fun z => ∑ p ∈ s, principal (c p) p z) from rfl,
    circleIntegral.integral_fun_sum hpi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  exact principal_integral (c p) p a hr (hs p hp)

theorem residue (v P : ℂ → ℂ) (k : ℂ) (hv : SimpleV v) (he : RatioEq v P k)
    (a : ℂ) {r : ℝ} (hr : 0 < r) (s : Finset ℂ)
    (hs : ∀ z : ℂ, z ∈ s ↔ dist z a < r ∧ v z = 0)
    (hb : ∀ z ∈ sphere a r, v z ≠ 0) :
    (∮ z in C(a,r), V2 v z ^ 2) =
      (2 * (Real.pi : ℂ) * I) * (∑ p ∈ s, -p / 8) := by
  classical
  have hloc : ∀ p ∈ s, ∃ c : ℂ, ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g p ∧ (fun z => V2 v z ^ 2) =ᶠ[𝓝[≠] p]
        (fun z => g z + principal c p z) := by
    intro p hp
    obtain ⟨b, hba, hlog, hcoeff⟩ := zero_data v P k p hv he ((hs p).mp hp).2
    obtain ⟨g, hg, heq⟩ := local_square v b p hba hlog
    refine ⟨-2 * deriv b p, g, hg, ?_⟩
    filter_upwards [heq] with z hz
    rw [hz, hcoeff]
    simp only [principal, div_eq_mul_inv]
    ring
  let c := fun p => if hp : p ∈ s then (hloc p hp).choose else 0
  apply finite_principal_integral (fun z => V2 v z ^ 2) a hr s c
  · intro p hp
    exact ((hs p).mp hp).1
  · intro z hz hzs
    have hvz : v z ≠ 0 := by
      intro hv0
      have hle : dist z a ≤ r := hz
      rcases hle.eq_or_lt with hboundary | hinterior
      · exact hb z (mem_sphere.mpr hboundary) hv0
      · exact hzs ((hs z).mpr ⟨hinterior, hv0⟩)
    exact (analytic_V2 v hv.1 z hvz).pow 2
  · intro p hp
    simpa only [c, dif_pos hp] using (hloc p hp).choose_spec

end Res

-- 从给定区间中选取与各极点的距离可控的半径。
namespace Rat

def kernel (δ x t : ℝ) : ℝ := (Real.sqrt (δ + |t-x|) ^ 3)⁻¹

lemma kernel_cont {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : Continuous (kernel δ x) := by
  unfold kernel
  exact ((Real.continuous_sqrt.comp (continuous_const.add
    ((continuous_id.sub continuous_const).abs))).pow 3).inv₀
    (fun t => pow_ne_zero _ (Real.sqrt_ne_zero'.mpr (by dsimp; positivity)))

lemma half_bound {δ b : ℝ} (hδ : 0 < δ) (hb : 0 ≤ b) :
    (∫ t in 0..b, (Real.sqrt (δ+t)^3)⁻¹) ≤ 2 / Real.sqrt δ := by
  have hp : ∀ t ∈ Set.uIcc 0 b, 0 < δ+t := by
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    linarith [ht.1]
  have hc : ContinuousOn (fun t : ℝ => (Real.sqrt (δ+t)^3)⁻¹) (Set.uIcc 0 b) := by
    apply ContinuousOn.inv₀
    · fun_prop
    · intro t ht
      exact pow_ne_zero _ (Real.sqrt_ne_zero'.mpr (hp t ht))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => -2 * (Real.sqrt (δ+t))⁻¹)
    (f' := fun t : ℝ => (Real.sqrt (δ+t)^3)⁻¹) (a := 0) (b := b)
    (fun t ht => by
      have hz := Real.sqrt_ne_zero'.mpr (hp t ht)
      convert ((((hasDerivAt_id t).const_add δ).sqrt (ne_of_gt (hp t ht))).inv hz).const_mul (-2) using 1 <;>
        (try rfl) <;> (try dsimp only [id_eq, Pi.inv_apply]) <;> field_simp <;> ring)
    hc.intervalIntegrable
  rw [hi]
  simp only [add_zero]
  have : 0 ≤ (Real.sqrt (δ+b))⁻¹ := by positivity
  rw [div_eq_mul_inv]
  linarith

lemma kernel_bound {δ A B : ℝ} (hδ : 0 < δ) (hAB : A ≤ B) (x : ℝ) :
    (∫ t in A..B, kernel δ x t) ≤ 4 / Real.sqrt δ := by
  let T := |A-x| + |B-x|
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hA : x-T ≤ A := by
    dsimp [T]
    linarith [neg_abs_le (A-x), abs_nonneg (B-x)]
  have hB : B ≤ x+T := by
    dsimp [T]
    linarith [le_abs_self (B-x), abs_nonneg (A-x)]
  have hc := kernel_cont hδ x
  have hmono := intervalIntegral.integral_mono_interval (μ := volume) hA hAB hB
    (Filter.Eventually.of_forall (fun t => show 0 ≤ kernel δ x t by unfold kernel; positivity))
    (hc.intervalIntegrable (x-T) (x+T))
  have heq : (∫ t in x-T..x+T, kernel δ x t) =
      2 * (∫ t in 0..T, (Real.sqrt (δ+t)^3)⁻¹) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (x-T) x) (hc.intervalIntegrable x (x+T))]
    have hr : (∫ t in x..x+T, kernel δ x t) =
        ∫ t in 0..T, (Real.sqrt (δ+t)^3)⁻¹ := by
      unfold kernel
      rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => (Real.sqrt (δ+|t|)^3)⁻¹) x]
      simp only [sub_self, add_sub_cancel_left]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      simp only [abs_of_nonneg ht.1]
    have hl : (∫ t in x-T..x, kernel δ x t) =
        ∫ t in 0..T, (Real.sqrt (δ+t)^3)⁻¹ := by
      have he : (fun t => kernel δ x t) =
          (fun t => (Real.sqrt (δ+|x-t|)^3)⁻¹) := by
        funext t
        simp [kernel, abs_sub_comm]
      rw [he, intervalIntegral.integral_comp_sub_left (fun t : ℝ => (Real.sqrt (δ+|t|)^3)⁻¹) x]
      simp only [sub_self, sub_sub_cancel]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      simp only [abs_of_nonneg ht.1]
    rw [hl, hr]
    ring
  rw [heq] at hmono
  have hh := half_bound hδ hT
  simp only [div_eq_mul_inv] at hh ⊢
  linarith

lemma sqrt_cube_bound {u v : ℝ} (hv : 0 ≤ v) (huv : u ≤ 2*v) :
    Real.sqrt u ^ 3 ≤ 8 * Real.sqrt v ^ 3 := by
  have h : Real.sqrt u ≤ 2 * Real.sqrt v := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hv]
  have := pow_le_pow_left₀ (Real.sqrt_nonneg u) h 3
  nlinarith

lemma small_kernel {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (s : Finset ℂ) (a : ℂ) (hs : 0 < (s.card : ℝ)) :
    ∃ r : ℝ, 4*R/5 < r ∧ r < 9*R/10 ∧
      (∑ p ∈ s, kernel δ ‖p-a‖ r) ≤ 50 * (s.card : ℝ) / (R * Real.sqrt δ) := by
  let A := 4*R/5
  let B := 9*R/10
  let K := 50 * (s.card : ℝ) / (R * Real.sqrt δ)
  let f := fun t => ∑ p ∈ s, kernel δ ‖p-a‖ t
  have hab : A < B := by dsimp [A, B]; linarith
  have hc : Continuous f := continuous_finsetSum _ (fun p _ => kernel_cont hδ ‖p-a‖)
  have hi : (∫ t in A..B, f t) ≤ (s.card : ℝ) * (4 / Real.sqrt δ) := by
    dsimp [f]
    rw [intervalIntegral.integral_finsetSum
      (fun p _ => (kernel_cont hδ ‖p-a‖).intervalIntegrable A B)]
    calc
      _ ≤ ∑ p ∈ s, 4 / Real.sqrt δ := Finset.sum_le_sum (fun p _ => kernel_bound hδ hab.le ‖p-a‖)
      _ = _ := by simp
  by_contra hn
  have hgt : ∀ t ∈ Set.Ioo A B, K < f t := by
    intro t ht
    by_contra h
    exact hn ⟨t, ht.1, ht.2, le_of_not_gt h⟩
  have hp := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((hc.sub continuous_const).intervalIntegrable A B)
    (fun t ht => sub_pos.mpr (hgt t ht)) hab
  change 0 < (∫ t in A..B, f t - K) at hp
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable A B)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => K) volume A B),
    intervalIntegral.integral_const] at hp
  simp only [smul_eq_mul] at hp
  have hk : (B-A)*K = 5*(s.card : ℝ)/Real.sqrt δ := by
    dsimp [A, B, K]
    field_simp
    <;> ring
  rw [hk] at hp
  have hsq : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hpos : 0 < (s.card : ℝ)/Real.sqrt δ := div_pos hs hsq
  simp only [div_eq_mul_inv] at hi hp hpos
  nlinarith

theorem pick : ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℂ) (a : ℂ) (R : ℝ), 0 < R →
    ∃ r : ℝ, 4*R/5 < r ∧ r < 9*R/10 ∧ (∀ p ∈ s, 0 < |r - ‖p-a‖|) ∧
    (∑ p ∈ s, (Real.sqrt |r - ‖p-a‖| ^ 3)⁻¹)^2 ≤ C * (s.card : ℝ)^3/R^3 := by
  refine ⟨1600000000, by norm_num, ?_⟩
  intro s a R hR
  classical
  by_cases hs : s = ∅
  · subst s
    refine ⟨17*R/20, by linarith, by linarith, ?_, ?_⟩ <;> simp
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  let n : ℝ := s.card
  have hn0 : n ≠ 0 := ne_of_gt hn
  let δ := R/(10000*n)
  have hd : 0 < δ := by dsimp [δ, n]; positivity
  have hq : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hd
  have hδeq : δ * (10000*n) = R := by
    dsimp [δ]
    field_simp [hn0]
  obtain ⟨r, hr₁, hr₂, hr⟩ := small_kernel hd hR s a hn
  have hfar : ∀ p ∈ s, δ < |r-‖p-a‖| := by
    intro p hp
    by_contra h
    have hdist : |r-‖p-a‖| ≤ δ := le_of_not_gt h
    have ht : kernel δ ‖p-a‖ r ≤ 50*n/(R*Real.sqrt δ) := by
      apply le_trans (Finset.single_le_sum (fun q _ => ?_) hp) hr
      unfold kernel
      positivity
    have hbound := sqrt_cube_bound hd.le (show δ+|r-‖p-a‖| ≤ 2*δ by linarith)
    have hden : 0 < Real.sqrt (δ+|r-‖p-a‖|)^3 := by positivity
    have hlow : 1 ≤ (50*n/(R*Real.sqrt δ)) * (8 * Real.sqrt δ ^ 3) := by
      have ht' : 1 ≤ (50*n/(R*Real.sqrt δ)) * Real.sqrt (δ+|r-‖p-a‖|)^3 := by
        have hm := mul_le_mul_of_nonneg_right ht hden.le
        simpa only [kernel, inv_mul_cancel₀ hden.ne'] using hm
      have hK : 0 ≤ 50*n/(R*Real.sqrt δ) := by positivity
      exact ht'.trans (mul_le_mul_of_nonneg_left hbound hK)
    have heq : (50*n/(R*Real.sqrt δ)) * (8*Real.sqrt δ^3) = 1/25 := by
      have hsq := Real.sq_sqrt hd.le
      have hcub : Real.sqrt δ ^ 3 = δ * Real.sqrt δ := by nlinarith [hsq]
      rw [hcub]
      field_simp
      nlinarith [hδeq]
    rw [heq] at hlow
    norm_num at hlow
  refine ⟨r, hr₁, hr₂, fun p hp => hd.trans (hfar p hp), ?_⟩
  have hsum : (∑ p ∈ s, (Real.sqrt |r-‖p-a‖|^3)⁻¹) ≤
      8 * (∑ p ∈ s, kernel δ ‖p-a‖ r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hx : 0 < |r-‖p-a‖| := hd.trans (hfar p hp)
    have hbound := sqrt_cube_bound hx.le
      (show δ+|r-‖p-a‖| ≤ 2*|r-‖p-a‖| by linarith [hfar p hp])
    have hxq : 0 < Real.sqrt |r-‖p-a‖|^3 := by positivity
    have hdq : 0 < Real.sqrt (δ+|r-‖p-a‖|)^3 := by positivity
    unfold kernel
    apply (mul_le_mul_iff_of_pos_right hdq).mp
    apply (mul_le_mul_iff_of_pos_right hxq).mp
    field_simp
    nlinarith
  have hsum' : (∑ p ∈ s, (Real.sqrt |r-‖p-a‖|^3)⁻¹) ≤ 400*n/(R*Real.sqrt δ) := by
    calc
      _ ≤ 8 * (∑ p ∈ s, kernel δ ‖p-a‖ r) := hsum
      _ ≤ 8 * (50*n/(R*Real.sqrt δ)) := mul_le_mul_of_nonneg_left hr (by norm_num)
      _ = _ := by ring
  have hnon : 0 ≤ ∑ p ∈ s, (Real.sqrt |r-‖p-a‖|^3)⁻¹ := by positivity
  have hsq := pow_le_pow_left₀ hnon hsum' 2
  have heq : (400*n/(R*Real.sqrt δ))^2 = 1600000000*n^3/R^3 := by
    simp only [div_pow, mul_pow, Real.sq_sqrt hd.le]
    dsimp [δ]
    field_simp
    <;> ring
  rw [heq] at hsq
  exact hsq

end Rat

-- 在选定的圆上对二阶核之和作平方积分估计。
namespace Circle

open Real

lemma radial_le {a p z : ℂ} {r : ℝ} (hz : z ∈ sphere a r) :
    |r - ‖p-a‖| ≤ ‖z-p‖ := by
  have h := abs_norm_sub_norm_le (z-a) (p-a)
  simpa [mem_sphere_iff_norm.mp hz, sub_sub_sub_cancel_right] using h

lemma kernel_cont {a p : ℂ} {r : ℝ} (hd : 0 < |r - ‖p-a‖|) :
    ContinuousOn (fun z : ℂ => (‖z-p‖ ^ 2)⁻¹) (sphere a r) := by
  apply ContinuousOn.inv₀ ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
  intro z hz
  exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hd (radial_le hz)))

lemma kernel_average {a p : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : 0 < |r - ‖p-a‖|) :
    r * circleAverage (fun z : ℂ => (‖z-p‖ ^ 2)⁻¹) a r ≤ |r - ‖p-a‖|⁻¹ := by
  let A := circleAverage (fun z : ℂ => (‖z-p‖ ^ 2)⁻¹) a r
  have hA : 0 ≤ A := circleAverage_nonneg_of_nonneg (by intros; positivity)
  have hcongr : circleAverage (poissonKernel a p) a r = (r^2 - ‖p-a‖^2) * A := by
    rw [← smul_eq_mul, ← circleAverage_fun_smul]
    apply circleAverage_congr_sphere
    intro z hz
    have hz' : ‖z-a‖ = r := by simpa [abs_of_pos hr] using mem_sphere_iff_norm.mp hz
    simp [poissonKernel, hz', sub_sub_sub_cancel_right, div_eq_mul_inv, smul_eq_mul]
  have hid : |r - ‖p-a‖| * (r + ‖p-a‖) * A = 1 := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mp (abs_pos.mp hd)) with hp | hp
    · have hne : ∀ z ∈ closedBall a r, z - a - (p-a) ≠ 0 := by
        intro z hz he
        have : z = p := by linear_combination he
        subst z
        have := mem_closedBall_iff_norm.mp hz
        linarith
      have hf : DiffContOnCl ℂ (herglotzRieszKernel a p) (ball a |r|) := by
        apply DifferentiableOn.diffContOnCl
        rw [abs_of_pos hr, closure_ball a hr.ne']
        intro z hz
        apply DifferentiableAt.differentiableWithinAt
        unfold herglotzRieszKernel
        exact ((differentiableAt_id.sub_const a).add_const (p-a)).div
          ((differentiableAt_id.sub_const a).sub_const (p-a)) (hne z hz)
      have hc : CircleIntegrable (herglotzRieszKernel a p) a r := by
        apply ContinuousOn.circleIntegrable'
        exact hf.continuousOn.mono (by simpa [abs_of_pos hr, closure_ball a hr.ne'] using sphere_subset_closedBall)
      have hv : circleAverage (poissonKernel a p) a r = -1 := by
        have hreal := Complex.reCLM.circleAverage_comp_comm hc
        change circleAverage (re ∘ herglotzRieszKernel a p) a r =
          (circleAverage (herglotzRieszKernel a p) a r).re at hreal
        rw [poissonKernel_eq_re_herglotzRieszKernel, hreal, hf.circleAverage]
        have hpa : p-a ≠ 0 := by
          intro h
          have : ‖p-a‖ = 0 := by rw [h, norm_zero]
          linarith
        simp only [herglotzRieszKernel, sub_self, zero_add, zero_sub, div_neg,
          div_self hpa, Complex.neg_re, Complex.one_re]
      rw [hcongr] at hv
      rw [abs_of_neg (sub_neg.mpr hp)]
      nlinarith [hv]
    · have hv : circleAverage (poissonKernel a p) a r = 1 := by
        have h := (InnerProductSpace.harmonicOnNhd_const (1 : ℝ)).circleAverage_poissonKernel_smul
          (c := a) (R := r) (w := p) (mem_ball_iff_norm.mpr hp)
        change circleAverage (fun z => poissonKernel a p z * 1) a r = 1 at h
        simpa only [mul_one] using h
      rw [hcongr] at hv
      rw [abs_of_pos (sub_pos.mpr hp)]
      nlinarith [hv]
  rw [← one_div, le_div_iff₀ hd]
  have : 0 ≤ |r - ‖p-a‖| * ‖p-a‖ * A := by positivity
  nlinarith [hid]

lemma weighted_bound {s : Finset ℂ} {a z : ℂ} {r : ℝ}
    (hd : ∀ p ∈ s, 0 < |r - ‖p-a‖|) (hz : z ∈ sphere a r) :
    (∑ p ∈ s, (‖z-p‖ ^ 2)⁻¹)^2 ≤
      (∑ p ∈ s, (sqrt |r - ‖p-a‖| ^ 3)⁻¹) *
        ∑ p ∈ s, (sqrt |r - ‖p-a‖|)⁻¹ * (‖z-p‖ ^ 2)⁻¹ := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intros; positivity
  · intros; positivity
  · intro p hp
    have hd' := hd p hp
    have hdist := radial_le (p := p) hz
    have hs := Real.sq_sqrt hd'.le
    have ht : 0 < sqrt |r - ‖p-a‖| := sqrt_pos.2 hd'
    have hn : 0 < ‖z-p‖ := lt_of_lt_of_le hd' hdist
    have hb : (sqrt |r - ‖p-a‖|)^4 ≤ ‖z-p‖^2 := by
      calc
        (sqrt |r - ‖p-a‖|)^4 = ((sqrt |r - ‖p-a‖|)^2)^2 := by ring
        _ = |r - ‖p-a‖|^2 := by rw [hs]
        _ ≤ ‖z-p‖^2 := pow_le_pow_left₀ hd'.le hdist 2
    rw [← mul_inv, ← mul_inv, inv_pow]
    apply inv_anti₀ (by positivity)
    nlinarith [mul_nonneg (sq_nonneg ‖z-p‖) (sub_nonneg.mpr hb)]

lemma norm_circle_le {f : ℂ → ℂ} {g : ℂ → ℝ} {a : ℂ} {r : ℝ}
    (hr : 0 < r) (hg : ContinuousOn g (sphere a r))
    (hfg : ∀ z ∈ sphere a r, ‖f z‖ ≤ g z) :
    ‖∮ z in C(a,r), f z‖ ≤ 2 * π * r * circleAverage g a r := by
  have hi := hg.circleIntegrable hr.le
  have h := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t => deriv (circleMap a r) t • f (circleMap a r t))
    (g := fun t => r * g (circleMap a r t)) Real.two_pi_pos.le
    (Filter.Eventually.of_forall (fun t _ => by
      simp only [deriv_circleMap, norm_smul, norm_mul, norm_circleMap_zero, abs_of_pos hr, norm_I, mul_one]
      exact mul_le_mul_of_nonneg_left (hfg _ (circleMap_mem_sphere _ hr.le _)) hr.le))
    (hi.const_mul r)
  calc
    ‖∮ z in C(a,r), f z‖ ≤ r * ∫ t in 0..2*π, g (circleMap a r t) := by
      simpa [circleIntegral, intervalIntegral.integral_const_mul] using h
    _ = 2*π*r*circleAverage g a r := by
      unfold circleAverage
      simp only [smul_eq_mul]
      field_simp

 theorem select
    (pick : ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℂ) (a : ℂ) (R : ℝ), 0 < R →
      ∃ r : ℝ, 4*R/5 < r ∧ r < 9*R/10 ∧ (∀ p ∈ s, 0 < |r - ‖p-a‖|) ∧
      (∑ p ∈ s, (Real.sqrt |r - ‖p-a‖| ^ 3)⁻¹)^2 ≤ C * (s.card : ℝ)^3/R^3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℂ) (a : ℂ) (R e : ℝ), 0 < R → 0 < e →
      ∀ (f : ℂ → ℂ),
      (∀ z ∈ closedBall a R, z ∉ s → ‖f z‖ ≤ e + ∑ p ∈ s, (‖z-p‖ ^ 2)⁻¹) →
      ∃ r : ℝ, 4*R/5 < r ∧ r < 9*R/10 ∧ (∀ z ∈ sphere a r, z ∉ s) ∧
      ‖∮ z in C(a,r), f z ^ 2‖ ≤ C * (R*e^2 + (s.card : ℝ)^3/R^3) := by
  classical
  obtain ⟨K, hK, pick⟩ := pick
  refine ⟨4 * π * (1+K), by positivity, ?_⟩
  intro s a R e hR he f hf
  obtain ⟨r, hr₁, hr₂, hd, hS⟩ := pick s a R hR
  have hr : 0 < r := by linarith
  have hrR : r < R := by linarith
  have hn : ∀ z ∈ sphere a r, z ∉ s := by
    intro z hz hzs
    have h := radial_le (p := z) hz
    have := hd z hzs
    simp only [sub_self, norm_zero] at h
    linarith
  refine ⟨r, hr₁, hr₂, hn, ?_⟩
  let S : ℝ := ∑ p ∈ s, (sqrt |r - ‖p-a‖| ^ 3)⁻¹
  let B : ℂ → ℝ := fun z => ∑ p ∈ s, (sqrt |r - ‖p-a‖|)⁻¹ * (‖z-p‖^2)⁻¹
  have hS0 : 0 ≤ S := Finset.sum_nonneg (by intros; positivity)
  have hBc : ContinuousOn B (sphere a r) := by
    apply continuousOn_finsetSum
    intro p hp
    exact continuousOn_const.mul (kernel_cont (hd p hp))
  have hBi : ∀ p ∈ s, CircleIntegrable
      (fun z : ℂ => (sqrt |r - ‖p-a‖|)⁻¹ * (‖z-p‖^2)⁻¹) a r := by
    intro p hp
    exact (continuousOn_const.mul (kernel_cont (hd p hp))).circleIntegrable hr.le
  have hB : r * circleAverage B a r ≤ S := by
    dsimp [B, S]
    rw [circleAverage_fun_sum hBi, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hm : circleAverage (fun z : ℂ => (sqrt |r - ‖p-a‖|)⁻¹ * (‖z-p‖^2)⁻¹) a r =
        (sqrt |r - ‖p-a‖|)⁻¹ * circleAverage (fun z : ℂ => (‖z-p‖^2)⁻¹) a r := by
      simpa only [smul_eq_mul] using
        (circleAverage_fun_smul (a := (sqrt |r - ‖p-a‖|)⁻¹)
          (f := fun z : ℂ => (‖z-p‖^2)⁻¹) (c := a) (R := r))
    rw [hm]
    have hk := mul_le_mul_of_nonneg_left (kernel_average hr (hd p hp))
      (inv_nonneg.mpr (sqrt_nonneg |r - ‖p-a‖|))
    have hs := sq_sqrt (hd p hp).le
    calc
      r * ((sqrt |r - ‖p-a‖|)⁻¹ * circleAverage (fun z : ℂ => (‖z-p‖^2)⁻¹) a r)
          ≤ (sqrt |r - ‖p-a‖|)⁻¹ * |r - ‖p-a‖|⁻¹ := by nlinarith [hk]
      _ = (sqrt |r - ‖p-a‖| ^ 3)⁻¹ := by
        rw [← mul_inv]
        congr 1
        calc
          sqrt |r - ‖p-a‖| * |r - ‖p-a‖| =
              sqrt |r - ‖p-a‖| * (sqrt |r - ‖p-a‖|)^2 := by rw [hs]
          _ = _ := by ring
  have hbound : ∀ z ∈ sphere a r, ‖f z ^ 2‖ ≤ 2*e^2 + 2*S*B z := by
    intro z hz
    have hzR : z ∈ closedBall a R := by
      rw [mem_closedBall_iff_norm, mem_sphere_iff_norm.mp hz]
      exact hrR.le
    have h := hf z hzR (hn z hz)
    have hw := weighted_bound hd hz
    have ht : 0 ≤ ∑ p ∈ s, (‖z-p‖^2)⁻¹ := Finset.sum_nonneg (by intros; positivity)
    rw [norm_pow]
    change (∑ p ∈ s, (‖z-p‖^2)⁻¹)^2 ≤ S * B z at hw
    nlinarith [sq_nonneg (e - ∑ p ∈ s, (‖z-p‖^2)⁻¹), norm_nonneg (f z)]
  have hmain := norm_circle_le hr (continuousOn_const.add (continuousOn_const.mul hBc)) hbound
  change ‖∮ z in C(a,r), f z ^ 2‖ ≤
    2*π*r*circleAverage (fun z => 2*e^2 + 2*S*B z) a r at hmain
  have hav : circleAverage (fun z => 2*e^2 + 2*S*B z) a r =
      2*e^2 + 2*S*circleAverage B a r := by
    have hiB : CircleIntegrable (fun z => 2*S*B z) a r :=
      (continuousOn_const.mul hBc).circleIntegrable hr.le
    have ha := circleAverage_fun_add (circleIntegrable_const (2*e^2) a r) hiB
    change circleAverage (fun z => 2*e^2 + 2*S*B z) a r =
      circleAverage (fun _ => 2*e^2) a r + circleAverage (fun z => 2*S*B z) a r at ha
    rw [ha, circleAverage_const]
    congr 1
    simpa only [smul_eq_mul] using
      (circleAverage_fun_smul (a := 2*S) (f := B) (c := a) (R := r))
  rw [hav] at hmain
  have hSb : S^2 ≤ K * (s.card : ℝ)^3/R^3 := hS
  have hb := mul_le_mul_of_nonneg_left hB hS0
  have heR := mul_le_mul_of_nonneg_right hrR.le (sq_nonneg e)
  have hn0 : 0 ≤ (s.card : ℝ)^3/R^3 := by positivity
  have hRe : 0 ≤ R*e^2 := by positivity
  calc
    ‖∮ z in C(a,r), f z ^ 2‖ ≤ 4*π*(r*e^2 + S^2) := by
      have hbπ := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4*π)
      nlinarith only [hmain, hbπ]
    _ ≤ 4*π*(R*e^2 + K*((s.card : ℝ)^3/R^3)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [mul_div_assoc] using add_le_add heR hSb
    _ ≤ 4*π*(1+K)*(R*e^2 + (s.card : ℝ)^3/R^3) := by
      rw [mul_assoc (4*π) (1+K)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg hK.le hRe]

end Circle

-- 三个偏心圆覆盖上半圆环。用留数和控制零点数，将次二次界改进到线性界，进而得到有限性。
namespace Count

open scoped Real
open Finset

def Select (C : ℝ) := ∀ (s : Finset ℂ) (a : ℂ) (R e : ℝ), 0 < R → 0 < e →
    ∀ f : ℂ → ℂ,
    (∀ z ∈ closedBall a R, z ∉ s → ‖f z‖ ≤ e + ∑ p ∈ s, (‖z-p‖ ^ 2)⁻¹) →
    ∃ r : ℝ, 4*R/5 < r ∧ r < 9*R/10 ∧ (∀ z ∈ sphere a r, z ∉ s) ∧
      ‖∮ z in C(a,r), f z ^ 2‖ ≤ C * (R*e^2 + (s.card : ℝ)^3/R^3)
def Residue (v : ℂ → ℂ) := ∀ (a : ℂ) {r : ℝ}, 0 < r → ∀ s : Finset ℂ,
    (∀ z : ℂ, z ∈ s ↔ dist z a < r ∧ v z = 0) → (∀ z ∈ sphere a r, v z ≠ 0) →
    (∮ z in C(a,r), V2 v z ^ 2) = (2 * (Real.pi : ℂ) * I) * (∑ p ∈ s, -p / 8)
def Control (v : ℂ → ℂ) (Z : ℝ → Finset ℂ) :=
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ((Z (4*R)).card : ℝ) ≤ ε * R^2 ∧
    ∀ z : ℂ, ‖z‖ ≤ 2*R → v z ≠ 0 → ‖V2 v z + ∑ p ∈ Z (4*R), ((z-p)^2)⁻¹‖ ≤ ε

set_option maxHeartbeats 800000 in
lemma csize (s : Finset ℂ) :
    ‖(2 * (Real.pi : ℂ) * I) * (∑ p ∈ s, -p / 8)‖ = π / 4 * ‖∑ p ∈ s, p‖ := by
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  simp [abs_of_pos Real.pi_pos]
  ring

set_option maxHeartbeats 800000 in
lemma mass (s : Finset ℂ) (a : ℂ) (R : ℝ) (ha : ‖a‖ = R)
    (hs : ∀ z ∈ s, dist z a ≤ 9*R/10) :
    (s.card : ℝ)*R/10 ≤ ‖∑ p ∈ s, p‖ := by
  have h := norm_sum_le_of_le s (f := fun z => z - a) (n := fun _ => 9*R/10)
    (fun z hz => by simpa [dist_eq_norm] using hs z hz)
  rw [sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
  have l := norm_sub_norm_le (s.card • a) (∑ p ∈ s, p)
  rw [norm_sub_rev, nsmul_eq_mul, norm_mul, Complex.norm_natCast, ha] at l
  linarith

set_option maxHeartbeats 800000 in
lemma cover (p : ℂ) {R : ℝ} (hp : 0 < p.im) (h₁ : R/2 < ‖p‖) (h₂ : ‖p‖ ≤ R) :
    dist p (R : ℂ) < 4*R/5 ∨ dist p (-(R : ℂ)) < 4*R/5 ∨ dist p (R * I) < 4*R/5 := by
  have hr : 0 < R := by linarith [norm_nonneg p]
  have eq : ‖p‖^2 = p.re^2 + p.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have aux (a : ℂ) (h : (p.re-a.re)^2 + (p.im-a.im)^2 ≤ ‖p‖^2+R^2-1.4*‖p‖*R) :
      dist p a < 4*R/5 := by
    rw [dist_eq_norm]
    have ea : ‖p-a‖^2 = (p.re-a.re)^2 + (p.im-a.im)^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im]; ring
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ ‖p‖-0.4*R by linarith), norm_nonneg (p-a)]
  by_cases h : 0.7*‖p‖ ≤ p.re
  · left; apply aux; simp; nlinarith [mul_le_mul_of_nonneg_right h hr.le]
  by_cases j : 0.7*‖p‖ ≤ -p.re
  · right; left; apply aux; simp; nlinarith [mul_le_mul_of_nonneg_right j hr.le]
  have k : 0.7*‖p‖ ≤ p.im := by
    by_contra! hk
    nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge h)) (sub_pos.mpr (lt_of_not_ge j))]
  right; right; apply aux; simp; nlinarith [mul_le_mul_of_nonneg_right k hr.le]

variable {v : ℂ → ℂ} {Z : ℝ → Finset ℂ} {C : ℝ}

set_option maxHeartbeats 800000 in
lemma pack (hz : ∀ R, Zeros v R (Z R)) (hsel : Select C) (hres : Residue v)
    (R e : ℝ) (hr : 0 < R) (he : 0 < e)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 2*R → v z ≠ 0 → ‖V2 v z + ∑ p ∈ Z (4*R), ((z-p)^2)⁻¹‖ ≤ e)
    (a : ℂ) (ha : ‖a‖ = R) :
    ∃ t : Finset ℂ, (∀ z : ℂ, dist z a < 4*R/5 → v z = 0 → z ∈ t) ∧
      (t.card : ℝ) ≤ 40*C*(e^2 + ((Z (4*R)).card : ℝ)^3/R^4) := by
  classical
  have hr' : 0 < R^4 := by positivity
  have bound (z : ℂ) (h : dist z a ≤ R) : ‖z‖ ≤ 2*R := by
    rw [dist_eq_norm] at h
    linarith [norm_sub_norm_le z a]
  obtain ⟨r, h₁, h₂, h₃, h₄⟩ := hsel (Z (4*R)) a R e hr he (V2 v) (by
    intro z h hz'
    have hu := bound z (mem_closedBall.mp h)
    have hn : v z ≠ 0 := fun H => hz' ((hz _ z).mpr ⟨by linarith, H⟩)
    have hi := norm_sum_le (Z (4*R)) (fun p => ((z-p)^2)⁻¹)
    simp only [norm_inv, norm_pow] at hi
    have h0 := norm_sub_le (V2 v z + ∑ p ∈ Z (4*R), ((z-p)^2)⁻¹) (∑ p ∈ Z (4*R), ((z-p)^2)⁻¹)
    rw [add_sub_cancel_right] at h0
    exact h0.trans (add_le_add (hb z hu hn) hi))
  let t := (Z (4*R)).filter (fun z => dist z a < r)
  have ht (z : ℂ) : z ∈ t ↔ dist z a < r ∧ v z = 0 := by
    simp only [t, mem_filter, hz _ z]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by linarith [bound z (by linarith [h.1])], h.2⟩, h.1⟩⟩
  have hne (z : ℂ) (h : z ∈ sphere a r) : v z ≠ 0 := by
    intro h0
    apply h₃ z h
    apply (hz _ z).mpr
    rw [mem_sphere] at h
    exact ⟨by linarith [bound z (by linarith)], h0⟩
  rw [hres a (by linarith) t ht hne, csize] at h₄
  have hmass := mass t a R ha fun z h => ((ht z).mp h).1.le.trans h₂.le
  refine ⟨t, fun z h h0 => (ht z).mpr ⟨h.trans h₁, h0⟩, ?_⟩
  apply le_of_mul_le_mul_right _ hr
  rw [show 40*C*(e^2 + ((Z (4*R)).card : ℝ)^3/R^4)*R =
    40*(C*(R*e^2 + ((Z (4*R)).card : ℝ)^3/R^3)) by field_simp]
  nlinarith [Real.pi_gt_three, norm_nonneg (∑ p ∈ t, p)]

set_option maxHeartbeats 800000 in
lemma annulus (hv : SimpleV v) (hz : ∀ R, Zeros v R (Z R)) (hsel : Select C)
    (hres : Residue v) (hc : Control v Z) (e : ℝ) (he : 0 < e) :
    ∀ᶠ R : ℝ in atTop,
      ((Z (4*R)).card : ℝ) ≤ e*R^2 ∧
      ((Z R).card : ℝ) ≤ ((Z (R/2)).card : ℝ) +
        120*C*(e^2 + ((Z (4*R)).card : ℝ)^3/R^4) := by
  classical
  filter_upwards [hc e he, eventually_gt_atTop (0:ℝ)] with R h hr
  refine ⟨h.1, ?_⟩
  have H := pack hz hsel hres R e hr he h.2
  obtain ⟨a,ha,ha'⟩ := H (R : ℂ) (by simp [abs_of_pos hr])
  obtain ⟨b,hb,hb'⟩ := H (-(R : ℂ)) (by simp [abs_of_pos hr])
  obtain ⟨d,hd,hd'⟩ := H ((R : ℂ)*I) (by simp [abs_of_pos hr])
  have hs : Z R ⊆ Z (R/2) ∪ a ∪ b ∪ d := by
    intro z hz'
    simp only [Finset.mem_union]
    obtain ⟨hR, hvz⟩ := (hz R z).mp hz'
    by_cases hl : ‖z‖ ≤ R / 2
    · exact .inl (.inl (.inl ((hz _ z).mpr ⟨hl, hvz⟩)))
    rcases cover z (hv.2 z hvz).1 (lt_of_not_ge hl) hR with e|e|e
    · exact .inl (.inl (.inr (ha z e hvz)))
    · exact .inl (.inr (hb z e hvz))
    · exact .inr (hd z e hvz)
  have hnat : (Z R).card ≤ (Z (R/2)).card + a.card + b.card + d.card := by
    have h1 := card_union_le (Z (R/2)) a
    have h2 := card_union_le (Z (R/2) ∪ a) b
    have h3 := card_union_le (Z (R/2) ∪ a ∪ b) d
    have h4 := Finset.card_le_card hs
    omega
  have hc' : ((Z R).card : ℝ) ≤ ((Z (R/2)).card : ℝ) + a.card + b.card + d.card := by
    exact_mod_cast hnat
  linarith

set_option maxHeartbeats 800000 in
lemma eventual_step (hv : SimpleV v) (hz : ∀ R, Zeros v R (Z R)) (hsel : Select C)
    (hC : 0 < C) (hres : Residue v) (hc : Control v Z) :
    ∀ᶠ R : ℝ in atTop,
      ((Z R).card : ℝ) ≤ ((Z (R/2)).card : ℝ) + 1 + ((Z (4*R)).card : ℝ)/100 := by
  let e := Real.sqrt (1/(12000*C))
  have he : 0 < e := by unfold e; positivity
  have he' : 120*C*e^2 = 1/100 := by
    unfold e
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    <;> ring
  filter_upwards [annulus hv hz hsel hres hc e he, eventually_gt_atTop (0:ℝ)] with R h hr
  let n : ℝ := (Z (4*R)).card
  have hn : 0 ≤ n := by unfold n; positivity
  have hn' : n^3/R^4 ≤ e^2*n := by
    rw [div_le_iff₀ (by positivity)]
    have h0 : n ≤ e*R^2 := h.1
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn h0 2) hn]
  have hh := mul_le_mul_of_nonneg_left hn' (show 0 ≤ 120*C by positivity)
  have hh' : 120*C*(e^2+n^3/R^4) ≤ 1+n/100 := by
    rw [mul_add, he']
    rw [← mul_assoc, he'] at hh
    linarith
  exact h.2.trans (by dsimp [n] at hh'; linarith)

set_option maxHeartbeats 800000 in
lemma linearGrowth (hv : SimpleV v) (hz : ∀ R, Zeros v R (Z R)) (hsel : Select C)
    (hC : 0 < C) (hres : Residue v) (hc : Control v Z) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ R : ℝ, 1 ≤ R → ((Z R).card : ℝ) ≤ A*R := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((eventual_step hv hz hsel hC hres hc).and (hc 1 one_pos))
  let T := max 2 (4*B)
  let A : ℝ := ((Z T).card : ℝ)+4
  have ha : 4 ≤ A := by unfold A; simp
  have small (R : ℝ) (hr : 1 ≤ R) (hR : R ≤ T) :
      ((Z R).card : ℝ) ≤ A*R := by
    have hsub : Z R ⊆ Z T := fun p hp => (hz _ _).mpr
      ⟨((hz _ _).mp hp).1.trans hR, ((hz _ _).mp hp).2⟩
    have hle : ((Z R).card : ℝ) ≤ ((Z T).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have : ((Z T).card : ℝ) ≤ A := by unfold A; linarith
    nlinarith
  have step (j : ℕ) (R : ℝ) (hr : 1 ≤ R) :
      ((Z R).card : ℝ) ≤ A*R+(1/2:ℝ)^j*R^2 := by
    induction j generalizing R with
    | zero =>
      rw [pow_zero]
      by_cases hR : R ≤ T
      · linarith [small R hr hR, sq_nonneg R]
      have h' := (hB (R/4) (by linarith [show 4*B ≤ T from le_max_right _ _, lt_of_not_ge hR])).2.1
      rw [show 4*(R/4)=R by ring] at h'
      nlinarith
    | succ j ih =>
      by_cases hR : R ≤ T
      · exact (small R hr hR).trans (le_add_of_nonneg_right (by positivity))
      have ht := lt_of_not_ge hR
      have h2 : 2 ≤ T := le_max_left _ _
      have h' := (hB R (by linarith [show 4*B ≤ T from le_max_right _ _])).1
      rw [pow_succ]
      have h0 := ih (R/2) (by linarith)
      have h1 := ih (4*R) (by linarith)
      have h2' : 0 ≤ (1/2:ℝ)^j*R^2 := by positivity
      have h3 : 4 ≤ A*R := by nlinarith
      linarith
  refine ⟨A, by linarith, fun R hr => ?_⟩
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (R^2)).const_add (A*R)
  rw [zero_mul, add_zero] at h
  exact ge_of_tendsto h (Eventually.of_forall fun j => step j R hr)

set_option maxHeartbeats 800000 in
lemma finiteZeros (hv : SimpleV v) (hz : ∀ R, Zeros v R (Z R)) (hsel : Select C)
    (hC : 0 < C) (hres : Residue v) (hc : Control v Z) :
    ∃ s : Finset ℂ, ∀ z : ℂ, z ∈ s ↔ v z = 0 := by
  classical
  obtain ⟨A,ha,hA⟩ := linearGrowth hv hz hsel hC hres hc
  let e := Real.sqrt (1/(480*C))
  have he : 0 < e := by unfold e; positivity
  have he' : 120*C*e^2 = 1/4 := by
    unfold e
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    <;> ring
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((annulus hv hz hsel hres hc e he).and
    ((eventually_ge_atTop (1:ℝ)).and (eventually_gt_atTop (480*C*(4*A)^3))))
  have sub (R : ℝ) (hR : B ≤ R) : Z R ⊆ Z (R/2) := by
    obtain ⟨⟨_,h⟩,hr,hu⟩ := hB R hR
    have hn := hA (4*R) (by linarith)
    have h0 : 120*C*(((Z (4*R)).card : ℝ)^3/R^4) < 1/4 := by
      have hk := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) hn 3
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ 120*C by positivity),
        mul_lt_mul_of_pos_right hu (show 0 < R^3 by positivity)]
    rw [mul_add, he'] at h
    have h1 : ((Z R).card : ℝ) < ((Z (R/2)).card : ℝ) + 1 := by linarith
    have h2 : (Z R).card < (Z (R/2)).card + 1 := by exact_mod_cast h1
    have hsub : Z (R/2) ⊆ Z R := fun z h' => (hz _ _).mpr
      ⟨by linarith [((hz _ _).mp h').1], ((hz _ _).mp h').2⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm.subset
  refine ⟨Z B, fun z => ⟨fun h => ((hz _ _).mp h).2, fun h => ?_⟩⟩
  by_contra hn
  have hB' := (hB B le_rfl).2.1
  have hb : B < ‖z‖ := lt_of_not_ge fun h' => hn ((hz _ _).mpr ⟨h',h⟩)
  have down (n : ℕ) : z ∈ Z ((1/2:ℝ)^n * ‖z‖) := by
    induction n with
    | zero => simpa using (hz ‖z‖ z).mpr ⟨le_rfl,h⟩
    | succ n ih =>
      rw [pow_succ, mul_right_comm, ← div_eq_mul_one_div]
      exact sub _ (hb.le.trans ((hz _ _).mp ih).1) ih
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const ‖z‖
  have hle := ge_of_tendsto lim (Eventually.of_forall fun n => ((hz _ _).mp (down n)).1)
  linarith

set_option maxHeartbeats 800000 in
lemma noZeros (hv : SimpleV v) (hz : ∀ R, Zeros v R (Z R)) (hsel : Select C)
    (hC : 0 < C) (hres : Residue v) (hc : Control v Z) : ∀ z, v z ≠ 0 := by
  classical
  obtain ⟨s,hs⟩ := finiteZeros hv hz hsel hC hres hc
  obtain ⟨B,hB⟩ := s.finite_toSet.isBounded.subset_closedBall (0:ℂ)
  have hbound (p : ℂ) (hp : p ∈ s) : ‖p‖ ≤ B := by
    simpa using mem_closedBall.mp (hB hp)
  have hfar (z : ℂ) (hn : z ∉ s) :
      ‖V2 v z + ∑ p ∈ s, ((z-p)^2)⁻¹‖ ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro e he
    obtain ⟨R,hR,hr⟩ := ((hc e he).and (eventually_ge_atTop (max ‖z‖ B))).exists
    have h1 : ‖z‖ ≤ R := (le_max_left _ _).trans hr
    have h2 : B ≤ R := (le_max_right _ _).trans hr
    have h0 := norm_nonneg z
    have eS : Z (4*R) = s := Finset.ext fun p => by
      rw [hz, hs]
      exact ⟨And.right,fun h => ⟨by linarith [hbound p ((hs p).mpr h)],h⟩⟩
    rw [zero_add, ← eS]
    exact hR.2 z (by linarith) (mt (hs z).mpr hn)
  intro z hz0
  have him : 0 < (∑ p ∈ s, p).im := by
    rw [im_sum]
    exact Finset.sum_pos (fun p hp => (hv.2 p ((hs p).mp hp)).1) ⟨z, (hs z).mpr hz0⟩
  have hpos : 0 < π / 4 * ‖∑ p ∈ s, p‖ := by
    have hn : (∑ p ∈ s, p) ≠ 0 := by intro he; simp [he] at him
    positivity
  have lim : Tendsto (fun R : ℝ => C * (R⁻¹ + (s.card:ℝ)^3 / R^3)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ) |>.add
      (tendsto_const_nhds (x := (s.card:ℝ)^3) |>.div_atTop (tendsto_pow_atTop (by decide : 3 ≠ 0)))).const_mul C
  obtain ⟨R,hl,hr,hR⟩ := ((lim.eventually (gt_mem_nhds hpos)).and
    ((eventually_gt_atTop (0:ℝ)).and (eventually_gt_atTop (2*B)))).exists
  obtain ⟨r,h1,h2,h3,h4⟩ := hsel s 0 R R⁻¹ hr (by positivity) (V2 v) (by
    intro w _ hw
    have h0 := norm_le_zero_iff.mp (hfar w hw)
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
    have hi := norm_sum_le s (fun p => ((w-p)^2)⁻¹)
    simp only [norm_inv, norm_pow] at hi
    exact hi.trans (le_add_of_nonneg_left (by positivity)))
  have ht (w : ℂ) : w ∈ s ↔ dist w 0 < r ∧ v w = 0 := by
    rw [dist_zero_right]
    exact ⟨fun h => ⟨by linarith [hbound w h], (hs w).mp h⟩, fun h => (hs w).mpr h.2⟩
  rw [hres 0 (by linarith) s ht (fun w hw => mt (hs w).mpr (h3 w hw)), csize,
    show R*R⁻¹^2=R⁻¹ by field_simp] at h4
  exact (not_lt_of_ge h4) hl

end Count

-- 组合边界迹、微分方程和无零点的解析延拓。
namespace Assemble

open scoped Real
lemma isOpen_up : IsOpen Up := isOpen_lt continuous_const continuous_im

theorem linear (hc : Construct) : SolveLinear := by
  intro A ha hd b hb
  obtain ⟨Y,hY,hD,hE⟩ := hc A ha hd b
  refine ⟨Y,Flow.solution_of_integral_eq ha hY hb hE ?_⟩
  intro z hz
  have hn : z ≠ 0 := by intro he; simp [he,Up] at hz
  have hy := (hD.differentiableAt (isOpen_up.mem_nhds hz)).hasDerivAt
  have hr : HasDerivAt (fun t : ℝ => t • z) z 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const z
  have hyy : HasDerivAt Y (deriv Y z) ((fun t : ℝ => t • z) 1) := by simpa using hy
  have h1 := (hyy.scomp 1 hr).hasDerivWithinAt (s := Icc 0 1)
  have h2 := Flow.radial_deriv_of_integral_eq ha hY hE z (show 0 ≤ z.im from le_of_lt hz) 1 (by simp)
  have h3 := (uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1) 1 (by simp)).eq_deriv _ h1 h2
  simp only [one_smul] at h3
  rw [← smul_right_injective Vec hn h3]
  exact hy

theorem complete (f g : ℝ → ℂ) (P Q U V v : ℂ → ℂ) (sp : Splits f g P Q U V)
    (hv : SimpleV v) (hn : ∀ z, v z ≠ 0) (he : ∀ z ∈ ClosedDown, v z = Complex.exp (Q z)) :
    HasExtension f 1 := by
  rcases sp with ⟨_, _, _, hu, _, _, hP, _, hd, hur, hvr⟩
  have hp : DifferentiableOn ℂ P Up := fun z hz => (hP z hz).differentiableAt.differentiableWithinAt
  have hU : DifferentiableOn ℂ U Up := (hp.deriv isOpen_up).congr fun z hz => (hP z hz).deriv.symm
  have hV : Differentiable ℂ (fun z => deriv v z / v z) := hv.1.deriv.div hv.1 hn
  refine ⟨fun z => -2*I*(U z - deriv v z / v z), ?_, ?_, ?_⟩
  · simp only [one_mul]
    exact continuousOn_const.mul (hu.sub hV.continuous.continuousOn)
  · simp only [one_mul]
    exact fun z hz => differentiableAt_const _ |>.mul
      ((hU.differentiableAt (isOpen_up.mem_nhds hz)).sub (hV z))
  · intro x
    have hq : HasDerivAt (fun t : ℝ => v t) (Complex.exp (Q x) * V x) x := by
      apply (hd x).cexp.congr_of_eventuallyEq
      exact Eventually.of_forall fun t => he t (by simp [ClosedDown])
    have eq := (hv.1 x).hasDerivAt.comp_ofReal.unique hq
    dsimp only
    rw [eq, he _ (by simp [ClosedDown]), mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), hur, hvr]
    linear_combination -f x * Complex.I_sq

def Value (f g : ℝ → ℂ) (s : ℝ) (x : ℝ) := (π:ℂ)*g (s*x) - s*(π:ℂ)*I*f (s*x)

lemma traces (f g L : ℝ → ℂ) (A : ℂ → ℂ) (hf : Continuous f)
    (hc : Center f g L) (hfix : Fixed f g L) (ha : Approx f A)
    (s : ℝ) (hs : s=1 ∨ s= -1) :
    Trace (fun z => A (s*z)) (Value f g s) := by
  intro x
  obtain ⟨B,hB,hE,hT⟩ := ha (s*x)
  have h0 : Tendsto (fun t : ℝ => ((s*x:ℝ):ℂ) + ((s*t:ℝ):ℂ)*I) (𝓝[>] (0:ℝ)) (𝓝 (↑(s*x))) := by
    have ht : Continuous (fun t : ℝ => ((s*x:ℝ):ℂ) + ((s*t:ℝ):ℂ)*I) := by fun_prop
    simpa using (ht.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  have h := (Jump.jump _ hf (s*x) _ (hc _).1 s hs).add (hB.tendsto.comp h0)
  rw [← tendsto_nhds_unique (hfix _) hT, show L (s*x) - s*(π:ℂ)*I*f (s*x) +
    ((π:ℂ)*g (s*x) - L (s*x)) = Value f g s x by unfold Value; ring] at h
  refine h.congr' ?_
  filter_upwards [h0.eventually hE, self_mem_nhdsWithin] with t he ht
  have ht' : 0 < t := ht
  have hs' : s ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  have he' := he (by simpa [Away] using mul_ne_zero hs' ht'.ne')
  dsimp [Function.comp] at *
  rw [← he']
  congr 1
  push_cast
  ring

def Both (f g : ℝ → ℂ) (F A : ℂ → ℂ) := ∀ s : ℝ, s = 1 ∨ s = -1 →
    Edge (fun z => s * F (s*z)) (fun z => A (s*z)) (Value f g s)

theorem getBoth (f g : ℝ → ℂ) (F A : ℂ → ℂ) (hr : Raw f F A) (hf : Continuous f)
    (hg : Continuous g)
    (ht : ∀ s : ℝ, s = 1 ∨ s = -1 → Trace (fun z => A (s*z)) (Value f g s))
    (hs : ∀ s : ℝ, s = 1 ∨ s = -1 → Slow (fun z => A (s*z))) : Both f g F A := by
  intro s h
  have hd (z : ℂ) (hz : z ∈ Up) : HasDerivAt (fun w => s * F (s*w)) (A (s*z)) z := by
    have hz' : 0 < z.im := hz
    have hn : Away (s*z) := by
      have hs0 : s ≠ 0 := by rcases h with rfl|rfl <;> norm_num
      simpa [Away] using mul_ne_zero hs0 hz'.ne'
    have d := ((hr.2.1 _ hn).comp z ((hasDerivAt_id' z).const_mul (s:ℂ))).const_mul (s:ℂ)
    convert! d using 1
    rcases h with rfl|rfl <;> simp
  exact EdgeC.boundary _ _ _ hd (by unfold Value; fun_prop) (EdgeD.boundary _ _ _ hd (ht s h) (hs s h))

theorem splitBoth (f g : ℝ → ℂ) (F A : ℂ → ℂ) (hr : Raw f F A) (hb : Both f g F A) :
    ∃ P Q U V : ℂ → ℂ, Splits f g P Q U V := by
  obtain ⟨p,u,hp,hu,hpc,huc,_,hur⟩ := hb 1 (Or.inl rfl)
  obtain ⟨q,w,hq,hw,hqc,hwc,hqr,hwr⟩ := hb (-1) (Or.inr rfl)
  simp only [ofReal_neg, ofReal_one, neg_mul, one_mul] at hp hu hq hw
  let d := (4:ℂ)*(π:ℂ)
  have hd : d ≠ 0 := by unfold d; exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hd' : 1 ≤ ‖d‖ := by
    simp [d,abs_of_pos Real.pi_pos]
    <;> linarith [Real.pi_gt_three]
  have hnorm (a : ℂ) : ‖-a/d‖ ≤ ‖a‖ := by
    rw [norm_div, norm_neg]
    exact div_le_self (norm_nonneg _) hd'
  have hm : MapsTo (fun z : ℂ => -z) ClosedDown ClosedUp := by
    intro z hz
    simpa [ClosedUp] using (show z.im ≤ 0 from hz)
  have ho : IsOpen Down := isOpen_lt continuous_im continuous_const
  have hreal (x : ℝ) : HasDerivAt (fun t : ℝ => q (-(t:ℂ)) / d) (-w (-(x:ℂ)) / d) x := by
    have h := (hqr (-x)).scomp x (hasDerivAt_id' x).neg
    simp only [← ofReal_neg, hwr]
    simpa [Function.comp_def] using h.div_const d
  refine ⟨fun z => -p z/d, fun z => q (-z)/d, fun z => -u z/d, fun z => -w (-z)/d,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hreal, ?_, ?_⟩
  · intro ε hε
    filter_upwards [hr.1 ε hε] with R hR
    intro z hz h
    rw [hp (show z ∈ Up from h)]
    exact (hnorm _).trans (by simpa only [abs_of_pos h] using hR z hz h.ne')
  · intro ε hε
    filter_upwards [hr.1 ε hε] with R hR
    intro z hz h
    have h' : -z ∈ Up := by simpa [Up] using h
    simp only [Complex.norm_exp, hq h', neg_neg]
    apply Real.exp_le_exp.mpr
    exact (re_le_norm _).trans ((hnorm _).trans (by simpa only [abs_of_neg h] using hR z hz h.ne))
  · exact hpc.neg.div_const d
  · exact huc.neg.div_const d
  · exact (hqc.comp continuous_neg.continuousOn hm).div_const d
  · exact (hwc.comp continuous_neg.continuousOn hm).neg.div_const d
  · intro z hz
    dsimp only
    simp only [hu hz]
    have h : HasDerivAt p (A z) z :=
      (hr.2.1 z (show 0 < z.im from hz).ne').congr_of_eventuallyEq (hp.eventuallyEq_of_mem (isOpen_up.mem_nhds hz))
    exact h.neg.div_const d
  · intro z hz
    have h' (a : ℂ) (ha : a ∈ Down) : -a ∈ Up := by simpa [Up] using (show a.im < 0 from ha)
    simp only [hw (h' z hz), neg_neg]
    apply HasDerivAt.div_const
    apply (hr.2.1 z (show z.im < 0 from hz).ne).neg.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hz] with a ha
    simp only [hq (h' a ha), neg_neg, Pi.neg_apply]
  · intro x
    dsimp only
    rw [hur]
    simp only [Value, one_mul, ofReal_one]
    unfold d
    have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    <;> ring
  · intro x
    dsimp only
    rw [← ofReal_neg, hwr]
    simp only [Value, neg_mul, one_mul, ofReal_neg, ofReal_one, neg_neg]
    unfold d
    have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    <;> ring

end Assemble

-- 将对称主值条件转化为两个闭半平面上连续的解析分量。
theorem decomposition (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hh : IsHilbertTransform f g) : ∃ P Q U V : ℂ → ℂ, Splits f g P Q U V := by
  obtain ⟨L,hL⟩ := Cut.centered f g hf hh
  obtain ⟨hfix,G,hd,hgr⟩ := Shift.fixed f g L hf hL
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hm := IBP.moments f g L G hf hd hgr hfix
  have ht := TailsG.tails G hG hgr hm
  obtain ⟨F,hF,hl⟩ := LimG.limit G hG ht
  have ha := IBP.approx f G F hf hd hgr hl
  have hr : Raw f F (deriv F) :=
    ⟨GrowF.grow G F hG hgr ht hl, fun z hz => (hF z hz).hasDerivAt, ha⟩
  exact Assemble.splitBoth f g F (deriv F) hr (Assemble.getBoth f g F (deriv F) hr hf hg
    (Assemble.traces f g L (deriv F) hf hL hfix ha)
    (SlowD.slow f F (deriv F) hf hr))

-- 所有零点都位于上半平面。计数界先排除无穷多个零点，再由留数和排除有限非空情形。
theorem nonvanishing (v P : ℂ → ℂ) (k : ℂ) (hv : SimpleV v) (he : RatioEq v P k)
    (hg : SmallV v) : ∀ z, v z ≠ 0 := by
  choose Z hZ using Disk.zeros v hv
  obtain ⟨C, hC, hsel⟩ := Circle.select Rat.pick
  have hc : Count.Control v Z := by
    intro ε hε
    filter_upwards [Disk.bounds v hv hg ε hε] with R hR
    exact hR _ (hZ _)
  exact Count.noZeros hv hZ hsel hC (Res.residue v P k hv he) hc

theorem upper (f g : ℝ → ℂ) (c : ℂ) (h : IsSimilaritySolution f g c) : HasExtension f 1 := by
  obtain ⟨P,Q,U,V,sp⟩ := decomposition f g h.1 h.2.2.1.continuous h.2.1
  have hs := Assemble.linear (Pic.construct RayH.radial)
  obtain ⟨v,hv,he,hl,hq⟩ := Glue.entire Mora.mor hs f g c P Q U V h sp
  have hg := Maxi.small v hv hl (Lift.vertical v P (I*c/4) hv he sp.1)
  exact Assemble.complete f g P Q U V v sp hv (nonvanishing v P _ hv he hg) hq

end BO

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_132497.main) := by
  rintro ⟨f, g, c, h, hn, _⟩
  exact hn (BO.upper f g c h)
