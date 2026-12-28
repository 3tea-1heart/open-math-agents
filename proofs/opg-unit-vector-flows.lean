import OMAStatements.S_opg_unit_vector_flows
import Mathlib

/-
无桥图的单位向量流

把每条边的两个端点分别赋予单位纯虚四元数。目标是让同一条边上的两个
向量互为相反数，并使每个顶点处的向量和为零。若做不到，紧致性给出一个
一致的正下界。gap 将这个下界转化为单位四元数球面上每轮都能节省的弧长。

另一方向用整数环流给每条边加权。对沿边的折线路径族构造一个同伦不变量，
它是形式多项式某个系数的积分。初始时每条边走过若干独立的半圆，不变量
非零。变形后若总弧长太小，该系数必为零。最后迭代上述变形，使节省的
长度超过端点误差，得到矛盾。
-/

noncomputable section
open Set
open scoped RealInnerProductSpace Quaternion Topology
open OMA.S_opg_unit_vector_flows Real NormedSpace
namespace UnitFlow
abbrev D := {q : ℍ // q.re = 0 ∧ ‖q‖ = 1}
instance : CompactSpace D := by
  apply isCompact_iff_compactSpace.mp
  have h : IsCompact (Metric.sphere (0 : ℍ) 1) := isCompact_sphere _ _
  change IsCompact {q : ℍ | q.re = 0 ∧ ‖q‖ = 1}
  simpa [Metric.sphere, Set.ofPred_and] using
    h.inter_left (isClosed_eq Quaternion.continuous_re (continuous_const (y := 0)))

def iAxis : ℍ := ⟨0,1,0,0⟩
instance : Nonempty D := ⟨⟨iAxis, rfl, by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']
  norm_num [iAxis]⟩⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (s t : E → V)
abbrev Config (E : Type) := E → D × D

def balance (a : Config E) (v : V) : ℍ :=
  (∑ e ∈ Finset.univ.filter (fun e => s e = v), ((a e).1 : ℍ)) +
  (∑ e ∈ Finset.univ.filter (fun e => t e = v), ((a e).2 : ℍ))

def bend (a : Config E) (e : E) : ℍ := -((a e).1.val + (a e).2.val)

def lowering (r : ℝ) (b : ℍ) (q : D) : ℝ :=
  let u := ‖(1 : ℍ) + r • b‖⁻¹ * ⟪b,q.val⟫
  u * dslope Real.arcsin 0 (r * u)

theorem continuous_lowering_at (b : ℍ) (q : D) :
    ContinuousAt (fun p : ℝ × ℍ × D => lowering p.1 p.2.1 p.2.2) (0, b, q) := by
  have h : ContinuousAt (fun p : ℝ × ℍ × D =>
      ‖(1 : ℍ) + p.1 • p.2.1‖⁻¹ * ⟪p.2.1,p.2.2.val⟫) (0,b,q) := by
    apply ContinuousAt.mul
    · exact ContinuousAt.inv₀ (by fun_prop) (by simp)
    · fun_prop
  refine h.mul (ContinuousAt.comp ?_ (continuous_fst.continuousAt.mul h))
  simp only [zero_mul]
  exact continuousAt_dslope_same.mpr (Real.differentiableAt_arcsin.mpr (by norm_num))

@[simp] theorem lowering_zero (b : ℍ) (q : D) : lowering 0 b q = ⟪b,q.val⟫ := by
  simp [lowering, dslope_same, Real.deriv_arcsin]

def gain (r : ℝ) (a : Config E) : ℝ := ∑ e,
    (lowering r (balance s t a (s e)) (a e).1 +
      lowering r (balance s t a (t e)) (a e).2 +
      lowering r (bend a e) ⟨-(a e).1.val, by simp [(a e).1.property.1, (a e).1.property.2]⟩ +
      lowering r (bend a e) ⟨-(a e).2.val, by simp [(a e).2.property.1, (a e).2.property.2]⟩)

theorem gain_zero (a : Config E) :
    gain s t 0 a = (∑ v, ‖balance s t a v‖ ^ 2) + ∑ e, ‖bend a e‖ ^ 2 := by
  have hf (u : E → V) (f : E → ℍ) :
      (∑ e, ⟪balance s t a (u e),f e⟫) =
      ∑ v, ⟪balance s t a v,∑ e ∈ Finset.univ.filter (fun e => u e = v), f e⟫ := by
    rw [← Finset.sum_fiberwise Finset.univ u]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
  simp only [gain, lowering_zero, Finset.sum_add_distrib]
  rw [add_assoc, hf s, hf t, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [← inner_add_right]
    exact real_inner_self_eq_norm_sq _
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [← inner_add_right, ← neg_add]
    exact real_inner_self_eq_norm_sq _

omit [Fintype V] in
theorem gain_cont (a : Config E) :
    ContinuousAt (fun p : ℝ × Config E => gain s t p.1 p.2) (0,a) := by
  have aux (b : Config E → ℍ) (q : Config E → D)
      (hb : Continuous b) (hq : Continuous q) :
      ContinuousAt (fun p : ℝ × Config E => lowering p.1 (b p.2) (q p.2)) (0,a) :=
    (continuous_lowering_at (b a) (q a)).comp
      (x := (0,a)) (f := fun p : ℝ × Config E => (p.1, b p.2, q p.2)) (by fun_prop)
  unfold gain
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro e _
  refine ((Filter.Tendsto.add ?_ ?_).add ?_).add ?_
  · exact aux (fun x => balance s t x (s e)) (fun x => (x e).1)
      (by unfold balance; fun_prop) (by fun_prop)
  · exact aux (fun x => balance s t x (t e)) (fun x => (x e).2)
      (by unfold balance; fun_prop) (by fun_prop)
  · exact aux (fun x => bend x e)
      (fun x => ⟨-(x e).1.val, by simp [(x e).1.property.1, (x e).1.property.2]⟩)
      (by unfold bend; fun_prop) (by fun_prop)
  · exact aux (fun x => bend x e)
      (fun x => ⟨-(x e).2.val, by simp [(x e).2.property.1, (x e).2.property.2]⟩)
      (by unfold bend; fun_prop) (by fun_prop)

def coords : ℍ →+ EuclideanSpace ℝ (Fin 3) where
  toFun q := !₂[q.imI,q.imJ,q.imK]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp

def Good : Prop := ∃ φ : E → EuclideanSpace ℝ (Fin 3), (∀ e, ‖φ e‖ = 1) ∧
    ∀ v : V, ∑ e ∈ Finset.univ.filter (fun e => t e = v), φ e =
      ∑ e ∈ Finset.univ.filter (fun e => s e = v), φ e

theorem gain_pos (bad : ¬ Good s t) (a : Config E) : 0 < gain s t 0 a := by
  rw [gain_zero]
  by_contra! hn
  have h₁ : (∑ v, ‖balance s t a v‖ ^ 2) = 0 :=
    le_antisymm (by
      have h : 0 ≤ ∑ e, ‖bend a e‖ ^ 2 := by positivity
      linarith) (by positivity)
  have h₂ : (∑ e, ‖bend a e‖ ^ 2) = 0 :=
    le_antisymm (by
      have h : 0 ≤ ∑ v, ‖balance s t a v‖ ^ 2 := by positivity
      linarith) (by positivity)
  have hb (v : V) : balance s t a v = 0 := by
    simpa using (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp h₁ v (Finset.mem_univ _)
  have hd (e : E) : (a e).2.val = -(a e).1.val := by
    have h : (a e).1.val + (a e).2.val = 0 := by
      have hd : bend a e = 0 := by
        simpa using (Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp h₂ e (Finset.mem_univ _)
      exact neg_eq_zero.mp hd
    exact eq_neg_of_add_eq_zero_right h
  apply bad
  refine ⟨fun e => coords (a e).1.val, fun e => ?_, fun v => ?_⟩
  · have hu := (a e).1.property.2
    rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def'] at hu
    simpa [EuclideanSpace.norm_eq, coords, Fin.sum_univ_three, (a e).1.property.1] using hu
  · have h := congrArg coords (hb v)
    simp only [balance, hd, map_sub, map_sum, Finset.sum_neg_distrib, map_zero,
      ← sub_eq_add_neg, sub_eq_zero] at h
    exact h.symm

theorem uniform_gain (bad : ¬ Good s t) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ a : Config E, c < gain s t r a := by
  have hc : Continuous (gain s t 0) := continuous_iff_continuousAt.mpr fun a =>
    (gain_cont s t a).comp (f := fun x => (0,x)) (by fun_prop)
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  let c := gain s t 0 a / 2
  have hp : 0 < c := half_pos (gain_pos s t bad a)
  let U := {p : ℝ × Config E | c < gain s t p.1 p.2}
  have hi : ({0} : Set ℝ) ×ˢ (Set.univ : Set (Config E)) ⊆ interior U := by
    rintro ⟨r,b⟩ ⟨hr,-⟩
    change r = 0 at hr
    subst r
    apply mem_interior_iff_mem_nhds.mpr
    exact (gain_cont s t b).preimage_mem_nhds (lt_mem_nhds
      ((half_lt_self (gain_pos s t bad a)).trans_le (ha (Set.mem_univ b))))
  obtain ⟨u,v,hu,_,h0,hv,huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior hi
  obtain ⟨r,hr,hr'⟩ := (Filter.Eventually.and
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ u from
      mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (h0 rfl)))
    self_mem_nhdsWithin).exists
  exact ⟨r,c,hr',hp,fun b => @interior_subset _ _ U (r,b) (huv ⟨hr,hv (Set.mem_univ b)⟩)⟩


def spin (r : ℝ) (b : ℍ) := normalize ((1 : ℍ) + r • b)

theorem spin_norm (r : ℝ) (b : ℍ) (hb : b.re = 0) : ‖spin r b‖ = 1 := by
  apply norm_normalize
  intro h
  have := congrArg (fun z : ℍ => z.re) h
  simp [hb] at this

theorem cost_eq (r : ℝ) (b : ℍ) (q : D) :
    arccos ⟪spin r b,q.val⟫ = π / 2 - r * lowering r b q := by
  have h : ⟪(1 : ℍ),q.val⟫ = 0 := by simp [Quaternion.inner_def, q.property.1]
  let u := ‖(1 : ℍ) + r • b‖⁻¹ * ⟪b,q.val⟫
  have he : ⟪spin r b,q.val⟫ = r * u := by
    rw [spin, NormedSpace.normalize, real_inner_smul_left, inner_add_left, h, zero_add,
      real_inner_smul_left]
    dsimp [u]
    ring
  rw [he, Real.arccos_eq_pi_div_two_sub_arcsin]
  have hd := sub_smul_dslope Real.arcsin 0 (r * u)
  simp only [sub_zero, Real.arcsin_zero, smul_eq_mul] at hd
  rw [← hd, mul_assoc]
  rfl

def cost (r : ℝ) (a : Config E) (e : E) : ℝ :=
    arccos ⟪spin r (balance s t a (s e)),(a e).1.val⟫ +
    arccos ⟪spin r (balance s t a (t e)),(a e).2.val⟫ +
    arccos ⟪spin r (bend a e),-(a e).1.val⟫ +
    arccos ⟪spin r (bend a e),-(a e).2.val⟫

omit [Fintype V] in
theorem total_cost (r : ℝ) (a : Config E) :
    ∑ e, cost s t r a e = Fintype.card E * (2 * π) - r * gain s t r a := by
  unfold gain
  have h : (Fintype.card E : ℝ) * (2 * π) = ∑ _e : E, 2 * π := by simp
  rw [h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold cost
  rw [cost_eq, cost_eq,
      cost_eq r (bend a e) ⟨-(a e).1.val, by simp [(a e).1.property.1, (a e).1.property.2]⟩,
      cost_eq r (bend a e) ⟨-(a e).2.val, by simp [(a e).2.property.1, (a e).2.property.2]⟩]
  ring

theorem gap (bad : ¬ Good s t) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∀ a : Config E,
      ∑ e, cost s t r a e ≤ Fintype.card E * (2 * π) - δ := by
  obtain ⟨r,c,hr,hc,h⟩ := uniform_gain s t bad
  refine ⟨r,r*c,hr,mul_pos hr hc,fun a => ?_⟩
  rw [total_cost]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (h a).le hr.le) _

section Weights
variable {s t}
def delta (x v : V) : ℤ := if x = v then 1 else 0

variable (s t)
def net (u : E → ℤ) (v : V) : ℤ := ∑ e, u e * (delta (s e) v - delta (t e) v)

omit [Fintype V] in
theorem net_add (u w : E → ℤ) (r : ℤ) (v : V) :
    net s t (fun e => u e + r * w e) v = net s t u v + r * net s t w v := by
  simp only [net, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

variable [DecidableEq E]
def unitWeight (i e : E) : ℤ := if e = i then 1 else 0

omit [Fintype V] in
theorem net_point (i : E) (v : V) :
    net s t (unitWeight i) v = delta (s i) v - delta (t i) v := by
  simp [net, unitWeight, ite_mul]

omit [Fintype V] in
theorem one_cycle (h : Bridgeless s t) (i : E) :
    ∃ w : E → ℤ, w i = 1 ∧ ∀ v, net s t w v = 0 := by
  have walk (x y : V) (p : Relation.ReflTransGen
      (fun a b => ∃ j, j ≠ i ∧ ((s j = a ∧ t j = b) ∨ (s j = b ∧ t j = a))) x y) :
      ∃ u : E → ℤ, u i = 0 ∧ ∀ v, net s t u v = delta x v - delta y v := by
    induction p with
    | refl => exact ⟨fun _ => 0,rfl,fun v => by simp [net]⟩
    | tail _ step ih =>
      obtain ⟨u,hu,hw⟩ := ih
      obtain ⟨j,hj,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ := step
      · refine ⟨fun e => u e + 1 * unitWeight j e, by simp [hu, unitWeight, Ne.symm hj],fun v => ?_⟩
        rw [net_add, net_point, hw, h₁, h₂]
        ring
      · refine ⟨fun e => u e + (-1) * unitWeight j e, by simp [hu, unitWeight, Ne.symm hj],fun v => ?_⟩
        rw [net_add, net_point, hw, h₁, h₂]
        ring
  obtain ⟨u,hu,hw⟩ := walk (s i) (t i) (h i)
  refine ⟨fun e => unitWeight i e + (-1) * u e, by simp [hu,unitWeight],fun v => ?_⟩
  rw [net_add, net_point, hw]
  ring

omit [Fintype V] [DecidableEq E] in
theorem weights (h : Bridgeless s t) :
    ∃ w : E → ℤ, (∀ e, w e ≠ 0) ∧
      ∀ v, ∑ e ∈ Finset.univ.filter (fun e => s e = v), w e =
        ∑ e ∈ Finset.univ.filter (fun e => t e = v), w e := by
  classical
  have aux (l : Finset E) :
      ∃ w : E → ℤ, (∀ e ∈ l, w e ≠ 0) ∧ ∀ v, net s t w v = 0 := by
    induction l using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp,fun v => by simp [net]⟩
    | @insert i l hi ih =>
      obtain ⟨u,hu,hw⟩ := ih
      obtain ⟨w,h₁,h₂⟩ := one_cycle s t h i
      obtain ⟨r,hr⟩ := (Set.finite_range fun e => -u e / w e).exists_notMem
      refine ⟨fun e => u e + r * w e,fun e he hz => ?_,fun v => ?_⟩
      · by_cases hwe : w e = 0
        · have hei : e ≠ i := by rintro rfl; exact one_ne_zero (h₁.symm.trans hwe)
          exact hu e ((Finset.mem_insert.mp he).resolve_left hei) (by simpa [hwe] using hz)
        · have hu : -u e = w e * r := by linarith
          exact hr ⟨e,by dsimp only; rw [hu, Int.mul_ediv_cancel_left _ hwe]⟩
      · simp only [net_add, hw, h₂, mul_zero, add_zero]
  obtain ⟨w,hw,hv⟩ := aux Finset.univ
  refine ⟨w,fun e => hw e (Finset.mem_univ _),fun v => ?_⟩
  simpa [net, delta, mul_sub, Finset.sum_sub_distrib, mul_ite,
    ← Finset.sum_filter, sub_eq_zero] using hv v
end Weights

/- 用分次对合 g 和微分 d 描述多项式微分形式。添加区间变量时，
把形式写成两个多项式，分别表示不含和含有新区间微分的部分。
对后一部分逐项积分得到 sweep，区间的 Stokes 公式由此直接算出。 -/
namespace Forms
open Polynomial

class Calc (A : Type) [Ring A] where
  g : A →+* A
  d : A →+ A
  gg (x : A) : g (g x) = x
  gd (x : A) : g (d x) = -d (g x)
  dd (x : A) : d (d x) = 0
  prod (x y : A) : d (x * y) = d x * y + g x * d y
  even (x y : A) : g x = x → x * y = y * x
  odd (x y : A) : g x = -x → x * y = g y * x
  torsion (x : A) : x + x = 0 → x = 0

export Calc (g d gg gd dd)
variable {A : Type} [Ring A] [Calc A]
@[simp] lemma grade_twice (x : A) : g (g x) = x := gg x
@[simp] lemma grade_diff (x : A) : g (d x) = -d (g x) := gd x
@[simp] lemma diff_twice (x : A) : d (d x) = 0 := dd x
@[simp] theorem d_one : d (1 : A) = 0 := by
  simpa using (Calc.prod (1 : A) 1).symm

instance : Calc ℤ where
  g := RingHom.id _
  d := 0
  gg _ := rfl
  gd _ := by simp
  dd _ := by simp
  prod _ _ := by simp
  even x y _ := mul_comm x y
  odd x y _ := mul_comm x y
  torsion x := by omega

variable {B : Type} [AddCommGroup B]
def pack (f : ℕ → A →+ B) : A[X] →+ B where
  toFun p := p.sum fun n a => f n a
  map_zero' := sum_zero_index _
  map_add' p q := sum_add_index _ _ _ (by simp) (by simp)
omit [Calc A] in
@[simp] lemma pack_mono (f : ℕ → A →+ B) (n : ℕ) (x : A) :
    pack f (monomial n x) = f n x := sum_monomial_index _ _ (by simp)

def liftD : A[X] →+ A[X] :=
  pack fun n => (monomial n).toAddMonoidHom.comp d

@[simp] lemma liftD_mono (n : ℕ) (x : A) :
    liftD (monomial n x) = monomial n (d x) := by simp [liftD]

lemma liftD_coeff (p : A[X]) (n : ℕ) :
    (liftD p).coeff n = d (p.coeff n) := by
  induction p using Polynomial.induction_on' with
  | add => simp [*]
  | monomial m x => by_cases h : m = n <;> simp [coeff_monomial, h]

omit [Calc A] in
lemma poly_comm (p q : A[X]) (u : A →+* A) (h : ∀ i y, p.coeff i * y = u y * p.coeff i) :
    p * q = q.map u * p := by
  induction q using Polynomial.induction_on' with
  | add => simp only [mul_add, add_mul, Polynomial.map_add, *]
  | monomial j y =>
    ext n
    simp only [coeff_mul, map_monomial]
    rw [← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp only [coeff_monomial, Prod.fst_swap, Prod.snd_swap]
    split <;> simp [h]

instance polyCalc : Calc A[X] where
  g := mapRingHom g
  d := liftD
  gg p := by simp [Polynomial.map_map, show (g (A := A)).comp g = RingHom.id _ by ext; simp]
  gd p := by ext; simp [liftD_coeff]
  dd p := by ext; simp [liftD_coeff]
  prod p q := by
    induction p using Polynomial.induction_on' with
    | add h k ih ik =>
      simp only [add_mul, map_add, ih, ik]
      abel
    | monomial i x =>
      induction q using Polynomial.induction_on' with
      | add h k ih ik =>
        simp only [mul_add, map_add, ih, ik]
        abel
      | monomial j y =>
        simp [monomial_mul_monomial, Calc.prod]
  even p q h := by
    have hc (i : ℕ) : g (p.coeff i) = p.coeff i := by
      simpa using congrArg (fun r : A[X] => r.coeff i) h
    simpa using poly_comm p q (RingHom.id _) (fun i y => Calc.even _ y (hc i))
  odd p q h := by
    have hc (i : ℕ) : g (p.coeff i) = -p.coeff i := by
      simpa using congrArg (fun r : A[X] => r.coeff i) h
    exact poly_comm p q g (fun i y => Calc.odd _ y (hc i))
  torsion p h := by
    ext i
    rw [coeff_zero]
    exact Calc.torsion _ (by simpa using congrArg (fun r : A[X] => r.coeff i) h)

@[simp] lemma g_mono (i : ℕ) (x : A) :
    g (monomial i x) = monomial i (g x) := Polynomial.map_monomial _
@[simp] lemma d_mono (i : ℕ) (x : A) :
    d (monomial i x) = monomial i (d x) := liftD_mono i x

@[simp] lemma g_deriv (p : A[X]) : g (derivative p) = derivative (g p) := by
  induction p using Polynomial.induction_on' with
  | add => simp [*]
  | monomial i x => simp [derivative_monomial]

@[simp] lemma d_deriv (p : A[X]) : d (derivative p) = derivative (d p) := by
  induction p using Polynomial.induction_on' with
  | add => simp [*]
  | monomial i x => simp only [derivative_monomial, d_mono, ← nsmul_eq_mul', map_nsmul]


def Interval (A : Type) [Ring A] := A[X] × A[X]

namespace Interval

instance : AddCommGroup (Interval A) := inferInstanceAs (AddCommGroup (A[X] × A[X]))
instance : One (Interval A) := ⟨(1,0)⟩
instance : Mul (Interval A) :=
  ⟨fun x y => (x.1 * y.1, x.2 * y.1 + g x.1 * y.2)⟩

def top (x : Interval A) : A[X] := x.1
def bot (x : Interval A) : A[X] := x.2
lemma ext {x y : Interval A} (h : top x = top y) (k : bot x = bot y) :
    x = y := Prod.ext h k
@[simp] lemma t_zero : top (0 : Interval A) = 0 := rfl
@[simp] lemma b_zero : bot (0 : Interval A) = 0 := rfl
@[simp] lemma t_one : top (1 : Interval A) = 1 := rfl
@[simp] lemma b_one : bot (1 : Interval A) = 0 := rfl
@[simp] lemma t_add (x y : Interval A) : top (x+y) = top x + top y := rfl
@[simp] lemma b_add (x y : Interval A) : bot (x+y) = bot x + bot y := rfl
@[simp] lemma t_neg (x : Interval A) : top (-x) = -top x := rfl
@[simp] lemma b_neg (x : Interval A) : bot (-x) = -bot x := rfl
@[simp] lemma t_sub (x y : Interval A) : top (x-y) = top x - top y := rfl
@[simp] lemma b_sub (x y : Interval A) : bot (x-y) = bot x - bot y := rfl
@[simp] lemma t_mul (x y : Interval A) : top (x*y) = top x * top y := rfl
@[simp] lemma b_mul (x y : Interval A) : bot (x*y) = bot x * top y + g (top x) * bot y := rfl

instance : Ring (Interval A) where
  one_mul x := by apply ext <;> simp
  mul_one x := by apply ext <;> simp
  zero_mul x := by apply ext <;> simp
  mul_zero x := by apply ext <;> simp
  mul_assoc x y z := by apply ext <;> simp [mul_assoc, mul_add, add_mul, add_assoc]
  left_distrib x y z := by apply ext <;> simp [mul_add]; abel
  right_distrib x y z := by apply ext <;> simp [add_mul]; abel

def pair (a b : A[X]) : Interval A := (a,b)
@[simp] theorem t_pair (a b : A[X]) : top (pair a b) = a := rfl
@[simp] theorem b_pair (a b : A[X]) : bot (pair a b) = b := rfl

def flipSign : Interval A →+* Interval A where
  toFun x := pair (g (top x)) (-g (bot x))
  map_zero' := by apply ext <;> simp
  map_one' := by apply ext <;> simp
  map_add' x y := by apply ext <;> simp; abel
  map_mul' x y := by apply ext <;> simp; abel

def diff : Interval A →+ Interval A where
  toFun x := pair (d (top x)) (derivative (top x) - d (bot x))
  map_zero' := by apply ext <;> simp
  map_add' x y := by apply ext <;> simp; abel

@[simp] lemma t_flip (x : Interval A) : top (flipSign x) = g (top x) := rfl
@[simp] lemma b_flip (x : Interval A) : bot (flipSign x) = -g (bot x) := rfl
@[simp] lemma t_diff (x : Interval A) : top (diff x) = d (top x) := rfl
@[simp] lemma b_diff (x : Interval A) : bot (diff x) = derivative (top x) - d (bot x) := rfl

instance : Calc (Interval A) where
  g := flipSign
  d := diff
  gg x := by apply ext <;> simp
  gd x := by apply ext <;> simp
  dd x := by apply ext <;> simp
  prod x y := by
    apply ext <;> simp [Calc.prod, derivative_mul]; noncomm_ring
  even x y h := by
    have he : g (top x) = top x := congrArg top h
    have ho : g (bot x) = -bot x := neg_eq_iff_eq_neg.mp (congrArg bot h)
    apply ext
    · exact Calc.even _ _ he
    · simp only [b_mul, he, Calc.odd _ _ ho, Calc.even _ (bot y) he, add_comm]
  odd x y h := by
    have ho : g (top x) = -top x := by simpa using congrArg top h
    have he : g (bot x) = bot x := by simpa using congrArg bot h
    apply ext
    · exact Calc.odd _ _ ho
    · simp only [b_mul, t_flip, b_flip, gg, ho, Calc.odd _ (bot y) ho,
        Calc.even _ (top y) he, neg_mul, add_comm]
  torsion x h := by
    apply ext
    · exact Calc.torsion _ (congrArg top h)
    · exact Calc.torsion _ (congrArg bot h)


@[simp] theorem t_g (x : Interval A) : top (g x) = g (top x) := rfl
@[simp] theorem b_g (x : Interval A) : bot (g x) = -g (bot x) := rfl
@[simp] theorem t_d (x : Interval A) : top (d x) = d (top x) := rfl
@[simp] theorem b_d (x : Interval A) : bot (d x) = derivative (top x) - d (bot x) := rfl

def incl : A →+* Interval A where
  toFun x := pair (C x) 0
  map_zero' := by apply ext <;> simp
  map_one' := by apply ext <;> simp
  map_add' x y := by apply ext <;> simp
  map_mul' x y := by apply ext <;> simp

def atEnd (b : Bool) : Interval A →+* A where
  toFun x := (top x).eval (if b then 1 else 0)
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    simp only [t_mul]
    unfold Polynomial.eval
    apply eval₂_mul_noncomm
    intro k
    split <;> simp [Commute]

def integrate (l : A →+ ℚ) : A[X] →+ ℚ :=
  pack fun n => {toFun := fun a => l a / (n+1 : ℚ)
                 map_zero' := by simp
                 map_add' := fun a b => by simp [add_div]}

lemma ftc (l : A →+ ℚ) (p : A[X]) :
    integrate l (derivative p) = l (p.eval 1) - l (p.eval 0) := by
  induction p using Polynomial.induction_on' with
  | add _ _ h k => simp only [map_add, eval_add, h, k]; abel
  | monomial i x =>
    cases i with
    | zero => simp [monomial_zero_left]
    | succ n =>
      simp only [integrate, derivative_monomial, Nat.add_sub_cancel, pack_mono, eval_monomial,
        one_pow, zero_pow (Nat.succ_ne_zero n), mul_one, mul_zero, map_zero, sub_zero,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← nsmul_eq_mul', map_nsmul]
      simp [nsmul_eq_mul]
      field_simp

lemma stokes (l : A →+ ℚ) (hl : ∀ a, l (d a) = 0) (x : Interval A) :
    integrate l (bot (d x)) = l (atEnd true x) - l (atEnd false x) := by
  have h (p : A[X]) : integrate l (d p) = 0 := by
    induction p using Polynomial.induction_on' with
    | add => simp [*]
    | monomial i a => simp [integrate, hl]
  rw [b_d, map_sub, h, sub_zero, ftc]
  rfl


@[simp] lemma g_C (x : A) : g (C x) = C (g x) := by rw [← monomial_zero_left, g_mono, monomial_zero_left]
@[simp] lemma d_C (x : A) : d (C x) = C (d x) := by rw [← monomial_zero_left, d_mono, monomial_zero_left]
@[simp] lemma g_X : g (X : A[X]) = X := by rw [X, g_mono, map_one]
@[simp] lemma d_X : d (X : A[X]) = 0 := by rw [X, d_mono, d_one, map_zero]

@[simp] lemma t_incl (x : A) : top (incl x) = C x := rfl
@[simp] lemma b_incl (x : A) : bot (incl x) = 0 := rfl
@[simp] lemma d_incl (x : A) : d (incl x) = incl (d x) := by apply ext <;> simp
@[simp] lemma g_incl (x : A) : g (incl x) = incl (g x) := by apply ext <;> simp
@[simp] lemma at_incl (b : Bool) (x : A) : atEnd b (incl x) = x := by
  change (C x).eval _ = x
  simp
@[simp] lemma g_at (b : Bool) (x : Interval A) : g (atEnd b x) = atEnd b (g x) := by
  change g ((top x).eval _) = (top (g x)).eval _
  rw [t_g]
  induction top x using Polynomial.induction_on' with
  | add => simp [*]
  | monomial i a => cases b <;> simp [eval_monomial]

@[simp] lemma d_at (b : Bool) (x : Interval A) : d (atEnd b x) = atEnd b (d x) := by
  change d ((top x).eval _) = (top (d x)).eval _
  rw [t_d]
  induction top x using Polynomial.induction_on' with
  | add => simp [*]
  | monomial i a => cases b <;> cases i <;> simp [eval_monomial]

def time : Interval A := pair X 0
@[simp] lemma t_time : top (time : Interval A) = X := rfl
@[simp] lemma b_time : bot (time : Interval A) = 0 := rfl
@[simp] lemma g_time : g (time : Interval A) = time := by apply ext <;> simp
@[simp] lemma at_time (b : Bool) : atEnd b (time : Interval A) = if b then 1 else 0 := by
  change (X : A[X]).eval _ = _
  simp

def sweep (l : A →+ ℚ) : Interval A →+ ℚ where
  toFun x := integrate l (bot x)
  map_add' := by intros; simp
  map_zero' := by simp

@[simp] lemma sweep_incl (l : A →+ ℚ) (x : A) : sweep l (incl x) = 0 := by
  change integrate l (bot (incl x)) = _
  simp
@[simp] lemma sweep_time (l : A →+ ℚ) (x : A) : sweep l (d time * incl x) = l x := by
  change integrate l (bot (d time * incl x)) = _
  simp only [b_mul, b_d, b_time, t_time, t_incl, b_incl, map_zero, sub_zero, derivative_X,
    one_mul, mul_zero, add_zero]
  rw [← monomial_zero_left]
  unfold integrate
  rw [pack_mono]
  simp


def lerp (x y : A) : Interval A := incl x + time * incl (y-x)
@[simp] lemma lerp_same (x : A) : lerp x x = incl x := by simp [lerp]
@[simp] lemma lerp_start (x y : A) : atEnd false (lerp x y) = x := by simp [lerp]
@[simp] lemma lerp_end (x y : A) : atEnd true (lerp x y) = y := by simp [lerp]
lemma g_lerp (x y : A) : g (lerp x y) = lerp (g x) (g y) := by simp [lerp]
end Interval

structure Mor (R S : Type) [Ring R] [Ring S] [Calc R] [Calc S] extends R →+* S where
  mg : ∀ x, toRingHom (g x) = g (toRingHom x)
  md : ∀ x, toRingHom (d x) = d (toRingHom x)

namespace Mor
variable {T R S : Type} [Ring T] [Ring R] [Ring S] [Calc T] [Calc R] [Calc S]
instance : FunLike (Mor R S) R S where
  coe f := f.toRingHom
  coe_injective := by
    rintro ⟨f,hf,kf⟩ ⟨g,hg,kg⟩ h
    have eq : f = g := RingHom.ext (fun x => congrFun h x)
    cases eq
    rfl

instance : RingHomClass (Mor R S) R S where
  map_add f := f.toRingHom.map_add
  map_mul f := f.toRingHom.map_mul
  map_zero f := f.toRingHom.map_zero
  map_one f := f.toRingHom.map_one

@[simp] lemma map_g (f : Mor R S) (x : R) : f (g x) = g (f x) := f.mg x
@[simp] lemma map_d (f : Mor R S) (x : R) : f (d x) = d (f x) := f.md x

def comp (f : Mor R S) (k : Mor T R) : Mor T S where
  toRingHom := f.toRingHom.comp k.toRingHom
  mg x := by change f (k (g x)) = g (f (k x)); simp
  md x := by change f (k (d x)) = d (f (k x)); simp

def id (R : Type) [Ring R] [Calc R] : Mor R R :=
  ⟨RingHom.id R,fun _ => rfl,fun _ => rfl⟩

def face (b : Bool) : Mor (Interval R) R :=
  ⟨Interval.atEnd b,fun _ => (Interval.g_at _ _).symm,fun _ => (Interval.d_at _ _).symm⟩

def lift : Mor R (Interval R) :=
  ⟨Interval.incl,fun _ => (Interval.g_incl _).symm,fun _ => (Interval.d_incl _).symm⟩
end Mor

variable {I : Type}
instance piCalc : Calc (I → A) where
  g := RingHom.pi (fun i => g.comp (Pi.evalRingHom _ i))
  d := AddMonoidHom.pi (fun i => d.comp (Pi.evalAddMonoidHom _ i))
  gg x := funext fun i => gg (x i)
  gd x := funext fun i => gd (x i)
  dd x := funext fun i => dd (x i)
  prod x y := funext fun i => Calc.prod (x i) (y i)
  even x y h := funext fun i => Calc.even (x i) (y i) (congrFun h i)
  odd x y h := funext fun i => Calc.odd (x i) (y i) (congrFun h i)
  torsion x h := funext fun i => Calc.torsion (x i) (congrFun h i)

abbrev restrictCalc (S : Subring A) (hg : ∀ x ∈ S, g x ∈ S) (hd : ∀ x ∈ S, d x ∈ S) : Calc S where
  g := (g.comp S.subtype).codRestrict S fun x => hg x x.property
  d := (d.comp S.subtype.toAddMonoidHom).codRestrict S.toAddSubgroup fun x => hd x x.property
  gg x := Subtype.ext (gg (x : A))
  gd x := Subtype.ext (gd (x : A))
  dd x := Subtype.ext (dd (x : A))
  prod x y := Subtype.ext (Calc.prod (x : A) y)
  even x y h := Subtype.ext (Calc.even (x : A) y (congrArg Subtype.val h))
  odd x y h := Subtype.ext (Calc.odd (x : A) y (congrArg Subtype.val h))
  torsion x h := Subtype.ext (Calc.torsion (x : A) (congrArg Subtype.val h))



open UnitFlow.Forms.Interval

structure Trace (R : Type) [Ring R] [Calc R] where
  L : R →+ ℚ
  closed : ∀ x, L (d x) = 0

namespace Loop

variable (n : ℕ)
def Glued (x : Bool → ℕ → Interval A) : Prop :=
    (∀ b i, atEnd true (x b i) = atEnd false (x b (i+1))) ∧
    atEnd false (x false 0) = atEnd false (x true 0) ∧
    atEnd false (x false n) = atEnd false (x true n)

def chain (A : Type) [Ring A] [Calc A] : Subring (Bool → ℕ → Interval A) where
  carrier := {x | Glued n x}
  zero_mem' := by simp [Glued]
  one_mem' := by simp [Glued]
  add_mem' := by
    rintro x y ⟨hx,hx₀,hx₁⟩ ⟨hy,hy₀,hy₁⟩
    simp [Glued,hx,hx₀,hx₁,hy,hy₀,hy₁]
  neg_mem' := by
    rintro x ⟨hx,hx₀,hx₁⟩
    simp [Glued,hx,hx₀,hx₁]
  mul_mem' := by
    rintro x y ⟨hx,hx₀,hx₁⟩ ⟨hy,hy₀,hy₁⟩
    simp [Glued,hx,hx₀,hx₁,hy,hy₀,hy₁]

instance : Calc (chain n A) := restrictCalc _ (by
    rintro x ⟨h,h₀,h₁⟩
    change Glued n (fun b i => g (x b i))
    simp only [Glued, ← g_at, h,h₀,h₁, forall_const, and_self]) (by
    rintro x ⟨h,h₀,h₁⟩
    change Glued n (fun b i => d (x b i))
    simp only [Glued, ← d_at, h,h₀,h₁, forall_const, and_self])

def evalSeg (b : Bool) (i : ℕ) : Mor (chain n A) (Interval A) where
  toFun x := x.val b i
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  mg _ := rfl
  md _ := rfl

def const : Mor A (chain n A) where
  toFun a := ⟨fun _ _ => incl a, by change Glued n _; simp [Glued]⟩
  map_add' x y := Subtype.ext (funext fun b => funext fun i => map_add incl x y)
  map_mul' x y := Subtype.ext (funext fun b => funext fun i => map_mul incl x y)
  map_zero' := Subtype.ext (funext fun b => funext fun i => map_zero incl)
  map_one' := Subtype.ext (funext fun b => funext fun i => map_one incl)
  mg x := Subtype.ext (funext fun b => funext fun i => (g_incl x).symm)
  md x := Subtype.ext (funext fun b => funext fun i => (d_incl x).symm)

variable {n}
@[simp] lemma eval_const (b : Bool) (i : ℕ) (a : A) :
    evalSeg n b i (const n a) = incl a := rfl

def stroke (l : Trace A) (b : Bool) (n : ℕ) : chain n A →+ ℚ :=
  ∑ i ∈ Finset.range n, (sweep l.L).comp (evalSeg n b i).toRingHom.toAddMonoidHom

lemma stroke_val (l : Trace A) (b : Bool) (x : chain n A) :
    stroke l b n x = ∑ i ∈ Finset.range n, sweep l.L (evalSeg n b i x) := by
  simp only [stroke, AddMonoidHom.finsetSum_apply]
  rfl

lemma stroke_d (l : Trace A) (b : Bool) (x : chain n A) :
    stroke l b n (d x) = l.L (atEnd false (x.val b n)) - l.L (atEnd false (x.val b 0)) := by
  have hx : Glued n x.val := x.property
  rw [stroke_val]
  refine Eq.trans ?_ (Finset.sum_range_sub (fun i => l.L (atEnd false (x.val b i))) n)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Mor.map_d, ← hx.1 b i]
  exact stokes l.L l.closed (x.val b i)

def turn (n : ℕ) (l : Trace A) : Trace (chain n A) where
  L := stroke l false n - stroke l true n
  closed x := by
    have hx : Glued n x.val := x.property
    simp only [AddMonoidHom.sub_apply, stroke_d, hx.2.1, hx.2.2, sub_self]

def interp (n : ℕ) (f : Bool → ℕ → A)
    (h0 : f false 0 = f true 0) (hn : f false n = f true n) : chain n A :=
  ⟨fun b i => lerp (f b i) (f b (i+1)), by
    change Glued n _
    simp [Glued,h0,hn]⟩

lemma interp_g (f : Bool → ℕ → A) (h0 hn) (hf : ∀ b i, g (f b i) = f b i) :
    g (interp n f h0 hn) = interp n f h0 hn := by
  refine Subtype.ext (funext fun b => funext fun i => ?_)
  exact (g_lerp _ _).trans (congrArg₂ lerp (hf b i) (hf b (i+1)))

end Loop

namespace Mor
variable {R S : Type} [Ring R] [Ring S] [Calc R] [Calc S]
def poly (f : Mor R S) : Mor R[X] S[X] where
  toRingHom := Polynomial.mapRingHom f.toRingHom
  mg p := by
    induction p using Polynomial.induction_on' with
    | add => simp only [map_add, *]
    | monomial n a => simp [f.mg]
  md p := by
    induction p using Polynomial.induction_on' with
    | add => simp only [map_add, *]
    | monomial n a => simp [f.md]

lemma poly_deriv (f : Mor R S) (p : R[X]) :
    f.poly (derivative p) = derivative (f.poly p) := by
  change (derivative p).map f.toRingHom = derivative (p.map f.toRingHom)
  exact (derivative_map p f.toRingHom).symm

def along (f : Mor R S) : Mor (Interval R) (Interval S) where
  toFun x := pair (f.poly (top x)) (f.poly (bot x))
  map_zero' := by apply Interval.ext <;> simp
  map_one' := by apply Interval.ext <;> simp
  map_mul' x y := by apply Interval.ext <;> simp
  map_add' x y := by apply Interval.ext <;> simp
  mg x := by
    change pair (f.poly (top (g x))) (f.poly (bot (g x))) = g (pair _ _)
    apply Interval.ext <;> simp
  md x := by
    change pair (f.poly (top (d x))) (f.poly (bot (d x))) = d (pair _ _)
    apply Interval.ext <;> simp [poly_deriv]

@[simp] lemma along_incl (f : Mor R S) (a : R) : f.along (incl a) = incl (f a) := by
  apply Interval.ext
  · change (C a).map f.toRingHom = C (f a)
    exact Polynomial.map_C _
  · exact map_zero f.poly
@[simp] lemma along_time (f : Mor R S) : f.along time = time := by
  apply Interval.ext
  · exact Polynomial.map_X f.toRingHom
  · exact map_zero f.poly
@[simp] lemma along_lerp (f : Mor R S) (x y : R) :
    f.along (lerp x y) = lerp (f x) (f y) := by simp [lerp]
end Mor

namespace Mor
variable {R S : Type} [Ring R] [Ring S] [Calc R] [Calc S]

lemma along_sep (f : I → Mor R S) (sep : ∀ x y : R, (∀ i, f i x = f i y) → x = y)
    (x y : Interval R) (h : ∀ i, (f i).along x = (f i).along y) : x = y := by
  have aux (p q : R[X]) (hp : ∀ i, (f i).poly p = (f i).poly q) : p = q := by
    ext j
    apply sep
    intro i
    have k : p.map (f i).toRingHom = q.map (f i).toRingHom := hp i
    have w := congrArg (fun a : S[X] => a.coeff j) k
    simp only [Polynomial.coeff_map] at w
    exact w
  apply Interval.ext
  · exact aux _ _ (fun i => congrArg top (h i))
  · exact aux _ _ (fun i => congrArg bot (h i))
end Mor

namespace Loop
variable {n : ℕ}
lemma seg_sep (x y : chain n A) (h : ∀ b i, evalSeg n b i x = evalSeg n b i y) :
    x = y := Subtype.ext (funext fun b => funext fun i => h b i)

def step (k : ℕ) (i : ℕ) : A := if i ≤ k then 0 else 1
def ramp (n k : ℕ) : chain n A := interp n (fun _ => step k) rfl rfl
@[simp] theorem g_ramp (k : ℕ) : g (ramp n k : chain n A) = ramp n k :=
  interp_g _ _ _ (by intro b i; unfold step; split <;> simp)

theorem eval_d_ramp (k i : ℕ) (b : Bool) :
    evalSeg n b i (d (ramp n k : chain n A)) = if i = k then d time else 0 := by
  rw [Mor.map_d]
  change d (lerp (step k i) (step k (i+1)) : Interval A) = _
  rcases lt_trichotomy i k with h|h|h
  · simp [step,h.le,h.ne,h]
  · subst i; simp [step,lerp]
  · simp [step,not_le.mpr h,h.ne',not_le.mpr (show k < i+1 by omega)]

theorem sweep_ramp (l : Trace A) (k : ℕ) (hk : k < n) (x : chain n A) (u v : A)
    (hu : evalSeg n false k x = incl u) (hv : evalSeg n true k x = incl v) :
    (turn n l).L (d (ramp n k) * x) = l.L u - l.L v := by
  have aux (b : Bool) (a : A) (h : evalSeg n b k x = incl a) :
      stroke l b n (d (ramp n k) * x) = l.L a := by
    rw [stroke_val, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
    · rw [map_mul,eval_d_ramp,if_pos rfl,h,sweep_time]
    · intro i _ hi
      rw [map_mul,eval_d_ramp,if_neg hi,zero_mul,map_zero]
  exact congrArg₂ (· - ·) (aux _ _ hu) (aux _ _ hv)
end Loop

namespace Loop
variable {n : ℕ}
abbrev square (n : ℕ) (A : Type) [Ring A] [Calc A] := chain n (chain n A)
def extend (n : ℕ) : Mor A (square n A) := (const n).comp (const n)
def tile (n : ℕ) (u v : Bool) (i j : ℕ) : Mor (square n A) (Interval (Interval A)) :=
  (evalSeg n v j).along.comp (evalSeg n u i)
lemma tile_sep (x y : square n A)
    (h : ∀ b c i j, tile n b c i j x = tile n b c i j y) : x = y := by
  refine seg_sep _ _ fun b i =>
    Mor.along_sep (fun p : Bool × ℕ => evalSeg n p.1 p.2) ?_ _ _ (fun p => h b p.1 i p.2)
  exact fun a a' he => seg_sep _ _ (fun c j => he (c,j))
@[simp] lemma tile_extend (a : A) (u v : Bool) (i j : ℕ) :
    tile n u v i j (extend n a) = incl (incl a) :=
  Mor.along_incl (evalSeg n v j) (const n a)


lemma area (l : Trace A) (k : ℕ) (hk : k < n) (x : square n A) (a : A)
    (z : Bool → chain n A)
    (ho : ∀ b, evalSeg n b k x = incl (z b))
    (hi : ∀ b c, evalSeg n c k (z b) =
       incl (if b = false ∧ c = false then a else 0)) :
    (turn n (turn n l)).L (d (ramp n k) * (d (const n (ramp n k)) * x)) = l.L a := by
  have hcell (b : Bool) : evalSeg n b k (d (const n (ramp n k)) * x) =
      incl (d (ramp n k) * z b) := by
    rw [map_mul,Mor.map_d,eval_const,d_incl,ho,map_mul]
  rw [sweep_ramp (turn n l) k hk _ _ _ (hcell false) (hcell true)]
  rw [sweep_ramp l k hk _ _ _ (hi false false) (hi false true)]
  rw [sweep_ramp l k hk _ _ _ (hi true false) (hi true true)]
  simp
end Loop

namespace Loop
variable {n : ℕ}
def GridOK (n : ℕ) (f : Bool → Bool → ℕ → ℕ → A) : Prop :=
    (∀ c j, f false c 0 j = f true c 0 j) ∧
    (∀ c j, f false c n j = f true c n j) ∧
    (∀ b i, f b false i 0 = f b true i 0) ∧
    (∀ b i, f b false i n = f b true i n)

def row (f : Bool → Bool → ℕ → ℕ → A) (h : GridOK n f) (b : Bool) (i : ℕ) :=
  interp n (fun c j => f b c i j) (h.2.2.1 b i) (h.2.2.2 b i)

lemma row_eq (f : Bool → Bool → ℕ → ℕ → A) (h : GridOK n f)
    (b b' : Bool) (i i' : ℕ) (hs : ∀ c j, f b c i j = f b' c i' j) :
    row f h b i = row f h b' i' := by
  apply seg_sep
  intro c j
  exact congrArg₂ lerp (hs c j) (hs c (j+1))

def grid (f : Bool → Bool → ℕ → ℕ → A) (h : GridOK n f) : square n A :=
  interp n (row f h)
    (row_eq f h _ _ _ _ (fun c j => h.1 c j))
    (row_eq f h _ _ _ _ (fun c j => h.2.1 c j))

theorem grid_g (f : Bool → Bool → ℕ → ℕ → A) (h : GridOK n f)
    (hf : ∀ b c i j, g (f b c i j) = f b c i j) : g (grid f h) = grid f h :=
  interp_g _ _ _ (fun b i => interp_g _ _ _ (fun c j => hf b c i j))

lemma tile_grid (f : Bool → Bool → ℕ → ℕ → A) (h : GridOK n f) (b c : Bool) (i j : ℕ) :
    tile n b c i j (grid f h) =
      lerp (lerp (f b c i j) (f b c i (j+1)))
        (lerp (f b c (i+1) j) (f b c (i+1) (j+1))) :=
  Mor.along_lerp (evalSeg n c j) (row f h b i) (row f h b (i+1))

lemma grid_const (f : Bool → Bool → ℕ → ℕ → A) (h : GridOK n f)
    (x : A) (hx : ∀ b c i j, f b c i j = x) : grid f h = extend n x := by
  apply tile_sep
  intro b c i j
  rw [tile_grid, tile_extend, hx,hx,hx,hx,lerp_same,lerp_same]

lemma grid_l (f : Bool → Bool → ℕ → ℕ → A) (h : GridOK n f)
    (k : ℕ) (hx : ∀ b c i j, f b c i j = step k i) : grid f h = ramp n k := by
  have H (b i) : row f h b i = step k i := by
    apply seg_sep
    intro c j
    change lerp (f b c i j) (f b c i (j+1)) = evalSeg n c j (step k i)
    rw [hx,hx,lerp_same]
    unfold step
    split <;> simp
  apply seg_sep
  intro b i
  exact congrArg₂ lerp (H b i) (H b (i+1))

lemma grid_r (f : Bool → Bool → ℕ → ℕ → A) (h : GridOK n f)
    (k : ℕ) (hx : ∀ b c i j, f b c i j = step k j) :
    grid f h = const n (ramp n k) := by
  have H (b i) : row f h b i = ramp n k := by
    apply seg_sep
    intro c j
    exact congrArg₂ lerp (hx b c i j) (hx b c i (j+1))
  apply seg_sep
  intro b i
  exact (congrArg₂ lerp (H b i) (H b (i+1))).trans (lerp_same _)

lemma grid_area (l : Trace A) (k : ℕ) (hk : k < n)
    (f : Bool → Bool → ℕ → ℕ → A) (h : GridOK n f)
    (he : ∀ b c j, f b c k j = f b c (k+1) j)
    (hf : ∀ b c j, j = k ∨ j = k+1 → f b c k j = if b = false ∧ c = false then 1 else 0)
    (x : A) :
    (turn n (turn n l)).L (d (ramp n k) * (d (const n (ramp n k)) *
      (grid f h * extend n x))) = l.L x := by
  apply area l k hk _ _ (fun b => row f h b k * const n x)
  · intro b
    have H : evalSeg n b k (grid f h) = incl (row f h b k) := by
      change lerp (row f h b k) (row f h b (k+1)) = _
      rw [← row_eq f h b b k (k+1) (he b), lerp_same]
    rw [map_mul,H,map_mul]
    rfl
  · intro b c
    have H : evalSeg n c k (row f h b k) = incl (if b = false ∧ c = false then 1 else 0) :=
      (congrArg₂ lerp (hf b c _ (.inl rfl)) (hf b c _ (.inr rfl))).trans (lerp_same _)
    rw [map_mul,H,eval_const,← map_mul]
    split <;> simp
end Loop

namespace Charts
def height (b c : Bool) (x y : ℝ) : ℝ :=
  if b = false ∧ c = false then 1 - 2 * max |x| |y| else -1

def raw (b c : Bool) (x y : ℝ) : ℍ := ⟨0,x,y,height b c x y⟩

lemma raw_ne (b c : Bool) (x y : ℝ) : raw b c x y ≠ 0 := by
  intro h
  have hx : x = 0 := congrArg (fun q : ℍ => q.imI) h
  have hy : y = 0 := congrArg (fun q : ℍ => q.imJ) h
  have hz : height b c x y = 0 := congrArg (fun q : ℍ => q.imK) h
  rw [hx,hy] at hz
  unfold height at hz
  split at hz <;> norm_num at hz

def axis (b c : Bool) (x y : ℝ) : D :=
  ⟨NormedSpace.normalize (raw b c x y),
    by rw [NormedSpace.normalize, Quaternion.re_smul]; change _ * 0 = 0; simp,
    norm_normalize (raw_ne _ _ _ _)⟩

lemma axis_cts (b c : Bool) : Continuous (fun p : ℝ × ℝ => axis b c p.1 p.2) := by
  have h : Continuous (fun p : ℝ × ℝ => height b c p.1 p.2) := by
    unfold height
    cases b <;> cases c <;> simp <;> fun_prop
  have hk : Continuous (fun p : ℝ × ℝ => raw b c p.1 p.2) := by
    let f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) :=
      fun p => !₂[0,p.1,p.2,height b c p.1 p.2]
    have hf : Continuous f := by
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp hf
  exact Continuous.subtype_mk (hk.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (raw_ne _ _ _ _)) |>.smul hk) _


def count (k : ℕ) := 2*k+1
def pos (k i : ℕ) : ℝ := 2 * (min i (count k) : ℕ) / count k - 1
lemma count_pos (k : ℕ) : 0 < (count k : ℝ) := by simp [count]; positivity
@[simp] lemma pos_zero (k : ℕ) : pos k 0 = -1 := by simp [pos]
@[simp] lemma pos_last (k : ℕ) : pos k (count k) = 1 := by
  simp only [pos, min_self, mul_div_cancel_right₀ _ (count_pos k).ne']
  norm_num
lemma pos_bounds (k i : ℕ) : pos k i ∈ Icc (-1:ℝ) 1 := by
  have hp := count_pos k
  have hc : ((min i (count k) : ℕ) : ℝ) ≤ count k := by exact_mod_cast min_le_right _ _
  unfold pos
  constructor
  · linarith [show 0 ≤ 2 * (min i (count k) : ℕ) / (count k : ℝ) by positivity]
  · linarith [(div_le_iff₀ hp).2 (show 2 * ((min i (count k) : ℕ) : ℝ) ≤ 2 * count k by linarith)]
lemma pos_delta (k i : ℕ) : dist (pos k i) (pos k (i+1)) ≤ 2 / (count k : ℝ) := by
  rw [Real.dist_eq,pos,pos,sub_sub_sub_cancel_right,← sub_div,abs_div,abs_of_pos (count_pos k)]
  apply div_le_div_of_nonneg_right _ (count_pos k).le
  have ha : ((min i (count k) : ℕ) : ℝ) ≤ min (i+1) (count k) := by exact_mod_cast (show min i (count k) ≤ min (i+1) (count k) by omega)
  have hb : ((min (i+1) (count k) : ℕ) : ℝ) ≤ (min i (count k) : ℕ) + (1:ℝ) := by exact_mod_cast (show min (i+1) (count k) ≤ min i (count k) + 1 by omega)
  exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma pos_sign (k i : ℕ) : pos k i ≤ 0 ↔ i ≤ k := by
  rw [pos, sub_nonpos, div_le_iff₀ (count_pos k), one_mul]
  have hh : 2 * (min i (count k)) ≤ count k ↔ i ≤ k := by unfold count; omega
  exact_mod_cast hh
lemma pos_mid (k : ℕ) : |pos k k| = 1 / (count k : ℝ) ∧
    |pos k (k+1)| = 1 / (count k : ℝ) := by
  have hp := count_pos k
  rw [abs_of_nonpos ((pos_sign k k).mpr le_rfl),
      abs_of_pos (lt_of_not_ge (mt (pos_sign k (k+1)).mp (by omega)))]
  simp only [pos,min_eq_left (show k ≤ count k by unfold count; omega),
    min_eq_left (show k+1 ≤ count k by unfold count; omega)]
  constructor <;> field_simp <;> simp [count] <;> ring


def point (k : ℕ) (b c : Bool) (i j : ℕ) := axis b c (pos k i) (pos k j)

theorem boundary_x (k : ℕ) (c : Bool) (i j : ℕ) (hi : i = 0 ∨ i = count k) :
    point k false c i j = point k true c i j := by
  apply Subtype.ext
  apply congrArg NormedSpace.normalize
  have hx : |pos k i| = 1 := by rcases hi with rfl|rfl <;> simp
  have h := abs_le.mpr (pos_bounds k j)
  cases c <;> simp [raw,height,hx,max_eq_left h] <;> norm_num <;> rfl

theorem boundary_y (k : ℕ) (b : Bool) (i j : ℕ) (hj : j = 0 ∨ j = count k) :
    point k b false i j = point k b true i j := by
  apply Subtype.ext
  apply congrArg NormedSpace.normalize
  have hy : |pos k j| = 1 := by rcases hj with rfl|rfl <;> simp
  have h := abs_le.mpr (pos_bounds k i)
  cases b <;> simp [raw,height,hy,max_eq_right h] <;> norm_num <;> rfl

lemma x_sign (k : ℕ) (b c : Bool) (i j : ℕ) :
    (point k b c i j).val.imI ≤ 0 ↔ i ≤ k := by
  have hp := inv_pos.mpr (norm_pos_iff.mpr (raw_ne b c (pos k i) (pos k j)))
  change _ * pos k i ≤ 0 ↔ _
  rw [← pos_sign, ← not_lt, mul_pos_iff_of_pos_left hp, not_lt]

lemma y_sign (k : ℕ) (b c : Bool) (i j : ℕ) :
    (point k b c i j).val.imJ ≤ 0 ↔ j ≤ k := by
  have hp := inv_pos.mpr (norm_pos_iff.mpr (raw_ne b c (pos k i) (pos k j)))
  change _ * pos k j ≤ 0 ↔ _
  rw [← pos_sign, ← not_lt, mul_pos_iff_of_pos_left hp, not_lt]

lemma z_sign (k : ℕ) (b c : Bool) (i j : ℕ) :
    0 < (point k b c i j).val.imK ↔ 0 < height b c (pos k i) (pos k j) := by
  have hp := inv_pos.mpr (norm_pos_iff.mpr (raw_ne b c (pos k i) (pos k j)))
  change 0 < _ * height b c (pos k i) (pos k j) ↔ _
  exact mul_pos_iff_of_pos_left hp

lemma z_mid (k : ℕ) (hk : 0 < k) (b c : Bool) (j : ℕ) (hj : j = k ∨ j = k+1) :
    0 < (point k b c k j).val.imK ↔ b = false ∧ c = false := by
  have hy : |pos k j| = 1 / (count k : ℝ) := by
    rcases hj with h|h
    · rw [h]; exact (pos_mid k).1
    · rw [h]; exact (pos_mid k).2
  rw [z_sign,height,(pos_mid k).1,hy,max_self]
  split
  · rename_i h
    apply iff_of_true _ h
    have hc : (2:ℝ) < count k := by exact_mod_cast (show 2 < count k by unfold count; omega)
    linarith [(div_lt_iff₀ (count_pos k)).2 (show (1:ℝ) < 1 / 2 * count k by linarith)]
  · rename_i h
    exact iff_of_false (by norm_num) h

lemma fine (ε : ℝ) (he : 0 < ε) : ∃ k : ℕ, 0 < k ∧
    ∀ b c i j i' j', (i' = i ∨ i' = i+1) → (j' = j ∨ j' = j+1) →
      dist (point k b c i j) (point k b c i' j') < ε := by
  have aux (b c : Bool) : ∀ᶠ k in Filter.atTop,
      ∀ i j i' j', (i' = i ∨ i' = i+1) → (j' = j ∨ j' = j+1) →
      dist (point k b c i j) (point k b c i' j') < ε := by
    obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        ((axis_cts b c).continuousOn (s := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1))) ε he
    obtain ⟨m,hm⟩ := exists_nat_gt (2 / δ)
    refine Filter.eventually_atTop.mpr ⟨m,fun k hk i j i' j' hi hj => ?_⟩
    have hb : (2:ℝ) / count k < δ := by
      rw [div_lt_iff₀ (count_pos k), mul_comm]
      exact (div_lt_iff₀ hδ).mp (hm.trans_le (by exact_mod_cast (show m ≤ count k by unfold count; omega)))
    apply H (pos k i,pos k j) ⟨pos_bounds _ _,pos_bounds _ _⟩
      (pos k i',pos k j') ⟨pos_bounds _ _,pos_bounds _ _⟩
    apply max_lt
    · rcases hi with rfl|rfl; simpa using hδ; exact (pos_delta _ _).trans_lt hb
    · rcases hj with rfl|rfl; simpa using hδ; exact (pos_delta _ _).trans_lt hb
  exact ((Filter.eventually_gt_atTop 0).and
    (Filter.eventually_all.mpr fun b => Filter.eventually_all.mpr (aux b))).exists
end Charts
namespace Cubes
open Loop Charts
def bit {R : Type} [Ring R] (b : Bool) : R := if b then 1 else 0
@[simp] lemma bit_false : bit false = (0:A) := rfl
@[simp] lemma bit_true : bit true = (1:A) := rfl
@[simp] lemma map_bit {R S : Type} [Ring R] [Ring S] {F : Type} [FunLike F R S]
    [RingHomClass F R S] (f : F) (b : Bool) : f (bit b) = bit b := by cases b <;> simp

/- Probe 在参数空间上取有限尺度的局部信息。mask 将布尔函数插值为形式，
在某个邻域上恒定的函数，在对应的局部求值下仍取该常值。
detect 对每个独立方向引入两个圆周参数，使所有 beta 的乘积积分为一。 -/
structure Probe (X : Type) [MetricSpace X] (ε : ℝ) where
  R : Type
  S : Type
  J : Type
  [ringR : Ring R]
  [ringS : Ring S]
  [diffR : Calc R]
  [diffS : Calc S]
  tr : Trace R
  ev : J → Mor R S
  sep : ∀ x y, (∀ j, ev j x = ev j y) → x = y
  mark : J → X
  mask : (X → Bool) → R
  parity : ∀ f, g (mask f) = mask f
  cst : ∀ b, mask (fun _ => b) = bit b
  localize : ∀ j f b, (∀ x, dist (mark j) x < ε → f x = b) → ev j (mask f) = bit b

variable {X₀ : Type} [MetricSpace X₀] {ε : ℝ}
instance (P : Probe X₀ ε) : Ring P.R := P.ringR
instance (P : Probe X₀ ε) : Ring P.S := P.ringS
instance (P : Probe X₀ ε) : Calc P.R := P.diffR
instance (P : Probe X₀ ε) : Calc P.S := P.diffS

def trivial (x : X₀) (he : 0 < ε) : Probe X₀ ε where
  R := ℤ
  S := ℤ
  J := Unit
  tr := ⟨Int.castAddHom ℚ,by intro; change ((0:ℤ) : ℚ) = 0; simp⟩
  ev _ := Mor.id ℤ
  sep _ _ h := h ()
  mark _ := x
  mask f := bit (f x)
  parity _ := rfl
  cst _ := rfl
  localize _ _ _ h := congrArg bit (h x (by simpa using he))

variable {J : Type} [Fintype J] [DecidableEq J]
abbrev Dom (J : Type) := J → D
def sx (j : J) (p : Dom J) : Bool := decide (0 < (p j).val.imI)
def sy (j : J) (p : Dom J) : Bool := decide (0 < (p j).val.imJ)
def sz (j : J) (p : Dom J) : Bool := decide (0 < (p j).val.imK)
def beta (P : Probe (Dom J) ε) (j : J) : P.R :=
  d (P.mask (sx j)) * (d (P.mask (sy j)) * P.mask (sz j))

variable (k : ℕ) (r : J) (P : Probe (Dom J) ε)
def entries (f : Dom J → Bool) (b c : Bool) (i j : ℕ) :=
  P.mask (fun x => f (Function.update x r (Charts.point k b c i j)))

lemma entries_ok (f : Dom J → Bool) : GridOK (count k) (entries k r P f) := by
  unfold entries
  refine ⟨fun c j => ?_,fun c j => ?_,fun b i => ?_,fun b i => ?_⟩
  · simp only [boundary_x k c 0 j (.inl rfl)]
  · simp only [boundary_x k c (count k) j (.inr rfl)]
  · simp only [boundary_y k b i 0 (.inl rfl)]
  · simp only [boundary_y k b i (count k) (.inr rfl)]

def squareMask (f : Dom J → Bool) := grid _ (entries_ok k r P f)
def tags (P : Probe (Dom J) ε) := Bool × Bool × ℕ × ℕ × P.J
def projection (u : tags P) : Mor (square (count k) P.R) (Interval (Interval P.S)) :=
  ((P.ev u.2.2.2.2).along.along).comp (tile (count k) u.1 u.2.1 u.2.2.1 u.2.2.2.1)
def label (u : tags P) : Dom J := Function.update (P.mark u.2.2.2.2) r
  (point k u.1 u.2.1 u.2.2.1 u.2.2.2.1)

def Small (k : ℕ) (ε : ℝ) : Prop :=
    ∀ b c i j i' j', (i' = i ∨ i' = i+1) → (j' = j ∨ j' = j+1) →
      dist (point k b c i j) (point k b c i' j') < ε

lemma projection_sep (x y : square (count k) P.R)
    (h : ∀ u, projection k P u x = projection k P u y) : x = y := by
  refine tile_sep _ _ fun b c i j => Mor.along_sep (fun a => (P.ev a).along)
    (Mor.along_sep P.ev P.sep) _ _ ?_
  exact fun a => h (b,c,i,j,a)

lemma small_eval (he : 0 < ε) (hs : Small k ε) (u : tags P) (f : Dom J → Bool) (p : Bool)
    (h : ∀ x, dist (label k r P u) x < ε → f x = p) :
    projection k P u (squareMask k r P f) = bit p := by
  rcases u with ⟨b,c,i,j,a⟩
  have heq (m n : ℕ) (hm : m = i ∨ m = i+1) (hn : n = j ∨ n = j+1) :
      P.ev a (entries k r P f b c m n) = bit p := by
    apply P.localize
    intro x hx
    apply h
    apply (dist_pi_lt_iff he).mpr
    intro l
    change dist (Function.update (P.mark a) r (point k b c i j) l)
      (Function.update x r (point k b c m n) l) < ε
    by_cases hl : l = r
    · subst l
      simpa only [Function.update_self] using hs b c i j m n hm hn
    · rw [Function.update_of_ne hl,Function.update_of_ne hl]
      exact (dist_le_pi_dist _ _ l).trans_lt hx
  change (P.ev a).along.along (tile _ b c i j (grid _ (entries_ok k r P f))) = _
  rw [tile_grid]
  simp only [Mor.along_lerp,heq i j (.inl rfl) (.inl rfl),
    heq (i+1) j (.inr rfl) (.inl rfl),heq i (j+1) (.inl rfl) (.inr rfl),
    heq (i+1) (j+1) (.inr rfl) (.inr rfl),lerp_same,map_bit]

abbrev grow (he : 0 < ε) (hs : Small k ε) : Probe (Dom J) ε where
  R := square (count k) P.R
  S := Interval (Interval P.S)
  J := tags P
  tr := turn (count k) (turn (count k) P.tr)
  ev := projection k P
  sep := projection_sep k P
  mark := label k r P
  mask := squareMask k r P
  parity f := grid_g _ _ (fun _ _ _ _ => P.parity _)
  cst b := by
    refine (grid_const _ _ (bit b) (fun _ _ _ _ => P.cst b)).trans ?_
    exact map_bit _ _
  localize := small_eval k r P he hs
end Cubes

namespace Cubes
open Loop Charts
variable {J : Type} [Fintype J] [DecidableEq J] {ε : ℝ}
variable (k : ℕ) (r : J) (P : Probe (Dom J) ε)

lemma entry_x (b c : Bool) (i j : ℕ) : entries k r P (sx r) b c i j = step k i := by
  unfold entries sx
  simp only [Function.update_self]
  rw [P.cst]
  by_cases h : i ≤ k
  · have hx := (x_sign k b c i j).mpr h
    simp [not_lt.mpr hx,step,h]
  · have hx := lt_of_not_ge (mt (x_sign k b c i j).mp h)
    simp [hx,step,h]

lemma entry_y (b c : Bool) (i j : ℕ) : entries k r P (sy r) b c i j = step k j := by
  unfold entries sy
  simp only [Function.update_self]
  rw [P.cst]
  by_cases h : j ≤ k
  · have hx := (y_sign k b c i j).mpr h
    simp [not_lt.mpr hx,step,h]
  · have hx := lt_of_not_ge (mt (y_sign k b c i j).mp h)
    simp [hx,step,h]

lemma entry_z (b c : Bool) (i j : ℕ) :
    entries k r P (sz r) b c i j =
      bit (decide (0 < height b c (pos k i) (pos k j))) := by
  simp only [entries,sz,Function.update_self,z_sign,P.cst]

set_option maxHeartbeats 1000000 in
lemma new_beta (he : 0 < ε) (hs : Small k ε) (hk : 0 < k) (a : P.R) :
    (turn (count k) (turn (count k) P.tr)).L
      (beta (grow k r P he hs) r * extend (count k) a) = P.tr.L a := by
  have hx : squareMask k r P (sx r) = ramp (count k) k :=
    grid_l _ _ _ (entry_x k r P)
  have hy : squareMask k r P (sy r) = const (count k) (ramp (count k) k) :=
    grid_r _ _ _ (entry_y k r P)
  change (turn (count k) (turn (count k) P.tr)).L (d (squareMask k r P (sx r)) * (d (squareMask k r P (sy r)) *
    squareMask k r P (sz r)) * extend (count k) a) = _
  rw [hx,hy,mul_assoc,mul_assoc]
  refine grid_area (n := count k) P.tr k (by unfold count; omega)
    (entries k r P (sz r)) (entries_ok k r P (sz r)) ?_ ?_ a
  · intro b c j
    rw [entry_z, entry_z]
    simp only [height, (pos_mid k).1,(pos_mid k).2]
  · intro b c j hj
    unfold entries sz
    simp only [Function.update_self, P.cst,z_mid k hk b c j hj]
    cases b <;> cases c <;> simp

lemma old_mask (f : Dom J → Bool) (h : ∀ x q, f (Function.update x r q) = f x) :
    squareMask k r P f = extend (count k) (P.mask f) := by
  apply grid_const
  intro b c i j
  unfold entries
  simp only [h]

lemma old_beta (he : 0 < ε) (hs : Small k ε) (j : J) (hj : j ≠ r) :
    beta (grow k r P he hs) j = extend (count k) (beta P j) := by
  change d (squareMask k r P (sx j)) * (d (squareMask k r P (sy j)) *
    squareMask k r P (sz j)) = _
  rw [old_mask k r P (sx j) (by intros; simp [sx,hj]),
      old_mask k r P (sy j) (by intros; simp [sy,hj]),
      old_mask k r P (sz j) (by intros; simp [sz,hj])]
  simp only [beta,map_mul,Mor.map_d]

def Detects (P : Probe (Dom J) ε) (ids : List J) : Prop :=
  P.tr.L ((ids.map (beta P)).prod) = 1

theorem detect (he : 0 < ε) (ids : List J) (hn : ids.Nodup) :
    ∃ P : Probe (Dom J) ε, Detects P ids := by
  obtain ⟨k,hk,hs⟩ := fine ε he
  induction ids with
  | nil =>
    let x : Dom J := fun _ => Classical.arbitrary D
    refine ⟨trivial x he,?_⟩
    change ((1 : ℤ) : ℚ) = 1
    simp
  | cons j ids ih =>
    obtain ⟨hnot,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨P,hP⟩ := ih hn
    let Q := grow k j P he hs
    refine ⟨Q,?_⟩
    have hv : (ids.map (beta Q)).prod = extend (count k) ((ids.map (beta P)).prod) := by
      rw [map_list_prod,List.map_map]
      apply congrArg List.prod
      apply List.map_congr_left
      intro i hi
      exact old_beta k j P he hs i (by rintro rfl; contradiction)
    unfold Detects
    rw [List.map_cons,List.prod_cons,hv]
    exact (new_beta k j P he hs hk _).trans hP
end Cubes

namespace Transport
open Cubes
variable {R S : Type} [Ring R] [Calc R] [Ring S] [Calc S]

/- a、b、c、w 对应单位四元数四个坐标的正号指示函数。
相邻点足够近时，局部至少有一个坐标的符号不变。于是 drag 的微分
可用两端的体积形式表示，逐段相消后只剩下图的顶点项。 -/
structure Mark (R : Type) where
  a : R
  b : R
  c : R
  w : R

namespace Mark
def map (x : Mark R) (f : Mor R S) : Mark S := ⟨f x.a,f x.b,f x.c,f x.w⟩
structure Flat (x : Mark R) : Prop where
  a : g x.a = x.a
  b : g x.b = x.b
  c : g x.c = x.c
  w : g x.w = x.w

def vol (x : Mark R) := d x.a * d x.b * d x.c
def cap (x : Mark R) := x.a * d x.b * d x.c
def drag (x y : Mark R) :=
  (y.a - x.a) * d x.b * d x.c - d y.a * (y.b - x.b) * d x.c +
  d y.a * d y.b * (y.c - x.c)
def vp (x : Mark R) := x.w * x.vol
def vm (x : Mark R) := (x.w - 1) * x.vol
def kp (x y : Mark R) := x.w * x.drag y
def km (x y : Mark R) := (x.w - 1) * x.drag y

def Same (x y : R) := ∃ b, x = bit b ∧ y = bit b
def Near (x y : Mark R) := Same x.a y.a ∨ Same x.b y.b ∨ Same x.c y.c ∨ Same x.w y.w

@[simp] lemma dbit (b : Bool) : d (bit b : R) = 0 := by cases b <;> simp

lemma g_cap {x : Mark R} (h : x.Flat) : g x.cap = x.cap := by
  simp [cap,h.a,h.b,h.c]
lemma d_cap {x : Mark R} (h : x.Flat) : d x.cap = x.vol := by
  simp [cap,vol,Calc.prod,h.a,h.b]
lemma g_drag {x y : Mark R} (h : x.Flat) (k : y.Flat) : g (x.drag y) = x.drag y := by
  simp [drag,h.a,h.b,h.c,k.a,k.b,k.c]
lemma d_drag {x y : Mark R} (h : x.Flat) (k : y.Flat) :
    d (x.drag y) = y.vol - x.vol := by
  simp [drag,vol,Calc.prod,h.a,h.b,k.a,k.b]
  noncomm_ring

lemma g_kp {x y : Mark R} (h : x.Flat) (k : y.Flat) : g (x.kp y) = x.kp y := by
  rw [kp,map_mul,h.w,g_drag h k]
lemma g_km {x y : Mark R} (h : x.Flat) (k : y.Flat) : g (x.km y) = x.km y := by
  rw [km,map_mul,map_sub,map_one,h.w,g_drag h k]

lemma vanish {x y : Mark R}
    (h : Same x.a y.a ∨ Same x.b y.b ∨ Same x.c y.c) :
    x.vol = 0 ∧ y.vol = 0 ∧ x.drag y = 0 := by
  rcases h with ⟨b,h1,h2⟩ | ⟨b,h1,h2⟩ | ⟨b,h1,h2⟩ <;>
    simp [vol, drag, h1,h2]

structure Law (x y : Mark R) : Prop where
  plus : d (x.kp y) = y.vp - x.vp
  minus : d (x.km y) = y.vm - x.vm
  a : x.kp y * x.vm = 0
  b : x.kp y * y.vm = 0
  c : x.km y * x.vp = 0
  f : x.km y * y.vp = 0

lemma law_of_near {x y : Mark R} (hx : x.Flat) (hy : y.Flat) (h : x.Near y) : Law x y := by
  rcases (show (Same x.a y.a ∨ Same x.b y.b ∨ Same x.c y.c) ∨ Same x.w y.w from
    by unfold Near at h; tauto) with ha | ⟨b,h1,h2⟩
  · obtain ⟨h1,h2,h3⟩ := vanish ha
    constructor <;> simp [kp,km,vp,vm,h1,h2,h3]
  · cases b <;> constructor <;>
      simp [kp,km,vp,vm,h1,h2,d_drag hx hy] <;> abel

lemma square_d (x : R) (h : g x = x) : d x * d x = 0 := by
  have z := Calc.odd (d x) (d x) (by rw [gd,h])
  rw [gd,h,neg_mul] at z
  exact Calc.torsion _ (eq_neg_iff_add_eq_zero.mp z)

lemma cap_vol {x : Mark R} (h : x.Flat) : x.cap * x.vol = 0 := by
  have hbc : (d x.b * d x.c) * (d x.b * d x.c) = 0 := by
    rw [← mul_assoc, mul_assoc (d x.b), Calc.odd (d x.c) (d x.b) (by rw [gd,h.c]),
        gd,h.b,neg_mul,mul_neg,← mul_assoc, square_d _ h.b]
    simp
  have he : g (d x.b * d x.c) = d x.b * d x.c := by simp [h.b,h.c]
  rw [cap,vol,mul_assoc x.a, mul_assoc (d x.a),mul_assoc x.a, ← mul_assoc (d x.b * d x.c),
      Calc.even _ _ he, mul_assoc (d x.a), hbc, mul_zero, mul_zero]
end Mark
end Transport

namespace Transport
open Cubes Mark
variable {R S : Type} [Ring R] [Calc R] [Ring S] [Calc S]
namespace Mark

lemma cap_vp {x : Mark R} (h : x.Flat) : x.cap * x.vp = 0 := by
  rw [vp,← mul_assoc,Calc.even _ _ (g_cap h),mul_assoc,cap_vol h,mul_zero]

lemma cap_vm {x : Mark R} (h : x.Flat) : x.cap * x.vm = 0 := by
  rw [vm,← mul_assoc,Calc.even _ _ (g_cap h),mul_assoc,cap_vol h,mul_zero]

lemma vm_eq (x : Mark R) : x.vm = x.vp - x.vol := by rw [vm,vp,sub_mul,one_mul]

lemma map_flat {x : Mark R} (h : x.Flat) (f : Mor R S) : (x.map f).Flat := by
  constructor <;> simp only [map, ← Mor.map_g,h.a,h.b,h.c,h.w]

lemma map_law {x y : Mark R} (h : x.Law y) (f : Mor R S) : (x.map f).Law (y.map f) := by
  have ⟨a,b,c,e,m,n⟩ := h
  replace a := congrArg f a
  replace b := congrArg f b
  replace c := congrArg f c
  replace e := congrArg f e
  replace m := congrArg f m
  replace n := congrArg f n
  constructor <;> simp only [map, kp, km, vp, vm, drag, vol,map_mul,map_add,map_sub,
    map_one,map_zero,Mor.map_d] at * <;> assumption

variable {T : Type}
lemma local_law (ev : T → Mor R S) (sep : ∀ x y, (∀ i, ev i x = ev i y) → x = y)
    {x y : Mark R} (h : ∀ i, (x.map (ev i)).Law (y.map (ev i))) : x.Law y := by
  constructor <;> apply sep <;> intro i <;>
    obtain ⟨a,b,c,e,m,n⟩ := h i <;>
    simp only [map, kp, km, vp, vm, drag, vol, map_mul,map_add,map_sub,
      map_one,map_zero,Mor.map_d] at * <;> assumption

def weigh (t : R) (x : Mark R) : Mark R := ⟨t*x.a,x.b,x.c,x.w⟩

lemma flat_weigh {x : Mark R} (h : x.Flat) {t : R} (ht : g t = t) : (weigh t x).Flat :=
  ⟨by simp [weigh,ht,h.a],h.b,h.c,h.w⟩

lemma law_weigh {x y : Mark R} (h : x.Law y) {t : R} (ht : g t = t) (hd : d t = 0) :
    (weigh t x).Law (weigh t y) := by
  have hv (x : Mark R) : (weigh t x).vol = t * x.vol := by
    simp [vol,weigh,Calc.prod,ht,hd,mul_assoc]
  have hk : (weigh t x).drag (weigh t y) = t * x.drag y := by
    simp [drag,weigh,Calc.prod,ht,hd,mul_assoc,← mul_sub,← mul_add]
  have comm (a b : R) : a * (t * b) = t * (a * b) := by
    rw [← mul_assoc, ← Calc.even t a ht,mul_assoc]
  have e1 (x : Mark R) : (weigh t x).vp = t * x.vp := by rw [vp,hv,comm]; rfl
  have e2 (x : Mark R) : (weigh t x).vm = t * x.vm := by rw [vm,hv,comm]; rfl
  have k1 : (weigh t x).kp (weigh t y) = t * x.kp y := by rw [kp,hk,comm]; rfl
  have k2 : (weigh t x).km (weigh t y) = t * x.km y := by rw [km,hk,comm]; rfl
  have z (a b : R) (hz : a * b = 0) : t * a * (t * b) = 0 := by
    rw [mul_assoc, comm a b, hz, mul_zero,mul_zero]
  constructor
  · rw [k1,e1,e1,Calc.prod,ht,hd,zero_mul,zero_add,h.plus,mul_sub]
  · rw [k2,e2,e2,Calc.prod,ht,hd,zero_mul,zero_add,h.minus,mul_sub]
  · rw [k1,e2]; exact z _ _ h.a
  · rw [k1,e2]; exact z _ _ h.b
  · rw [k2,e1]; exact z _ _ h.c
  · rw [k2,e1]; exact z _ _ h.f
end Mark

def start (x : Mark R) : R × R := (1 - x.cap,1)
def nextRow (x y : Mark R) (u : R × R) : R × R :=
  (u.1 + u.2 * x.km y, u.2 + u.1 * x.kp y)
def stop (x : Mark R) (u : R × R) : R := u.1 + u.2 * (1 + x.cap)

structure State (a : R) (x : Mark R) (u : R × R) : Prop where
  e : g u.1 = u.1
  f : g u.2 = u.2
  p : d u.1 = u.2 * x.vm - a * u.1
  q : d u.2 = u.1 * x.vp - a * u.2

lemma initial {x : Mark R} (h : x.Flat) : State x.vp x (start x) := by
  have z : x.vp * x.cap = 0 := (Calc.even _ _ (g_cap h)).symm.trans (cap_vp h)
  constructor <;> simp [start,g_cap h,d_cap h,vm_eq,mul_sub,sub_mul,cap_vp h,z]

lemma advance {a : R} {x y : Mark R} {u : R × R} (s : State a x u)
    (hx : x.Flat) (hy : y.Flat) (h : x.Law y) : State a y (nextRow x y u) := by
  have hp : x.vp * x.km y = 0 := (Calc.even _ _ (g_km hx hy)).symm.trans h.c
  have hm : x.vm * x.kp y = 0 := (Calc.even _ _ (g_kp hx hy)).symm.trans h.a
  constructor
  · simp [nextRow,s.e,s.f,g_km hx hy]
  · simp [nextRow,s.e,s.f,g_kp hx hy]
  · simp only [nextRow,map_add, Calc.prod, s.f,s.p,s.q,h.minus,add_mul,mul_add,
      mul_sub,sub_mul,mul_assoc,h.b,hp,mul_zero]
    abel
  · simp only [nextRow,map_add, Calc.prod, s.e,s.p,s.q,h.plus,add_mul,mul_add,
      mul_sub,sub_mul,mul_assoc,h.f,hm,mul_zero]
    abel

lemma finish {a : R} {x : Mark R} {u : R × R} (s : State a x u)
    (hx : x.Flat) : g (stop x u) = stop x u ∧ d (stop x u) = (x.vp - a) * stop x u := by
  have hp : x.vp * x.cap = 0 := (Calc.even _ _ (g_cap hx)).symm.trans (cap_vp hx)
  constructor
  · simp [stop,s.e,s.f,g_cap hx]
  · simp only [stop,map_add,Calc.prod,s.f,s.p,s.q,d_cap hx,vm_eq,
      mul_add,mul_sub,sub_mul,mul_one,mul_assoc,hp,mul_zero]
    rw [Calc.even _ x.vp s.e, Calc.even _ x.vp s.f,← mul_assoc x.vp u.2,← Calc.even _ x.vp s.f,mul_assoc u.2 x.vp,hp,mul_zero]
    noncomm_ring
end Transport

namespace Transport
open Mark
variable {R S : Type} [Ring R] [Calc R] [Ring S] [Calc S]

def run (p : ℕ → Mark R) (u : R × R) : ℕ → R × R
  | 0 => u
  | n+1 => nextRow (p n) (p (n+1)) (run p u n)

def value (p : ℕ → Mark R) (n : ℕ) : R := stop (p n) (run p (start (p 0)) n)

lemma run_add (p : ℕ → Mark R) (u : R × R) (n m : ℕ) :
    run p u (n+m) = run (fun i => p (n+i)) (run p u n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,run,ih,run]; rfl

lemma value_law (p : ℕ → Mark R) (n : ℕ)
    (hf : ∀ i, i ≤ n → (p i).Flat)
    (h : ∀ i, i < n → (p i).Law (p (i+1))) :
    g (value p n) = value p n ∧ d (value p n) = ((p n).vp - (p 0).vp) * value p n := by
  apply finish _ (hf n le_rfl)
  induction n with
  | zero => exact initial (hf _ le_rfl)
  | succ n ih =>
    exact advance (ih (fun i hi => hf i (by omega)) (fun i hi => h i (by omega)))
      (hf _ (by omega)) (hf _ le_rfl) (h n (by omega))

lemma run_map (f : Mor R S) (p : ℕ → Mark R) (n : ℕ) (u : R × R) :
    run (fun i => (p i).map f) (f u.1,f u.2) n =
      (f (run p u n).1,f (run p u n).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,ih,run]
    simp only [nextRow, Mark.map, kp,km,drag, map_sub,map_one,map_mul,map_add,Mor.map_d]

lemma value_map (f : Mor R S) (p : ℕ → Mark R) (n : ℕ) :
    value (fun i => (p i).map f) n = f (value p n) := by
  have hs : start ((p 0).map f) = (f (start (p 0)).1,f (start (p 0)).2) := by
    simp only [start,Mark.map,cap,map_sub,map_one,map_mul,Mor.map_d]
  unfold value
  rw [hs,run_map]
  simp only [stop,Mark.map,cap,map_mul,map_add,map_one,Mor.map_d]

end Transport

namespace Transport
open Mark
variable {R S : Type} [Ring R] [Calc R] [Ring S] [Calc S]
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (s t : E → V)

def joint (es : List E) (n : ℕ) (w : E → R) (p : E → ℕ → Mark R) :=
  (es.map fun e => value (fun i => (p e i).weigh (w e)) n).prod

lemma joint_map (f : Mor R S) (es : List E) (n : ℕ) (w : E → R) (p : E → ℕ → Mark R) :
    joint es n (fun e => f (w e)) (fun e i => (p e i).map f) = f (joint es n w p) := by
  unfold joint
  rw [map_list_prod,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro e _
  rw [Function.comp_apply,← value_map]
  simp only [weigh,Mark.map,map_mul]

lemma d_prod (es : List E) (f u : E → R) (h : ∀ e, g (f e) = f e ∧ d (f e) = u e * f e) :
    g (es.map f).prod = (es.map f).prod ∧
    d (es.map f).prod = (es.map u).sum * (es.map f).prod := by
  induction es with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,map_mul,(h e).1,ih.1,Calc.prod,
      (h e).2,ih.2,add_mul]
    rw [← mul_assoc (f e) (l.map u).sum,Calc.even _ _ (h e).1]
    simp [mul_assoc]

lemma vp_w (x : Mark R) {t : R} (ht : g t = t) (hd : d t = 0) :
    (x.weigh t).vp = t * x.vp := by
  unfold vp weigh vol
  simp only [Calc.prod,ht,hd,zero_mul,zero_add,mul_assoc]
  rw [← mul_assoc,← Calc.even _ _ ht,mul_assoc]

def Balanced (w : E → R) := ∀ v,
    ∑ e ∈ Finset.univ.filter (fun e => s e = v), w e =
    ∑ e ∈ Finset.univ.filter (fun e => t e = v), w e

lemma cancel (w : E → R) (h : Balanced s t w) (φ : V → R) :
    ∑ e, (w e * φ (t e) - w e * φ (s e)) = 0 := by
  have H (k : E → V) :
      ∑ e, w e * φ (k e) = ∑ v,
      (∑ e ∈ Finset.univ.filter (fun e => k e = v), w e) * φ v := by
    rw [← Finset.sum_fiberwise Finset.univ k]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
  rw [Finset.sum_sub_distrib,H t,H s,sub_eq_zero]
  exact Finset.sum_congr rfl fun v _ => by rw [h v]

def Ends (p : E → ℕ → Mark R) (n : ℕ) : Prop :=
  ∃ v : V → Mark R, ∀ e, p e 0 = v (s e) ∧ p e n = v (t e)

lemma closed_joint (n : ℕ) (w : E → R) (p : E → ℕ → Mark R)
    (hw : Balanced s t w) (hg : ∀ e, g (w e) = w e) (hd : ∀ e, d (w e) = 0)
    (hend : Ends s t p n)
    (hf : ∀ e i, i ≤ n → (p e i).Flat)
    (hl : ∀ e i, i < n → (p e i).Law (p e (i+1))) :
    d (joint Finset.univ.toList n w p) = 0 := by
  obtain ⟨v,hv⟩ := hend
  let u := fun e => w e * (v (t e)).vp - w e * (v (s e)).vp
  let f := fun e => value (fun i => (p e i).weigh (w e)) n
  have H (e : E) : g (f e) = f e ∧ d (f e) = u e * f e := by
    have ha := value_law (fun i => (p e i).weigh (w e)) n
      (fun i hi => flat_weigh (hf e i hi) (hg e))
      (fun i hi => law_weigh (hl e i hi) (hg e) (hd e))
    rw [vp_w _ (hg e) (hd e),vp_w _ (hg e) (hd e)] at ha
    have he : (p e n).vp = (v (t e)).vp := congrArg vp (hv e).2
    have he' : (p e 0).vp = (v (s e)).vp := congrArg vp (hv e).1
    rw [he,he'] at ha
    exact ha
  change d (Finset.univ.toList.map f).prod = _
  rw [(d_prod _ f u H).2,Finset.sum_map_toList]
  have hu : ∑ e, u e = 0 := cancel s t w hw (fun a => (v a).vp)
  rw [hu,zero_mul]
end Transport

namespace Transport
open Cubes Mark
variable {R S : Type} [Ring R] [Calc R] [Ring S] [Calc S]
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (s t : E → V)

def embed : Mor R R[X] where
  toRingHom := Polynomial.C
  mg x := (Interval.g_C _).symm
  md x := (Interval.d_C _).symm

def extract (m : ℕ) (l : Trace R) : Trace R[X] where
  L := l.L.comp (lcoeff R m).toAddMonoidHom
  closed x := by
    change l.L ((liftD x).coeff m) = 0
    rw [liftD_coeff,l.closed]

def between (x y : Mark R) : Mark (Interval R) :=
  ⟨lerp x.a y.a,lerp x.b y.b,lerp x.c y.c,lerp x.w y.w⟩

lemma between_flat {x y : Mark R} (hx : x.Flat) (hy : y.Flat) : (between x y).Flat := by
  constructor <;> simp only [between,g_lerp,hx.a,hx.b,hx.c,hx.w,hy.a,hy.b,hy.c,hy.w]

lemma between_face (x y : Mark R) (b : Bool) :
    (between x y).map (Mor.face b) = if b then y else x := by
  have h (q : Interval R) : Mor.face b q = atEnd b q := rfl
  simp only [between,Mark.map,h]
  cases b <;> simp

def Common (u v x y : R) := ∃ b, u = bit b ∧ v = bit b ∧ x = bit b ∧ y = bit b
def Touch (u v x y : Mark R) :=
    Common u.a v.a x.a y.a ∨ Common u.b v.b x.b y.b ∨
    Common u.c v.c x.c y.c ∨ Common u.w v.w x.w y.w

lemma Common.toSame {a b c e : R} (h : Common a b c e) :
    Same (lerp a c) (lerp b e) := by
  obtain ⟨p,rfl,rfl,rfl,rfl⟩ := h
  exact ⟨p,by simp,by simp⟩

lemma Touch.raised {a b c e : Mark R} (h : Touch a b c e) (f : Mor R S) :
    Touch (a.map f) (b.map f) (c.map f) (e.map f) := by
  have lift {i j k m : R} (hh : Common i j k m) : Common (f i) (f j) (f k) (f m) := by
    obtain ⟨p,rfl,rfl,rfl,rfl⟩ := hh
    exact ⟨p,by simp⟩
  exact h.imp lift (fun hh => hh.imp lift (fun hj => hj.imp lift lift))

lemma Touch.near {a b c e : Mark R} (h : Touch a b c e) :
    Near (between a c) (between b e) :=
  h.imp Common.toSame (fun hh => hh.imp Common.toSame (fun hj => hj.imp Common.toSame Common.toSame))

lemma along_between (f : Mor R S) (a b : Mark R) :
    (between a b).map f.along = between (a.map f) (b.map f) := by
  simp [between, Mark.map]

lemma joint_invariant (l : Trace R) (n : ℕ) (w : E → R)
    (p q : E → ℕ → Mark R)
    (hw : Balanced s t w) (hg : ∀ e, g (w e) = w e) (hd : ∀ e, d (w e) = 0)
    (hp : Ends s t p n) (hq : Ends s t q n)
    (hf : ∀ e i, i ≤ n → (between (p e i) (q e i)).Flat)
    (hl : ∀ e i, i < n → (between (p e i) (q e i)).Law (between (p e (i+1)) (q e (i+1)))) :
    l.L (joint Finset.univ.toList n w p) = l.L (joint Finset.univ.toList n w q) := by
  let u := fun e i => between (p e i) (q e i)
  let v := fun e => incl (w e)
  have hv : Balanced s t v := by
    intro a
    unfold v
    rw [← map_sum,← map_sum,hw]
  have hends : Ends s t u n := by
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨fun x => between (a x) (b x),fun e => ?_⟩
    simp only [u,(ha e).1,(ha e).2,(hb e).1,(hb e).2,and_self]
  have h0 := closed_joint s t n v u hv (by intro; simp [v,hg])
    (by intro; simp [v,hd]) hends hf hl
  have hf (b : Bool) :
      atEnd b (joint Finset.univ.toList n v u) =
        joint Finset.univ.toList n w (if b then q else p) := by
    change Mor.face b (joint Finset.univ.toList n v u) = _
    rw [← joint_map]
    have hm : (fun e => Mor.face b (v e)) = w := funext fun e => at_incl _ _
    rw [hm]
    cases b <;> simp only [u,between_face,if_false,if_true,Bool.false_eq_true]
  have h := stokes l.L l.closed (joint Finset.univ.toList n v u)
  rw [h0, b_zero,map_zero,hf,hf] at h
  exact (sub_eq_zero.mp h.symm).symm

variable {Y : Type} [MetricSpace Y] {ε : ℝ}
def stamp (P : Probe Y ε) (m : ℕ) (n : ℕ) (w : E → ℤ) (p : E → ℕ → Mark P.R) :=
    (extract m P.tr).L (joint Finset.univ.toList n (fun e => (w e : P.R[X]) * X)
      (fun e i => (p e i).map embed))

lemma stamp_eq (P : Probe Y ε) (m n : ℕ) (w : E → ℤ)
    (p q : E → ℕ → Mark P.R) (hw : Balanced s t w)
    (hp : Ends s t p n) (hq : Ends s t q n)
    (hf : ∀ e i, i ≤ n → (p e i).Flat ∧ (q e i).Flat)
    (hl : ∀ e i, i < n → ∀ j, Touch ((p e i).map (P.ev j)) ((p e (i+1)).map (P.ev j))
      ((q e i).map (P.ev j)) ((q e (i+1)).map (P.ev j))) :
    stamp P m n w p = stamp P m n w q := by
  have hend (a : E → ℕ → Mark P.R) (h : Ends s t a n) :
      Ends s t (fun e i => (a e i).map embed) n := by
    obtain ⟨v,hv⟩ := h
    exact ⟨fun x => (v x).map embed,fun e =>
      ⟨congrArg (fun z => z.map embed) (hv e).1,congrArg (fun z => z.map embed) (hv e).2⟩⟩
  apply joint_invariant s t _ _ _ _ _ _ _ _ (hend p hp) (hend q hq)
  · intro e i hi
    exact between_flat (map_flat (hf e i hi).1 _) (map_flat (hf e i hi).2 _)
  · intro e i hi
    have sep : ∀ x y : P.R[X], (∀ j, (P.ev j).poly x = (P.ev j).poly y) → x = y := by
      intro x y h
      ext k
      apply P.sep
      intro j
      have he : x.map (P.ev j).toRingHom = y.map (P.ev j).toRingHom := h j
      simpa only [coeff_map] using! congrArg (fun z : P.S[X] => z.coeff k) he
    apply local_law _ (Mor.along_sep (fun j => (P.ev j).poly) sep)
    intro j
    apply law_of_near
    · exact map_flat (between_flat (map_flat (hf e i hi.le).1 _) (map_flat (hf e i hi.le).2 _)) _
    · exact map_flat (between_flat (map_flat (hf e _ hi).1 _) (map_flat (hf e _ hi).2 _)) _
    · rw [along_between,along_between]
      have hc (x : Mark P.R) : (x.map embed).map (P.ev j).poly = (x.map (P.ev j)).map embed := by
        have hh (a : P.R) : (P.ev j).poly (embed a) = embed (P.ev j a) := Polynomial.map_C _
        simp only [Mark.map,hh]
      simp only [hc]
      exact ((hl e i hi j).raised embed).near
  · intro v
    rw [← Finset.sum_mul,← Finset.sum_mul, ← Int.cast_sum, ← Int.cast_sum, hw]
  · intro e
    simp
  · intro e
    have dz (a : ℤ) : d (a : P.R[X]) = 0 := by
      rw [← zsmul_one,map_zsmul,d_one,smul_zero]
    simp [Calc.prod,dz]
end Transport

namespace Transport
open Cubes Mark InnerProductGeometry
variable {R S : Type} [Ring R] [Calc R] [Ring S] [Calc S]

def pole : ℍ := ⟨0,0,0,1⟩
lemma pole_norm : ‖pole‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self,Quaternion.normSq_def']
  norm_num [pole]

def len (f : ℕ → ℍ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, angle (f i) (f (i+1))

def supported (x y : Mark R) (z : ℍ) (δ : ℝ) :=
  (x.kp y ≠ 0 → angle pole z ≤ δ) ∧ (x.km y ≠ 0 → angle (-pole) z ≤ δ)

def formal (w : ℤ) (x : Mark R) : Mark R[X] :=
  (x.map embed).weigh ((w : R[X]) * X)

lemma formal_cap (w : ℤ) (x : Mark R) :
    (formal w x).cap = (w : R[X]) * X * C x.cap := by
  simp only [formal,Mark.map,weigh,cap,Mor.map_d,mul_assoc]
  change (w : R[X]) * (X * (C _ * (d (C _) * d (C _)))) = _
  simp [mul_assoc]

lemma formal_drag (w : ℤ) (x y : Mark R) :
    (formal w x).drag (formal w y) = (w : R[X]) * X * C (x.drag y) := by
  have dz : d (w : R[X]) = 0 := by rw [← zsmul_one,map_zsmul,d_one,smul_zero]
  have h1 (a : R) : embed a = C a := rfl
  simp only [formal,weigh,Mark.map,drag,h1,Calc.prod,dz,Interval.d_X,Interval.d_C,map_mul,
    map_intCast,map_add,map_sub,Interval.g_X,zero_mul,mul_zero,zero_add]
  noncomm_ring

lemma formal_kp (w : ℤ) (x y : Mark R) :
    (formal w x).kp (formal w y) = (w : R[X]) * X * C (x.kp y) := by
  rw [kp,formal_drag, ← mul_assoc,← Calc.even _ _ (show g ((w:R[X])*X) = _ by
    rw [map_mul,map_intCast,Interval.g_X]),mul_assoc, kp,map_mul]
  rfl

lemma formal_km (w : ℤ) (x y : Mark R) :
    (formal w x).km (formal w y) = (w : R[X]) * X * C (x.km y) := by
  have ht : g ((w:R[X])*X) = (w:R[X])*X := by simp
  rw [km,formal_drag,← mul_assoc,← Calc.even _ _ ht,mul_assoc,km,map_mul,map_sub,map_one]
  rfl

lemma linear_deg (w : ℤ) (x : R) : natDegree ((w:R[X]) * X * C x) ≤ 1 := by
  rw [← map_intCast (C : R →+* R[X]) w, C_mul_X_eq_monomial]
  rw [← monomial_zero_left,monomial_mul_monomial]
  exact natDegree_monomial_le _

lemma add_bound (x y : R[X]) (b : ℝ) (hb : 0 ≤ b) (c : ℝ)
    (hx : (x.natDegree:ℝ)*b ≤ c) (hy : (y.natDegree:ℝ)*b ≤ c) :
    ((x+y).natDegree:ℝ)*b ≤ c := by
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (natDegree_add_le x y)) hb).trans ?_
  rw [Nat.cast_max,max_mul_of_nonneg _ _ hb]
  exact max_le hx hy

lemma mul_bound (x y : R[X]) (b : ℝ) (hb : 0 ≤ b) :
    ((x*y).natDegree:ℝ)*b ≤ (x.natDegree:ℝ)*b + (y.natDegree:ℝ)*b := by
  rw [← add_mul,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr natDegree_mul_le) hb

lemma increase_bound (x : R[X]) (y : R) (w : ℤ) (b : ℝ) (hb : 0 ≤ b) :
    ((x * ((w : R[X]) * X * C y)).natDegree:ℝ)*b ≤ (x.natDegree:ℝ)*b + b := by
  refine (mul_bound _ _ b hb).trans (add_le_add le_rfl ?_)
  exact mul_le_of_le_one_left hb (by exact_mod_cast linear_deg w y)

/- 行向量的两项之间每次转移都会增加一次多项式次数。
连续的转移必须交替发生在两个对跖点附近，因而消耗至少 π - 2δ 的弧长。 -/
lemma run_bound (p : ℕ → Mark R) (f : ℕ → ℍ) (w : ℤ) (δ : ℝ)
    (hd : 0 ≤ δ) (hb : 0 < π - 2*δ) (n : ℕ)
    (hs : ∀ i, i < n → supported (p i) (p (i+1)) (f i) δ) :
    let x := fun i => formal w (p i)
    let u := run x (start (x 0)) n
    (u.1.natDegree:ℝ)*(π-2*δ) + angle (-pole) (f n) ≤ len f n + 2*π ∧
    (u.2.natDegree:ℝ)*(π-2*δ) + angle pole (f n) ≤ len f n + 2*π := by
  let b := π - 2*δ
  let x := fun i => formal w (p i)
  induction n with
  | zero =>
    simp only [run,start,len,Finset.range_zero,Finset.sum_empty,zero_add,formal_cap]
    have hx : natDegree (1 - (w:R[X])*X*C (p 0).cap) ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (linear_deg _ _))
    have hw := mul_le_of_le_one_left hb.le (show ((natDegree (1 - (w:R[X])*X*C (p 0).cap) : ℕ):ℝ) ≤ 1 by exact_mod_cast hx)
    constructor
    · linarith only [hw,hd,angle_le_pi (-pole) (f 0)]
    · simp only [natDegree_one,Nat.cast_zero,zero_mul,zero_add]
      linarith only [pi_pos,angle_le_pi pole (f 0)]
  | succ n ih =>
    let u := run x (start (x 0)) n
    have hu : (u.1.natDegree:ℝ)*b + angle (-pole) (f n) ≤ len f n + 2*π ∧
        (u.2.natDegree:ℝ)*b + angle pole (f n) ≤ len f n + 2*π :=
      ih (fun i hi => hs i (by omega))
    have hl : len f (n+1) = len f n + angle (f n) (f (n+1)) := Finset.sum_range_succ _ _
    have hm := angle_neg_left pole (f n)
    have h1 := angle_le_angle_add_angle (-pole) (f n) (f (n+1))
    have h2 := angle_le_angle_add_angle pole (f n) (f (n+1))
    change ((nextRow (x n) (x (n+1)) u).1.natDegree:ℝ)*b + _ ≤ _ ∧
      ((nextRow (x n) (x (n+1)) u).2.natDegree:ℝ)*b + _ ≤ _
    simp only [nextRow, x, formal_km, formal_kp, hl]
    have hc : b = π - 2*δ := rfl
    constructor
    · rw [← le_sub_iff_add_le]
      apply add_bound _ _ _ hb.le
      · linarith only [h1,hu.1]
      · by_cases h : (p n).km (p (n+1)) = 0
        · simp only [h,map_zero,mul_zero,natDegree_zero,Nat.cast_zero,zero_mul]
          linarith only [h1,hu.1,show 0 ≤ (u.1.natDegree:ℝ)*b by exact mul_nonneg (Nat.cast_nonneg _) hb.le]
        · refine (increase_bound _ _ _ b hb.le).trans ?_
          linarith only [hc,hm,h1,hu.2,(hs n (by omega)).2 h]
    · rw [← le_sub_iff_add_le]
      apply add_bound _ _ _ hb.le
      · linarith only [h2,hu.2]
      · by_cases h : (p n).kp (p (n+1)) = 0
        · simp only [h,map_zero,mul_zero,natDegree_zero,Nat.cast_zero,zero_mul]
          linarith only [h2,hu.2,show 0 ≤ (u.2.natDegree:ℝ)*b by exact mul_nonneg (Nat.cast_nonneg _) hb.le]
        · refine (increase_bound _ _ _ b hb.le).trans ?_
          linarith only [hc,hm,h2,hu.1,(hs n (by omega)).1 h]

end Transport

namespace Transport
open Cubes Mark InnerProductGeometry
variable {R S : Type} [Ring R] [Calc R] [Ring S] [Calc S]

lemma value_bound (p : ℕ → Mark R) (f : ℕ → ℍ) (w : ℤ) (δ : ℝ)
    (hd : 0 ≤ δ) (hb : 0 < π - 2*δ) (n : ℕ)
    (hs : ∀ i, i < n → supported (p i) (p (i+1)) (f i) δ) :
    ((value (fun i => formal w (p i)) n).natDegree:ℝ)*(π-2*δ) ≤ len f n + 3*π := by
  let x := fun i => formal w (p i)
  let u := run x (start (x 0)) n
  have h := run_bound p f w δ hd hb n hs
  change (u.1.natDegree:ℝ)*(π-2*δ) + _ ≤ _ ∧ (u.2.natDegree:ℝ)*(π-2*δ) + _ ≤ _ at h
  change ((u.1 + u.2 * (1+(formal w (p n)).cap)).natDegree:ℝ) * _ ≤ _
  rw [formal_cap,mul_add,mul_one]
  apply add_bound _ _ _ hb.le
  · linarith only [h.1,angle_nonneg (-pole) (f n),pi_pos]
  · apply add_bound _ _ _ hb.le
    · linarith only [h.2,angle_nonneg pole (f n),pi_pos]
    · refine (increase_bound _ _ _ _ hb.le).trans ?_
      linarith only [h.2,angle_nonneg pole (f n),hd]

variable {E : Type} [Fintype E]
lemma product_bound (f : E → R[X]) (es : List E) (b : ℝ) (hb : 0 ≤ b) (c : E → ℝ)
    (h : ∀ e, ((f e).natDegree:ℝ) * b ≤ c e) :
    ((es.map f).prod.natDegree:ℝ) * b ≤ (es.map c).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.sum_cons]
    exact (mul_bound _ _ _ hb).trans (add_le_add (h e) ih)

lemma joint_bound (p : E → ℕ → Mark R) (f : E → ℕ → ℍ) (w : E → ℤ) (δ : ℝ)
    (hd : 0 ≤ δ) (hb : 0 < π - 2*δ) (n : ℕ)
    (hs : ∀ e i, i < n → supported (p e i) (p e (i+1)) (f e i) δ) :
    ((joint Finset.univ.toList n (fun e => (w e : R[X]) * X)
      (fun e i => (p e i).map embed)).natDegree:ℝ) * (π - 2*δ)
      ≤ (∑ e, len (f e) n) + Fintype.card E * (3*π) := by
  have h := product_bound (fun e => value (fun i => formal (w e) (p e i)) n) Finset.univ.toList
    _ hb.le (fun e => len (f e) n + 3*π)
    (fun e => value_bound _ (f e) _ _ hd hb n (hs e))
  rw [Finset.sum_map_toList,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at h
  exact h

variable {Y : Type} [MetricSpace Y] {ε : ℝ}
lemma stamp_zero (P : Probe Y ε) (m n : ℕ) (w : E → ℤ)
    (p : E → ℕ → Mark P.R) (f : P.J → E → ℕ → ℍ)
    (δ : ℝ) (hd : 0 ≤ δ) (hb : 0 < π - 2*δ)
    (hs : ∀ j e i, i < n →
      supported ((p e i).map (P.ev j)) ((p e (i+1)).map (P.ev j)) (f j e i) δ)
    (hl : ∀ j, (∑ e, len (f j e) n) + Fintype.card E * (3*π) < (m:ℝ)*(π-2*δ)) :
    stamp P m n w p = 0 := by
  let poly := joint Finset.univ.toList n (fun e => (w e : P.R[X]) * X)
      (fun e i => (p e i).map embed)
  suffices hx : poly.coeff m = 0 by
    change P.tr.L (poly.coeff m) = 0
    rw [hx,map_zero]
  apply P.sep
  intro j
  let a : E → ℕ → Mark P.S := fun e i => (p e i).map (P.ev j)
  have hv : joint Finset.univ.toList n (fun e => (w e : P.S[X]) * X)
      (fun e i => (a e i).map embed) = (P.ev j).poly poly := by
    unfold poly
    rw [← joint_map]
    have h (x : Mark P.R) : (x.map embed).map (P.ev j).poly = (x.map (P.ev j)).map embed := by
      have hh (z : P.R) : (P.ev j).poly (embed z) = embed (P.ev j z) := Polynomial.map_C _
      simp only [Mark.map,hh]
    have hX : (P.ev j).poly X = X := Polynomial.map_X _
    simp only [map_mul,map_intCast,hX,h,a]
  have hk := (joint_bound a (f j) w δ hd hb n (hs j)).trans_lt (hl j)
  rw [hv] at hk
  have hm : ((P.ev j).poly poly).natDegree < m := by
    exact_mod_cast (lt_of_mul_lt_mul_right hk hb.le)
  have hc : (poly.map (P.ev j).toRingHom).coeff m = 0 := coeff_eq_zero_of_natDegree_lt hm
  rw [coeff_map] at hc
  rw [map_zero]
  exact hc
end Transport

namespace Transport
open Cubes Mark InnerProductGeometry
variable {R S : Type} [Ring R] [Calc R] [Ring S] [Calc S]

def Stable (z : ℍ) (r : ℝ) (x : Mark R) : Prop :=
  (r < |z.re| → x.a = bit (decide (0 < z.re))) ∧
  (r < |z.imI| → x.b = bit (decide (0 < z.imI))) ∧
  (r < |z.imJ| → x.c = bit (decide (0 < z.imJ))) ∧
  (r < |z.imK| → x.w = bit (decide (0 < z.imK)))

lemma polar {z : ℍ} (hz : ‖z‖ = 1) {δ : ℝ} (hd : 0 < δ) (hu : 2 * δ < π)
    (ha : |z.re| ≤ sin δ / 4) (hb : |z.imI| ≤ sin δ / 4) (hc : |z.imJ| ≤ sin δ / 4) :
    sin δ / 4 < |z.imK| ∧ (0 < z.imK → angle pole z ≤ δ) ∧
    (¬ 0 < z.imK → angle (-pole) z ≤ δ) := by
  have ht : δ < π := by linarith
  have he := Quaternion.normSq_eq_norm_mul_self z
  rw [Quaternion.normSq_def',hz,one_mul] at he
  have hs := Real.sin_pos_of_pos_of_lt_pi hd ht
  have aux (x : ℝ) (h : |x| ≤ sin δ/4) : x^2 ≤ (sin δ/4)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  have h₂ : cos δ ^ 2 < z.imK ^ 2 := by
    nlinarith [aux _ ha,aux _ hb,aux _ hc,Real.sin_sq_add_cos_sq δ]
  have h₃ : sin δ / 4 < |z.imK| := by
    by_contra! hx
    nlinarith [aux _ ha,aux _ hb,aux _ hc,aux _ hx,Real.sin_le_one δ]
  have hq : ⟪pole,z⟫ = z.imK := by
    rw [Quaternion.inner_def, Quaternion.re_mul]
    simp [pole]
  refine ⟨h₃,fun hp => ?_, fun hm => ?_⟩
  · rw [angle,pole_norm,hz,hq,one_mul,div_one,← Real.arccos_cos hd.le ht.le]
    exact Real.arccos_le_arccos (by nlinarith)
  · rw [angle,norm_neg,pole_norm,hz,inner_neg_left,hq,one_mul,div_one,
      ← Real.arccos_cos hd.le ht.le]
    exact Real.arccos_le_arccos (by nlinarith)

lemma stable_touch {z : ℍ} (hz : ‖z‖ = 1) {δ : ℝ} (hd : 0 < δ) (hu : 2*δ < π)
    {x y v w : Mark R} (h : Stable z (sin δ/4) x) (k : Stable z (sin δ/4) y)
    (l : Stable z (sin δ/4) v) (m : Stable z (sin δ/4) w) : Touch x y v w := by
  by_cases h₁ : sin δ/4 < |z.re|
  · exact .inl ⟨_,h.1 h₁,k.1 h₁,l.1 h₁,m.1 h₁⟩
  by_cases h₂ : sin δ/4 < |z.imI|
  · exact .inr (.inl ⟨_,h.2.1 h₂,k.2.1 h₂,l.2.1 h₂,m.2.1 h₂⟩)
  by_cases h₃ : sin δ/4 < |z.imJ|
  · exact .inr (.inr (.inl ⟨_,h.2.2.1 h₃,k.2.2.1 h₃,l.2.2.1 h₃,m.2.2.1 h₃⟩))
  have e := (polar hz hd hu (not_lt.mp h₁) (not_lt.mp h₂) (not_lt.mp h₃)).1
  exact .inr (.inr (.inr ⟨_,h.2.2.2 e,k.2.2.2 e,l.2.2.2 e,m.2.2.2 e⟩))

lemma stable_support {z : ℍ} (hz : ‖z‖ = 1) {δ : ℝ} (hd : 0 < δ) (hu : 2*δ < π)
    {x y : Mark R} (h : Stable z (sin δ/4) x) (k : Stable z (sin δ/4) y) :
    supported x y z δ := by
  have aux (he : Same x.a y.a ∨ Same x.b y.b ∨ Same x.c y.c) : supported x y z δ := by
    simp [supported,kp,km,(vanish he).2.2]
  by_cases h₁ : sin δ/4 < |z.re|
  · exact aux (.inl ⟨_,h.1 h₁,k.1 h₁⟩)
  by_cases h₂ : sin δ/4 < |z.imI|
  · exact aux (.inr (.inl ⟨_,h.2.1 h₂,k.2.1 h₂⟩))
  by_cases h₃ : sin δ/4 < |z.imJ|
  · exact aux (.inr (.inr ⟨_,h.2.2.1 h₃,k.2.2.1 h₃⟩))
  obtain ⟨he,hp,hm⟩ := polar hz hd hu (not_lt.mp h₁) (not_lt.mp h₂) (not_lt.mp h₃)
  by_cases hz' : 0 < z.imK
  · exact ⟨fun _ => hp hz',by simp [km,h.2.2.2 he,hz']⟩
  · exact ⟨by simp [kp,h.2.2.2 he,hz'],fun _ => hm hz'⟩

variable {Y : Type} [MetricSpace Y] {ε : ℝ}
def sample (P : Probe Y ε) (f : Y → ℍ) : Mark P.R :=
  ⟨P.mask (fun x => decide (0 < (f x).re)), P.mask (fun x => decide (0 < (f x).imI)),
    P.mask (fun x => decide (0 < (f x).imJ)), P.mask (fun x => decide (0 < (f x).imK))⟩

lemma sample_flat (P : Probe Y ε) (f : Y → ℍ) : (sample P f).Flat :=
  ⟨P.parity _,P.parity _,P.parity _,P.parity _⟩

lemma close_coord {x y : ℍ} {r : ℝ} (h : dist x y < r) :
    |x.re-y.re| < r ∧ |x.imI-y.imI| < r ∧ |x.imJ-y.imJ| < r ∧ |x.imK-y.imK| < r := by
  have hu := Quaternion.normSq_eq_norm_mul_self (x-y)
  rw [Quaternion.normSq_def', Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub] at hu
  rw [dist_eq_norm] at h
  have hp := norm_nonneg (x-y)
  have hs := pow_lt_pow_left₀ h hp (by decide : (2:ℕ) ≠ 0)
  refine ⟨?_,?_,?_,?_⟩ <;> apply abs_lt.mpr <;> constructor <;>
    nlinarith [sq_nonneg (x.re-y.re),sq_nonneg (x.imI-y.imI),sq_nonneg (x.imJ-y.imJ),
      sq_nonneg (x.imK-y.imK)]

lemma stable_sample (P : Probe Y ε) (j : P.J) (f : Y → ℍ) {z : ℍ} {r : ℝ}
    (h : ∀ x, dist (P.mark j) x < ε → dist z (f x) < r) :
    Stable z r ((sample P f).map (P.ev j)) := by
  have aux (a : ℝ) (g : Y → ℝ) (hg : ∀ x, dist (P.mark j) x < ε → |a - g x| < r)
      (ha : r < |a|) :
      P.ev j (P.mask (fun x => decide (0 < g x))) = bit (decide (0 < a)) := by
    apply P.localize
    intro x hx
    have hv := abs_lt.mp (hg x hx)
    by_cases ht : 0 < a
    · rw [abs_of_pos ht] at ha
      have h' : 0 < g x := by linarith
      simp [ht,h']
    · rw [abs_of_nonpos (not_lt.mp ht)] at ha
      have h' : ¬ 0 < g x := by linarith
      simp [ht,h']
  exact ⟨aux z.re (fun x => (f x).re) (fun x hx => (close_coord (h x hx)).1),
    aux z.imI (fun x => (f x).imI) (fun x hx => (close_coord (h x hx)).2.1),
    aux z.imJ (fun x => (f x).imJ) (fun x hx => (close_coord (h x hx)).2.2.1),
    aux z.imK (fun x => (f x).imK) (fun x hx => (close_coord (h x hx)).2.2.2)⟩
end Transport

namespace Transport
open Cubes Mark InnerProductGeometry
variable {Y : Type} [MetricSpace Y] [CompactSpace Y]
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (s t : E → V)
abbrev Time := Set.Icc (0:ℝ) 1

lemma constant_on_interval (f : Time → ℚ) {ε : ℝ} (he : 0 < ε)
    (h : ∀ x y, dist x y < ε → f x = f y) : f 0 = f 1 := by
  let A := {x | f 0 = f x}
  have ha : IsClopen A := by
    constructor
    · apply isOpen_compl_iff.mp
      refine Metric.isOpen_iff.mpr fun x hx => ⟨ε,he,fun y hy hh => ?_⟩
      exact hx ((show f 0 = f y from hh).trans (h y x hy))
    · refine Metric.isOpen_iff.mpr fun x hx => ⟨ε,he,fun y hy => ?_⟩
      exact (show f 0 = f x from hx).trans (h y x hy).symm
  have hu := ha.eq_univ ⟨0,rfl⟩
  exact show (1:Time) ∈ A by rw [hu]; trivial

lemma uniform_grid {K : Type} [MetricSpace K] [CompactSpace K] (n : ℕ)
    (f : E → ℕ → K → ℍ) (hc : ∀ e i, i ≤ n → Continuous (f e i))
    (r : ℝ) (hr : 0 < r) :
    ∃ ε > 0, ∀ e i, i ≤ n → ∀ x y : K, dist x y < ε → dist (f e i x) (f e i y) < r := by
  have aux (e : E) (i : ℕ) : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      i ≤ n → ∀ x y : K, dist x y < ε → dist (f e i x) (f e i y) < r := by
    by_cases hi : i ≤ n
    · obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous (hc e i hi)) r hr
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with ε hε
      exact fun _ x y hd => h (hd.trans hε)
    · exact Filter.Eventually.of_forall (by simp [hi])
  have h : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ e i, i ≤ n →
      ∀ x y : K, dist x y < ε → dist (f e i x) (f e i y) < r := by
    apply Filter.eventually_all.mpr
    intro e
    have h := (Filter.eventually_all_finite (finite_Iic n)).mpr (fun i _ => aux e i)
    exact h.mono (fun _ h i hi => h i hi hi)
  exact (Filter.Eventually.and (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin) h).exists

lemma obstruction (m n : ℕ) (w : E → ℤ) (hw : Balanced s t w)
    (δ : ℝ) (hd : 0 < δ) (hu : 2 * δ < π)
    (f : E → ℕ → Time × Y → ℍ)
    (hc : ∀ e i, i ≤ n → Continuous (f e i))
    (hn : ∀ e i, i ≤ n → ∀ x, ‖f e i x‖ = 1)
    (hend : ∃ a : V → Time × Y → ℍ, ∀ e, f e 0 = a (s e) ∧ f e n = a (t e))
    (hf : ∀ e i, i < n → ∀ x, dist (f e i x) (f e (i+1) x) < sin δ/8)
    (hl : ∀ y : Y, (∑ e, len (fun i => f e i (1,y)) n) + Fintype.card E * (3*π) <
       (m:ℝ)*(π-2*δ)) :
    ∃ ε > 0, ε ≤ 1/4 ∧ ∀ P : Probe Y ε, stamp P m n w (fun e i => sample P (fun y => f e i (0,y))) = 0 := by
  obtain ⟨ε,he,h⟩ := uniform_grid n f hc (sin δ/8)
    (div_pos (sin_pos_of_pos_of_lt_pi hd (by linarith)) (by norm_num))
  obtain ⟨ε,he,h,he4⟩ : ∃ ε > 0, (∀ e i, i ≤ n → ∀ x y : Time × Y,
      dist x y < ε → dist (f e i x) (f e i y) < sin δ/8) ∧ ε ≤ 1/4 :=
    ⟨min ε (1/4), by positivity,fun e i hi x y hxy =>
      h e i hi x y (hxy.trans_le (min_le_left _ _)),min_le_right _ _⟩
  refine ⟨ε,he,he4,fun P => ?_⟩
  let p := fun (a : Time) e i => sample P (fun y => f e i (a,y))
  obtain ⟨v,hv⟩ := hend
  have H (a : Time) : Ends s t (p a) n := by
    refine ⟨fun u => sample P (fun y => v u (a,y)),fun e => ?_⟩
    simp only [p,(hv e).1,(hv e).2,and_self]
  have stab (e : E) (i : ℕ) (hi : i < n) (j : P.J) (a b : Time) (hab : dist a b < ε) :
      Stable (f e i (a,P.mark j)) (sin δ/4) ((p b e i).map (P.ev j)) ∧
      Stable (f e i (a,P.mark j)) (sin δ/4) ((p b e (i+1)).map (P.ev j)) := by
    constructor
    · apply stable_sample
      intro x hx
      have hh := h e i hi.le (a,P.mark j) (b,x) (max_lt hab hx)
      linarith only [hh,show 0 ≤ dist (f e i (a,P.mark j)) (f e i (b,x)) from dist_nonneg]
    · apply stable_sample
      intro x hx
      have hh := h e (i+1) hi (a,P.mark j) (b,x) (max_lt hab hx)
      have hh' := hf e i hi (a,P.mark j)
      refine (dist_triangle _ (f e (i+1) (a,P.mark j)) _).trans_lt ?_
      linarith only [hh,hh']
  have ha (a : Time) := show dist a a < ε by simpa using he
  have eq : stamp P m n w (p 0) = stamp P m n w (p 1) := by
    apply constant_on_interval (fun a => stamp P m n w (p a)) he
    intro a b hab
    apply stamp_eq s t _ _ _ _ _ _ hw (H a) (H b)
    · exact fun _ _ _ => ⟨sample_flat _ _,sample_flat _ _⟩
    · intro e i hi j
      obtain ⟨hx,hy⟩ := stab e i hi j a a (ha a)
      exact stable_touch (hn e i hi.le _) hd hu hx hy
        (stab e i hi j a b hab).1 (stab e i hi j a b hab).2
  refine eq.trans (stamp_zero P m n w (p 1) (fun j e i => f e i (1,P.mark j))
    δ hd.le (sub_pos.mpr hu) ?_ (fun j => hl (P.mark j)))
  exact fun j e i hi => stable_support (hn e i hi.le _) hd hu
    (stab e i hi j 1 1 (ha 1)).1 (stab e i hi j 1 1 (ha 1)).2
end Transport

namespace Transport
open Cubes Mark
variable {R : Type} [Ring R] [Calc R]

structure Sim (x y : R) : Prop where
  e : g x = x
  z : d x = 0
  rem : ∃ a, x - y = d a

lemma Sim.refl (x : R) (e : g x = x) (z : d x = 0) : Sim x x :=
  ⟨e,z,0,by simp⟩

lemma Sim.right_d {x y : R} (h : Sim x y) : d y = 0 := by
  obtain ⟨a,ha⟩ := h.rem
  have hh := congrArg d ha
  simpa [h.z] using hh

lemma Sim.add {x y u v : R} (h : Sim x y) (k : Sim u v) : Sim (x+u) (y+v) := by
  obtain ⟨a,ha⟩ := h.rem
  obtain ⟨b,hb⟩ := k.rem
  exact ⟨by rw [map_add,h.e,k.e], by rw [map_add,h.z,k.z,add_zero],
    a+b,by rw [map_add,← ha,← hb]; abel⟩

lemma Sim.scale {x y : R} (h : Sim x y) (n : ℤ) : Sim (n • x) (n • y) := by
  obtain ⟨a,ha⟩ := h.rem
  exact ⟨by rw [map_zsmul,h.e],by rw [map_zsmul,h.z,smul_zero],
      n • a,by rw [map_zsmul,← ha,smul_sub]⟩

lemma Sim.mul {x y u v : R} (h : Sim x y) (k : Sim u v) : Sim (x*u) (y*v) := by
  obtain ⟨a,ha⟩ := h.rem
  obtain ⟨b,hb⟩ := k.rem
  refine ⟨by rw [map_mul,h.e,k.e],by simp [Calc.prod,h.z,k.z],x*b+a*v,?_⟩
  rw [map_add,Calc.prod,Calc.prod,h.z,h.e,k.right_d,← ha,← hb]
  noncomm_ring

structure Lead (m : ℕ) (p : R[X]) (x : R) : Prop where
  bound : p.natDegree ≤ m
  sim : Sim (p.coeff m) x

variable {m n : ℕ} {p q : R[X]} {x y : R}
lemma lead_one : Lead 0 (1 : R[X]) (1:R) := by
  refine ⟨by simp,?_⟩
  simpa using (Sim.refl (1:R) (map_one _) d_one)
lemma Lead.mul (hp : Lead m p x) (hq : Lead n q y) :
    Lead (m+n) (p*q) (x*y) :=
  ⟨natDegree_mul_le_of_le hp.bound hq.bound,
   by rw [coeff_mul_add_eq_of_natDegree_le hp.bound hq.bound]; exact hp.sim.mul hq.sim⟩
lemma Lead.add (hp : Lead m p x) (hq : Lead m q y) :
    Lead m (p+q) (x+y) :=
  ⟨natDegree_add_le_of_degree_le hp.bound hq.bound,
   by rw [coeff_add]; exact hp.sim.add hq.sim⟩
lemma Lead.lower (hp : Lead m p x) (hq : q.natDegree < m) :
    Lead m (q+p) x :=
  ⟨natDegree_add_le_of_degree_le hq.le hp.bound,
    by rw [coeff_add, coeff_eq_zero_of_natDegree_lt hq,zero_add]; exact hp.sim⟩

def Twin (m : ℕ) (u : R[X] × R[X]) (a : R) :=
  ∃ r : ℤ, r ≠ 0 ∧ Lead m u.1 (r • a) ∧ Lead m u.2 (r • a)
def Hit (x y : Mark R) (a : R) :=
  ∃ r : ℤ, r ≠ 0 ∧ Sim (x.kp y) (r • a) ∧ Sim (x.km y) (r • a)

lemma scale_prod (a b : R) (r s : ℤ) : (r • a) * (s • b) = (r*s) • (a*b) := by
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]

lemma linear_lead {a b : R} (h : Sim a b) (w : ℤ) :
    Lead 1 ((w:R[X])*X*C a) (w • b) := by
  refine ⟨linear_deg _ _,?_⟩
  rw [← map_intCast (C : R →+* R[X]) w, C_mul_X_eq_monomial,← monomial_zero_left,
    monomial_mul_monomial,coeff_monomial, if_pos rfl,← zsmul_eq_mul]
  exact h.scale w

lemma Twin.jump {a b : R} {u : R[X] × R[X]} {x y : Mark R} (h : Twin m u a)
    {w : ℤ} (hw : w ≠ 0) (hh : Hit x y b) :
    Twin (m+1) (nextRow (formal w x) (formal w y) u) (a*b) := by
  obtain ⟨r,hr,h1,h2⟩ := h
  obtain ⟨s,hs,hp,hm⟩ := hh
  refine ⟨r*(w*s),mul_ne_zero hr (mul_ne_zero hw hs),?_,?_⟩
  · simp only [nextRow,formal_km]
    have hk := h2.mul (linear_lead hm w)
    rw [smul_smul,scale_prod] at hk
    exact hk.lower (Nat.lt_succ_of_le h1.bound)
  · simp only [nextRow,formal_kp]
    have hk := h1.mul (linear_lead hp w)
    rw [smul_smul,scale_prod] at hk
    exact hk.lower (Nat.lt_succ_of_le h2.bound)

lemma quiet {x y : Mark R} (hx : d x.a = 0) (hy : d y.a = 0)
    (he : x.a = y.a) (w : ℤ) (u : R[X] × R[X]) :
    nextRow (formal w x) (formal w y) u = u := by
  rw [nextRow,formal_kp,formal_km]
  simp [kp,km,drag,hy,he]

lemma one_hit {a b : R} {u : R[X] × R[X]} (h : Twin m u a) {w : ℤ} (hw : w ≠ 0)
    (p : ℕ → Mark R) (k : ℕ) (hk : k < n)
    (hd : ∀ i, i ≤ n → d (p i).a = 0)
    (he : ∀ i, i < n → i ≠ k → (p i).a = (p (i+1)).a)
    (hh : Hit (p k) (p (k+1)) b) :
    Twin (m+1) (run (fun i => formal w (p i)) u n) (a*b) := by
  let q := fun i => formal w (p i)
  have pre (i : ℕ) (hi : i ≤ k) : run q u i = u := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [run,ih (by omega)]
      exact quiet (hd i (by omega)) (hd (i+1) (by omega)) (he i (by omega) (by omega)) w u
  have post (i : ℕ) (hi : i ≤ n) (hi' : k < i) :
      run q u i = nextRow (q k) (q (k+1)) u := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [run]
      by_cases e : i = k
      · subst i; rw [pre k le_rfl]
      · rw [show nextRow (q i) (q (i+1)) (run q u i) = run q u i from
           quiet (hd i (by omega)) (hd (i+1) hi) (he i hi e) w _]
        exact ih (by omega) (by omega)
  change Twin _ (run q u n) _
  rw [post n le_rfl hk]
  exact h.jump hw hh
end Transport

namespace Transport
open Cubes Mark
variable {R : Type} [Ring R] [Calc R]

lemma simple_hit (b c w : R) (hb : g b = b) (hc : g c = c) (hw : g w = w)
    (hz : d w * d b * d c = 0)
    {i j : Bool} (hne : i ≠ j) :
    Hit (⟨bit i,b,c,w⟩ : Mark R) ⟨bit j,b,c,w⟩ (d b * (d c * w)) := by
  let u := d b * d c
  have he : g u = u := by simp [u,hb,hc]
  have hd : d u = 0 := by simp [u,Calc.prod]
  have eq : d b * (d c * w) = w * u := by
    rw [← mul_assoc,← Calc.even w _ hw]
  rw [eq]
  have hp := Sim.refl (w*u) (by rw [map_mul,he,hw]) (by
    rw [Calc.prod,hd,mul_zero,add_zero]; exact (mul_assoc _ _ _).symm.trans hz)
  have hm : Sim ((w-1)*u) (w*u) := by
    refine ⟨by rw [map_mul,he,map_sub,hw,map_one],?_, -(b*d c),?_⟩
    · rw [sub_mul,one_mul,map_sub,hp.z,hd,sub_zero]
    · rw [sub_mul,one_mul,map_neg,Calc.prod,dd,mul_zero,add_zero]
      exact sub_right_comm _ _ _ |>.trans (by simp [u])
  have hneg : ∀ x y : R, Sim x y → Sim (-x) (-y) := by
    intro x y h; simpa using h.scale (-1)
  cases i <;> cases j
  · contradiction
  · refine ⟨1,one_ne_zero,?_,?_⟩
    · simpa [kp,drag,u] using hp
    · simpa [km,drag,u] using hm
  · refine ⟨-1,by decide,?_,?_⟩
    · simpa [kp,drag,u] using hneg _ _ hp
    · simpa [km,drag,u] using hneg _ _ hm
  · contradiction

variable {J : Type} [Fintype J] {ε : ℝ} (P : Probe (Dom J) ε)
lemma beta_closed (he : ε ≤ 1/4) (j : J) :
    d (P.mask (sz j)) * d (P.mask (sx j)) * d (P.mask (sy j)) = 0 := by
  apply P.sep
  intro i
  let z := (P.mark i j).val
  have hz := (P.mark i j).property
  have h0 : Stable z (1/4) ((sample P (fun y => (y j).val)).map (P.ev i)) :=
    stable_sample P i _ fun y hy => (dist_le_pi_dist (P.mark i) y j).trans_lt (hy.trans_le he)
  rw [map_mul,map_mul,Mor.map_d,Mor.map_d,Mor.map_d,map_zero]
  by_cases hw : 1/4 < |z.imK|
  · have h : P.ev i (P.mask (sz j)) = bit (decide (0 < z.imK)) := h0.2.2.2 hw
    rw [h,dbit,zero_mul,zero_mul]
  by_cases hx : 1/4 < |z.imI|
  · have h : P.ev i (P.mask (sx j)) = bit (decide (0 < z.imI)) := h0.2.1 hx
    rw [h,dbit,mul_zero,zero_mul]
  have hy : 1/4 < |z.imJ| := by
    have h := Quaternion.normSq_eq_norm_mul_self z
    have hre : z.re = 0 := hz.1
    have hnorm : ‖z‖ = 1 := hz.2
    rw [Quaternion.normSq_def',hre,hnorm] at h
    by_contra! hy
    have aux (x : ℝ) (hh : |x| ≤ 1/4) : x^2 ≤ (1/4:ℝ)^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2
    linarith [aux _ (not_lt.mp hx),aux _ (not_lt.mp hw),aux _ hy]
  have h : P.ev i (P.mask (sy j)) = bit (decide (0 < z.imJ)) := h0.2.2.1 hy
  rw [h,dbit,mul_zero]

def Block (f : ℕ → Dom J → ℍ) (n : ℕ) (j : J) : Prop :=
  ∃ (i : ℕ) (b : Bool), 0 < i ∧ i+1 < n ∧
    (∀ k, k ≤ n → ∀ x, decide (0 < (f k x).re) = if k ≤ i then b else !b) ∧
    (∀ k, 0 < k → k < n → ∀ x,
      (decide (0 < (f k x).imI) = sx j x) ∧
      (decide (0 < (f k x).imJ) = sy j x) ∧
      (decide (0 < (f k x).imK) = sz j x))

def record (f : ℕ → Dom J → ℍ) (w : ℤ) (i : ℕ) := formal w (sample P (f i))

lemma block_jump (he : ε ≤ 1/4) {m n : ℕ} {w : ℤ} (hw : w ≠ 0)
    {f : ℕ → Dom J → ℍ} {j : J} (h : Block f n j)
    {u : P.R[X] × P.R[X]} {a : P.R} (hu : Twin m u a) :
    Twin (m+1) (run (record P f w) u n) (a * beta P j) := by
  obtain ⟨k,b,hk,hk',hr,hm⟩ := h
  have ha (i : ℕ) (hi : i ≤ n) :
      (sample P (f i)).a = bit (if i ≤ k then b else !b) := by
    unfold sample
    dsimp only
    rw [funext (hr i hi),P.cst]
  have hi (i : ℕ) (h1 : 0 < i) (h2 : i < n) : sample P (f i) =
      ⟨bit (if i ≤ k then b else !b), P.mask (sx j), P.mask (sy j), P.mask (sz j)⟩ := by
    have hx := funext (fun x => (hm i h1 h2 x).1)
    have hy := funext (fun x => (hm i h1 h2 x).2.1)
    have hz := funext (fun x => (hm i h1 h2 x).2.2)
    simp only [sample,hx,hy,hz,hr i h2.le,P.cst]
  apply one_hit hu hw (fun i => sample P (f i)) k (by omega)
  · intro i h; rw [ha i h,dbit]
  · intro i h h'
    rw [ha i h.le,ha (i+1) h]
    split_ifs <;> first | rfl | omega
  · rw [hi k hk (by omega),hi (k+1) (by omega) hk',if_pos le_rfl,if_neg (by omega : ¬ k+1 ≤ k)]
    exact simple_hit _ _ _ (P.parity _) (P.parity _) (P.parity _) (beta_closed P he j)
      (by cases b <;> decide)
end Transport

namespace Transport
open Cubes Mark
variable {J : Type} [Fintype J] {ε : ℝ} (P : Probe (Dom J) ε)

def Word (f : ℕ → Dom J → ℍ) (m : ℕ) {l : ℕ} (id : Fin l → J) : Prop :=
  ∀ i : Fin l, Block (fun k => f (i.val * m + k)) m (id i)

lemma word_run (he : ε ≤ 1/4) {m l : ℕ} (id : Fin l → J)
    {w : ℤ} (hw : w ≠ 0) (f : ℕ → Dom J → ℍ) (h : Word f m id)
    {u : P.R[X] × P.R[X]} {n : ℕ} {a : P.R} (hu : Twin n u a) :
    Twin (n + l) (run (record P f w) u (l*m))
      (a * ((List.ofFn id).map (beta P)).prod) := by
  induction l generalizing f u a n with
  | zero => simpa [run] using hu
  | succ l ih =>
    have hb : Block f m (id 0) := by simpa using h 0
    let f' := fun k => f (m+k)
    have ht : Word f' m (fun i : Fin l => id i.succ) := by
      intro i
      have h' : i.succ.val*m = m + i.val*m := by simp [add_mul,add_comm]
      simpa only [h',f',Nat.add_assoc] using h i.succ
    have ha := ih _ f' ht (block_jump P he hw hb hu)
    rw [Nat.succ_mul, Nat.add_comm (l*m),run_add,List.ofFn_succ,List.map_cons,
      List.prod_cons, ← mul_assoc, show n + l.succ = (n+1) + l by omega]
    exact ha

lemma cap_end {w : ℤ} (f : Dom J → ℍ) (hf : ∀ x, (f x).imI = 0) :
    (formal w (sample P f)).cap = 0 := by
  have hb : (sample P f).b = 0 := by
    change P.mask (fun y => decide (0 < (f y).imI)) = 0
    simp [hf,P.cst]
  rw [formal_cap,cap,hb,map_zero,mul_zero,zero_mul,map_zero,mul_zero]

lemma word_value (he : ε ≤ 1/4) {m l : ℕ} (id : Fin l → J)
    {w : ℤ} (hw : w ≠ 0) (f : ℕ → Dom J → ℍ) (h : Word f m id)
    (h0 : ∀ x, (f 0 x).imI = 0) (h1 : ∀ x, (f (l*m) x).imI = 0) :
    ∃ c : ℤ, c ≠ 0 ∧ Lead l (value (record P f w) (l*m))
      (c • ((List.ofFn id).map (beta P)).prod) := by
  have hi : Twin 0 (start (record P f w 0)) 1 := by
    refine ⟨1,one_ne_zero,?_⟩
    rw [one_smul,start,record,cap_end P _ h0,sub_zero]
    exact ⟨lead_one,lead_one⟩
  have ha := word_run P he id hw f h hi
  rw [zero_add,one_mul] at ha
  obtain ⟨r,hr,hp,hq⟩ := ha
  refine ⟨r+r,by omega,?_⟩
  unfold value stop
  have hz : (record P f w (l*m)).cap = 0 := cap_end P _ h1
  rw [hz,add_zero,mul_one,add_smul]
  exact hp.add hq

variable {E : Type} [Fintype E] {l : ℕ}
def labels (l : ℕ) (e : E) : List (E × Fin l) := List.ofFn fun i => (e,i)
def allLabels (E : Type) [Fintype E] (l : ℕ) := (Finset.univ : Finset E).toList.flatMap (labels l)
lemma nodup_labels (E : Type) [Fintype E] (l : ℕ) : (allLabels E l).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun e _ => List.nodup_ofFn.mpr (fun i j h => congrArg Prod.snd h),?_⟩
  refine (Finset.nodup_toList (Finset.univ : Finset E)).imp ?_
  intro i j h x h1 h2
  obtain ⟨a,rfl⟩ := (List.mem_ofFn.mp h1)
  obtain ⟨b,hb⟩ := (List.mem_ofFn.mp h2)
  exact h (congrArg Prod.fst hb).symm

lemma all_value (P : Probe (Dom (E × Fin l)) ε) (he : ε ≤ 1/4)
    (m : ℕ) (w : E → ℤ) (hw : ∀ e, w e ≠ 0)
    (f : E → ℕ → Dom (E × Fin l) → ℍ)
    (h : ∀ e, Word (f e) m (fun i : Fin l => (e,i)))
    (h0 : ∀ e x, (f e 0 x).imI = 0) (h1 : ∀ e x, (f e (l*m) x).imI = 0) (es : List E) :
    ∃ c : ℤ, c ≠ 0 ∧ Lead (es.length*l)
      (es.map fun e => value (record P (f e) (w e)) (l*m)).prod
      (c • ((es.flatMap (labels l)).map (beta P)).prod) := by
  induction es with
  | nil =>
    refine ⟨1,one_ne_zero,?_⟩
    simpa using (lead_one (R := P.R))
  | cons e es ih =>
    obtain ⟨a,ha,hp⟩ := word_value P he _ (hw e) _ (h e) (h0 e) (h1 e)
    obtain ⟨b,hb,hq⟩ := ih
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm, List.map_cons,List.prod_cons,List.flatMap_cons,
      List.map_append,List.prod_append, ← scale_prod]
    exact hp.mul hq

lemma initial_ne_zero (P : Probe (Dom (E × Fin l)) ε) (he : ε ≤ 1/4)
    (hP : Detects P (allLabels E l))
    (m : ℕ) (w : E → ℤ) (hw : ∀ e, w e ≠ 0)
    (f : E → ℕ → Dom (E × Fin l) → ℍ)
    (h : ∀ e, Word (f e) m (fun i : Fin l => (e,i)))
    (h0 : ∀ e x, (f e 0 x).imI = 0) (h1 : ∀ e x, (f e (l*m) x).imI = 0) :
    stamp P (Fintype.card E*l) (l*m) w (fun e i => sample P (f e i)) ≠ 0 := by
  obtain ⟨c,hc,hv⟩ := all_value P he m w hw f h h0 h1 Finset.univ.toList
  rw [Finset.length_toList,Finset.card_univ] at hv
  obtain ⟨a,ha⟩ := hv.sim.rem
  have hh := congrArg P.tr.L ha
  rw [map_sub,P.tr.closed,map_zsmul,sub_eq_zero] at hh
  unfold Detects allLabels at hP
  rw [hP,zsmul_eq_mul,mul_one] at hh
  exact hh.trans_ne (Int.cast_ne_zero.mpr hc)

end Transport

end Forms

namespace Arcs
open Forms.Cubes Forms.Transport InnerProductGeometry
open scoped NNReal

lemma ang_left (q : ℍ) (h : ‖q‖ = 1) (x y : ℍ) : angle (q*x) (q*y) = angle x y := by
  rw [angle,angle,real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two x y,
      ← mul_add]
  simp [norm_mul,h]

lemma ang_right (q : ℍ) (h : ‖q‖ = 1) (x y : ℍ) : angle (x*q) (y*q) = angle x y := by
  rw [angle,angle,real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two x y,
      ← add_mul]
  simp [norm_mul,h]

lemma dist_left (q : ℍ) (h : ‖q‖ = 1) (x y : ℍ) : dist (q*x) (q*y) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,h,one_mul]

lemma dist_right (q : ℍ) (h : ‖q‖ = 1) (x y : ℍ) : dist (x*q) (y*q) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← sub_mul,norm_mul,h,mul_one]

def lin (x y : ℍ) (r : ℝ) := (1-r) • x + r • y

lemma lin_ne {x y : ℍ} (hx : x.re ≠ 0) (hy : y.re = 0) (hn : ‖y‖ = 1)
    (r : ℝ) : lin x y r ≠ 0 := by
  intro h
  have he : 1 - r = 0 := by
    have := congrArg (fun q : ℍ => q.re) h
    simp only [lin,Quaternion.re_add,Quaternion.re_smul,hy,smul_eq_mul,mul_zero,add_zero,Quaternion.re_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hx
  rw [← sub_eq_zero.mp he] at h
  simp [lin] at h
  exact (norm_ne_zero_iff.mp (by rw [hn]; norm_num)) h

def arc (m : ℕ) (x y : ℍ) (i : ℕ) :=
  NormedSpace.normalize (lin x y ((i:ℝ)/m))

lemma arc0 (m : ℕ) {x : ℍ} (hx : ‖x‖ = 1) (y : ℍ) : arc m x y 0 = x := by
  simp [arc,lin,normalize_eq_self_of_norm_eq_one hx]

lemma arc1 {m : ℕ} (hm : 0 < m) (x : ℍ) {y : ℍ} (hy : ‖y‖ = 1) : arc m x y m = y := by
  simp [arc,lin,div_self (show (m:ℝ) ≠ 0 by positivity),normalize_eq_self_of_norm_eq_one hy]

lemma split_ang {x y : ℍ} (hx : x.re ≠ 0) (hy : y.re = 0) (hn : ‖y‖ = 1)
    {r s : ℝ} (hr : 0 ≤ r) (hs : r < s) (hu : s ≤ 1) :
    angle x (lin x y s) = angle x (lin x y r) + angle (lin x y r) (lin x y s) := by
  apply angle_eq_angle_add_add_angle_add_of_mem_span (lin_ne hx hy hn r)
  rw [Submodule.mem_span_pair]
  have hp := hr.trans_lt hs
  refine ⟨⟨(s-r)/s, by exact div_nonneg (by linarith) hp.le⟩,
    ⟨r/s,div_nonneg hr hp.le⟩,?_⟩
  change ((s-r)/s) • x + (r/s) • lin x y s = lin x y r
  unfold lin
  rw [smul_add,smul_smul,smul_smul,← add_assoc,← add_smul]
  congr 2 <;> field_simp <;> ring

lemma arc_len {m : ℕ} (hm : 0 < m) {x y : ℍ} (hnx : ‖x‖ = 1)
    (hx : x.re ≠ 0) (hy : y.re = 0) (hn : ‖y‖ = 1) :
    len (arc m x y) m = angle x y := by
  have h (i : ℕ) (hi : i ≤ m) : len (arc m x y) i = angle x (arc m x y i) := by
    induction i with
    | zero =>
      rw [arc0 m hnx,angle_self (norm_ne_zero_iff.mp (by rw [hnx];norm_num))]
      simp [len]
    | succ i ih =>
      rw [show len (arc m x y) (i+1) = len (arc m x y) i +
          angle (arc m x y i) (arc m x y (i+1)) from Finset.sum_range_succ _ _,ih (by omega)]
      simp only [arc,angle_normalize_left,angle_normalize_right]
      have hmp : 0 < (m:ℝ) := by positivity
      exact (split_ang hx hy hn (by positivity) ((div_lt_div_iff_of_pos_right hmp).mpr
        (by exact_mod_cast (Nat.lt_succ_self i))) ((div_le_one hmp).mpr (by exact_mod_cast hi))).symm
  rw [h _ le_rfl,arc1 hm x hn]

def wing (m : ℕ) (x a y : ℍ) (i : ℕ) :=
  if i ≤ m then arc m x a i else arc m y a (2*m-i)

lemma first_wing {m : ℕ} (x a y : ℍ) {i : ℕ} (hi : i ≤ m) :
    wing m x a y i = arc m x a i := if_pos hi
lemma last_wing {m : ℕ} (hm : 0 < m) (x a y : ℍ) (ha : ‖a‖ = 1) {i : ℕ} (hi : m ≤ i) :
    wing m x a y i = arc m y a (2*m-i) := by
  unfold wing
  split
  · have : i = m := by omega
    rw [this,show 2*m-m=m by omega, arc1 hm x ha, arc1 hm y ha]
  · rfl

lemma wing_len {m : ℕ} (hm : 0 < m) {x a y : ℍ} (hx : x.re ≠ 0)
    (ha : a.re = 0) (hy : y.re ≠ 0) (hnx : ‖x‖ = 1) (hna : ‖a‖ = 1) (hny : ‖y‖ = 1) :
    len (wing m x a y) (2*m) = angle x a + angle y a := by
  rw [← arc_len hm hnx hx ha hna, ← arc_len hm hny hy ha hna]
  unfold len
  nth_rw 1 [two_mul]
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [first_wing _ _ _ this.le,first_wing _ _ _ this]
  · rw [← Finset.sum_range_reflect (fun i => angle (arc m y a i) (arc m y a (i+1))) m]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [last_wing hm _ _ _ hna (by omega),last_wing hm _ _ _ hna (by omega),angle_comm]
    congr 2 <;> omega

lemma wing_zero (m : ℕ) (x a y : ℍ) (hx : ‖x‖ = 1) : wing m x a y 0 = x := by
  rw [first_wing _ _ _ (Nat.zero_le m),arc0 m hx]
lemma wing_last {m : ℕ} (hm : 0 < m) (x a y : ℍ) (hy : ‖y‖ = 1) :
    wing m x a y (2*m) = y := by
  rw [wing,if_neg (by omega : ¬ 2*m ≤ m),Nat.sub_self,arc0 m hy]

lemma wing_norm (m i : ℕ) {x a y : ℍ} (hx : x.re ≠ 0)
    (ha : a.re = 0) (hy : y.re ≠ 0) (hna : ‖a‖ = 1) :
    ‖wing m x a y i‖ = 1 := by
  unfold wing
  split
  · exact norm_normalize (lin_ne hx ha hna _)
  · exact norm_normalize (lin_ne hy ha hna _)

variable {K : Type} [TopologicalSpace K]
lemma norm_cts {f : K → ℍ} (hf : Continuous f) (h : ∀ k, f k ≠ 0) :
    Continuous (fun k => NormedSpace.normalize (f k)) :=
  (hf.norm.inv₀ (fun k => norm_ne_zero_iff.mpr (h k))).smul hf

lemma wing_cts {x a y : K → ℍ} (hx : Continuous x) (ha : Continuous a) (hy : Continuous y)
    (hr : ∀ z, (x z).re ≠ 0) (hu : ∀ z, (a z).re = 0) (hs : ∀ z, (y z).re ≠ 0)
    (hn : ∀ z, ‖a z‖ = 1) (m i : ℕ) : Continuous (fun z => wing m (x z) (a z) (y z) i) := by
  by_cases hi : i ≤ m
  · simp only [wing, if_pos hi,arc]
    exact norm_cts (by unfold lin; fun_prop) fun z => lin_ne (hr z) (hu z) (hn z) _
  · simp only [wing, if_neg hi,arc]
    exact norm_cts (by unfold lin; fun_prop) fun z => lin_ne (hs z) (hu z) (hn z) _

section Uniform
variable {Z : Type} [MetricSpace Z] [CompactSpace Z]

lemma fine_arc {x a : Z → ℍ} (hx : Continuous x) (ha : Continuous a)
    (hr : ∀ z, (x z).re ≠ 0) (hu : ∀ z, (a z).re = 0) (hn : ∀ z, ‖a z‖ = 1)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ i < m, ∀ z, dist (arc m (x z) (a z) i)
      (arc m (x z) (a z) (i+1)) < δ := by
  let f := fun p : Z × Time => NormedSpace.normalize (lin (x p.1) (a p.1) p.2.val)
  have hf : Continuous f := norm_cts (by unfold lin; fun_prop)
    (fun p => lin_ne (hr _) (hu _) (hn _) _)
  obtain ⟨ε,he,hh⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) δ hd
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt (1/ε)
  filter_upwards [Filter.eventually_ge_atTop m₀] with m hm i hi z
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hb : 1/(m:ℝ) < ε := by
    rw [div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ he).mp (hm₀.trans_le (by exact_mod_cast hm))
  let r : Time := ⟨(i:ℝ)/m,by positivity,(div_le_one hp).mpr (by exact_mod_cast hi.le)⟩
  let s : Time := ⟨((i+1:ℕ):ℝ)/m,by positivity,(div_le_one hp).mpr (by exact_mod_cast hi)⟩
  apply hh (a := (z,r)) (b := (z,s))
  refine max_lt (by simpa using he) ?_
  change dist ((i:ℝ)/m) (((i+1:ℕ):ℝ)/m) < ε
  rw [dist_comm,Real.dist_eq,← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,
    abs_of_pos (by positivity)]
  exact hb

lemma fine_wing {x a y : Z → ℍ} (hx : Continuous x) (ha : Continuous a) (hy : Continuous y)
    (hr : ∀ z, (x z).re ≠ 0) (hu : ∀ z, (a z).re = 0) (hs : ∀ z, (y z).re ≠ 0)
    (hn : ∀ z, ‖a z‖ = 1) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ i < 2*m, ∀ z, dist (wing m (x z) (a z) (y z) i)
      (wing m (x z) (a z) (y z) (i+1)) < δ := by
  filter_upwards [fine_arc hx ha hr hu hn hd,fine_arc hy ha hs hu hn hd] with m h₁ h₂ i hi z
  by_cases h : i < m
  · rw [first_wing _ _ _ h.le,first_wing _ _ _ h]
    exact h₁ i h z
  · have hp : 0 < m := by omega
    rw [last_wing hp _ _ _ (hn z) (by omega),last_wing hp _ _ _ (hn z) (by omega),dist_comm,
      show 2*m-i = 2*m-(i+1)+1 by omega]
    exact h₂ _ (by omega) z
end Uniform

def poleSign (b : Bool) : ℍ := if b then 1 else -1
@[simp] lemma ps_norm (b : Bool) : ‖poleSign b‖ = 1 := by cases b <;> simp [poleSign]
@[simp] lemma ps_im (b : Bool) : (poleSign b).imI = 0 := by cases b <;> simp [poleSign]
@[simp] lemma ps_re (b : Bool) : (poleSign b).re ≠ 0 := by cases b <;> simp [poleSign]
@[simp] lemma ps_neg (b : Bool) : -poleSign b = poleSign (!b) := by cases b <;> simp [poleSign]

lemma wing_neg (m i : ℕ) (x a y : ℍ) : -wing m x a y i = wing m (-x) (-a) (-y) i := by
  unfold wing arc lin
  split <;> rw [smul_neg, smul_neg, ← neg_add, normalize_neg]

lemma arc_sign {m : ℕ} (hm : 0 < m) (b : Bool) (a : D) (i : ℕ) (hi : i ≤ m) :
    decide (0 < (arc m (poleSign b) a.val i).re) = if i < m then b else false := by
  have hp : 0 < (m:ℝ) := by positivity
  by_cases h : i < m
  · have ht := sub_pos.mpr ((div_lt_one hp).mpr (show (i:ℝ) < m by exact_mod_cast h))
    have hz := inv_pos.mpr (norm_pos_iff.mpr (lin_ne (ps_re b) a.property.1 a.property.2 ((i:ℝ)/m)))
    simp only [arc,NormedSpace.normalize, Quaternion.re_smul, smul_eq_mul,
      mul_pos_iff_of_pos_left hz,if_pos h]
    simp only [lin,Quaternion.re_add,Quaternion.re_smul,a.property.1,smul_eq_mul,
      mul_zero,add_zero,mul_pos_iff_of_pos_left ht]
    cases b <;> simp [poleSign]
  · rw [le_antisymm hi (not_lt.mp h),arc1 hm _ a.property.2,a.property.1]
    simp

lemma arc_im {m : ℕ} (hm : 0 < m) (b : Bool) (a : D) (i : ℕ) (hi : 0 < i) :
    decide (0 < (arc m (poleSign b) a.val i).imI) = decide (0 < a.val.imI) ∧
    decide (0 < (arc m (poleSign b) a.val i).imJ) = decide (0 < a.val.imJ) ∧
    decide (0 < (arc m (poleSign b) a.val i).imK) = decide (0 < a.val.imK) := by
  have ht : 0 < (i:ℝ)/m := by positivity
  have hz := inv_pos.mpr (norm_pos_iff.mpr (lin_ne (ps_re b) a.property.1 a.property.2 ((i:ℝ)/m)))
  simp only [arc,NormedSpace.normalize,Quaternion.imI_smul,Quaternion.imJ_smul,
    Quaternion.imK_smul,smul_eq_mul,mul_pos_iff_of_pos_left hz]
  cases b <;> simp [lin,poleSign,mul_pos_iff_of_pos_left ht]

lemma basic_block {J : Type} (j : J) {m : ℕ} (hm : 2 ≤ m) (b : Bool) :
    Block (fun i (x : Dom J) => wing m (poleSign b) (x j).val (poleSign (!b)) i) (2*m) j := by
  have hp : 0 < m := by omega
  refine ⟨if b then m-1 else m,b,by split <;> omega,by split <;> omega,?_,?_⟩
  · intro i hi x
    dsimp only
    by_cases h : i ≤ m
    · simp only [first_wing _ _ _ h,arc_sign hp b (x j) i h]
      cases b <;> simp <;> omega
    · simp only [last_wing hp _ _ _ (x j).property.2 (by omega : m ≤ i),
        arc_sign hp (!b) (x j) (2*m-i) (by omega),if_pos (by omega : 2*m-i < m),if_neg (show ¬ i ≤ (if b then m-1 else m) by split <;> omega)]
  · intro i hi ht x
    dsimp only
    by_cases h : i ≤ m
    · simp only [first_wing _ _ _ h]
      exact arc_im hp b (x j) i hi
    · simp only [last_wing hp _ _ _ (x j).property.2 (by omega : m ≤ i)]
      exact arc_im hp (!b) (x j) _ (by omega)

def direct (b : Bool) (a : D) : D :=
  if b then a else ⟨-a.val,by simp [a.property.1,a.property.2]⟩

lemma direct_cont (b : Bool) : Continuous (direct b) := by
  cases b <;> unfold direct <;> simp <;> fun_prop

lemma start_block {J : Type} (j : J) {m : ℕ} (hm : 2 ≤ m) (b : Bool) :
    Block (fun i (x : Dom J) => poleSign b *
      wing m 1 (direct b (x j)).val (-1) i) (2*m) j := by
  cases b
  · simpa [poleSign,direct,wing_neg] using basic_block j hm false
  · simpa [poleSign,direct] using basic_block j hm true

lemma end_block {J : Type} (j : J) {m : ℕ} (hm : 2 ≤ m) (b : Bool) :
    Block (fun i (x : Dom J) => poleSign b *
      wing m (-1) (direct b (x j)).val 1 i) (2*m) j := by
  cases b
  · simpa [poleSign,direct,wing_neg] using basic_block j hm true
  · simpa [poleSign,direct] using basic_block j hm false

section Pieces
variable {Z : Type} [TopologicalSpace Z]
structure Piece (n : ℕ) (r : ℝ) (f : ℕ → Z → ℍ) : Prop where
  c : ∀ i, i ≤ n → Continuous (f i)
  unit : ∀ i, i ≤ n → ∀ z, ‖f i z‖ = 1
  short : ∀ i, i < n → ∀ z, dist (f i z) (f (i+1) z) < r

variable {f h : ℕ → Z → ℍ} {n m : ℕ} {r : ℝ}

def glue (n : ℕ) (f h : ℕ → Z → ℍ) (i : ℕ) := if i ≤ n then f i else h (i-n)
lemma glue_left (f h : ℕ → Z → ℍ) {i : ℕ} (hi : i ≤ n) :
    glue n f h i = f i := if_pos hi
lemma glue_right (a : f n = h 0) (i : ℕ) : glue n f h (n+i) = h i := by
  cases i with
  | zero => rw [Nat.add_zero,glue_left _ _ le_rfl,a]
  | succ i => rw [glue,if_neg (by omega),Nat.add_sub_cancel_left]

lemma Piece.glue_part (pf : Piece n r f) (ph : Piece m r h) (a : f n = h 0) :
    Piece (n+m) r (glue n f h) := by
  constructor
  · intro i hi
    by_cases e : i ≤ n
    · rw [glue_left _ _ e]; exact pf.c _ e
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_le.mp e).le
    rw [glue_right a]; exact ph.c _ (by omega)
  · intro i hi z
    by_cases e : i ≤ n
    · rw [glue_left _ _ e]; exact pf.unit _ e _
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_le.mp e).le
    rw [glue_right a]; exact ph.unit _ (by omega) _
  · intro i hi z
    by_cases e : i < n
    · rw [glue_left _ _ e.le,glue_left _ _ e]
      exact pf.short _ e _
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp e)
    rw [glue_right a,Nat.add_assoc,glue_right a]
    exact ph.short _ (by omega) _

lemma glue_len (m : ℕ) (a : f n = h 0) (z : Z) :
    len (fun i => glue n f h i z) (n+m) =
      len (fun i => f i z) n + len (fun i => h i z) m := by
  unfold len
  rw [Finset.sum_range_add]
  apply congrArg₂ (·+·)
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h := Finset.mem_range.mp hi
    simp only [glue_left _ _ h.le,glue_left _ _ h]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.add_assoc,glue_right a]

lemma Piece.move (pf : Piece n r f) {p : Z → ℍ} (hc : Continuous p) (hp : ∀ z, ‖p z‖ = 1) :
    Piece n r (fun i z => f i z * p z) := by
  constructor
  · exact fun i hi => (pf.c i hi).mul hc
  · intro i hi z; rw [norm_mul,pf.unit i hi,hp,one_mul]
  · intro i hi z; rw [dist_right _ (hp z)]; exact pf.short _ hi _

lemma Piece.pull {Y : Type} [TopologicalSpace Y] (pf : Piece n r f)
    {p : Y → ℍ} (hc : Continuous p) (hp : ∀ z, ‖p z‖ = 1)
    {u : Y → Z} (hu : Continuous u) :
    Piece n r (fun i z => p z * f i (u z)) := by
  constructor
  · exact fun i hi => hc.mul ((pf.c i hi).comp hu)
  · intro i hi z; rw [norm_mul,pf.unit i hi,hp,one_mul]
  · intro i hi z; rw [dist_left _ (hp z)]; exact pf.short _ hi _

lemma len_left (p : ℍ) (hp : ‖p‖ = 1) (f : ℕ → ℍ) (n : ℕ) :
    len (fun i => p * f i) n = len f n := by simp only [len,ang_left p hp]
lemma len_right (p : ℍ) (hp : ‖p‖ = 1) (f : ℕ → ℍ) (n : ℕ) :
    len (fun i => f i * p) n = len f n := by simp only [len,ang_right p hp]

lemma wing_piece (m : ℕ) (r : ℝ) {x a y : Z → ℍ} (hx : Continuous x) (ha : Continuous a)
    (hy : Continuous y) (hr : ∀ z, (x z).re ≠ 0) (hu : ∀ z, (a z).re = 0)
    (hs : ∀ z, (y z).re ≠ 0) (hn : ∀ z, ‖a z‖ = 1)
    (h : ∀ i < 2*m, ∀ z, dist (wing m (x z) (a z) (y z) i)
      (wing m (x z) (a z) (y z) (i+1)) < r) :
    Piece (2*m) r (fun i z => wing m (x z) (a z) (y z) i) :=
  ⟨fun i _ => wing_cts hx ha hy hr hu hs hn _ _,fun i _ z =>
    wing_norm _ _ (hr z) (hu z) (hs z) (hn z),h⟩

lemma block_congr {J : Type} {j : J} {u v : ℕ → Dom J → ℍ}
    (h : Block u m j) (he : ∀ i, i ≤ m → ∀ x, v i x = u i x) : Block v m j := by
  obtain ⟨k,b,hk,hh,hr,hi⟩ := h
  exact ⟨k,b,hk,hh,fun i h x => by rw [he i h x]; exact hr i h x,
    fun i h h' x => by rw [he i h'.le x]; exact hi i h h' x⟩
end Pieces

section Motion
variable {V E : Type} [Fintype E] [DecidableEq V] (s t : E → V) (r : ℝ)
abbrev Input (E : Type) := Time × Config E

def realCoord : ℍ →+ ℝ where
  toFun x := x.re
  map_zero' := rfl
  map_add' _ _ := rfl

lemma bal_re (a : Config E) (v : V) : (balance s t a v).re = 0 := by
  change realCoord (balance s t a v) = 0
  have h (x : D) : realCoord x.val = 0 := x.property.1
  simp [balance,map_add,map_sum,h]
lemma bend_re (a : Config E) (e : E) : (bend a e).re = 0 := by
  simp [bend,(a e).1.property.1,(a e).2.property.1]

lemma spin_den (b : ℍ) (hb : b.re = 0) : (1 : ℍ)+r • b ≠ 0 := by
  intro h
  have := congrArg (fun q : ℍ => q.re) h
  simp [hb] at this
lemma real_spin (b : ℍ) (hb : b.re = 0) : (spin r b).re ≠ 0 := by
  have := norm_ne_zero_iff.mpr (spin_den r b hb)
  simp [spin,NormedSpace.normalize,hb,this]
@[simp] lemma spin_zero (b : ℍ) : spin 0 b = 1 := by
  simp [spin,NormedSpace.normalize]

def turnV (v : V) (z : Input E) := spin (z.1.val*r) (balance s t z.2 v)
def turnE (e : E) (z : Input E) := spin (z.1.val*r) (bend z.2 e)
lemma ncV (v : V) (z : Input E) : ‖turnV s t r v z‖ = 1 :=
  spin_norm _ _ (bal_re s t _ _)
lemma ncE (e : E) (z : Input E) : ‖turnE r e z‖ = 1 :=
  spin_norm _ _ (bend_re _ _)
lemma rcV (v : V) (z : Input E) : (turnV s t r v z).re ≠ 0 :=
  real_spin _ _ (bal_re s t _ _)
lemma rcE (e : E) (z : Input E) : (-turnE r e z).re ≠ 0 := by
  rw [Quaternion.re_neg,neg_ne_zero]
  exact real_spin _ _ (bend_re _ _)
lemma ctV (v : V) : Continuous (turnV s t r v) := by
  unfold turnV spin
  refine norm_cts ?_ fun z => spin_den _ _ (bal_re s t _ v)
  unfold balance
  fun_prop
lemma ctE (e : E) : Continuous (turnE r e) := by
  unfold turnE spin
  refine norm_cts ?_ fun z => spin_den _ _ (bend_re _ e)
  unfold bend
  fun_prop
@[simp] lemma tv_zero (v : V) (a : Config E) : turnV s t r v (0,a) = 1 := by
  simp [turnV]
@[simp] lemma te_zero (e : E) (a : Config E) : turnE r e (0,a) = 1 := by
  simp [turnE]

def outward (e : E) (m i : ℕ) (z : Input E) :=
  wing m (turnV s t r (s e) z) (z.2 e).1.val (-turnE r e z) i
def inward (e : E) (m i : ℕ) (z : Input E) :=
  wing m (-turnE r e z) (z.2 e).2.val (turnV s t r (t e) z) i

lemma sides (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ e, Piece (2*m) ρ (outward s t r e m) ∧
      Piece (2*m) ρ (inward s t r e m) := by
  have h (e : E) : ∀ᶠ m in Filter.atTop, Piece (2*m) ρ (outward s t r e m) ∧
      Piece (2*m) ρ (inward s t r e m) := by
    have h₁ : Continuous (fun z : Input E => (z.2 e).1.val) := by fun_prop
    have h₂ : Continuous (fun z : Input E => (z.2 e).2.val) := by fun_prop
    have h₃ := (ctE r e).neg
    have h₄ := ctV s t r (s e)
    have h₅ := ctV s t r (t e)
    have a := fun z : Input E => (z.2 e).1.property.1
    have b := fun z : Input E => (z.2 e).2.property.1
    have c := fun z : Input E => (z.2 e).1.property.2
    have d := fun z : Input E => (z.2 e).2.property.2
    filter_upwards [fine_wing h₄ h₁ h₃ (rcV s t r _) a (rcE r e) c hρ,
      fine_wing h₃ h₂ h₅ (rcE r e) b (rcV s t r _) d hρ] with m hL hR
    exact ⟨wing_piece m ρ h₄ h₁ h₃ (rcV s t r _) a (rcE r e) c hL,
      wing_piece m ρ h₃ h₂ h₅ (rcE r e) b (rcV s t r _) d hR⟩
  exact ((Filter.eventually_ge_atTop 2).and (Filter.eventually_all.mpr h)).exists

lemma sides_len {m : ℕ} (hm : 0 < m) (e : E) (a : Config E) :
    len (fun i => outward s t r e m i (1,a)) (2*m) +
    len (fun i => inward s t r e m i (1,a)) (2*m) = cost s t r a e := by
  have negNorm : ‖-turnE r e (1,a)‖ = 1 := by rw [norm_neg,ncE]
  unfold outward inward
  rw [wing_len hm (rcV s t r _ _) (a e).1.property.1 (rcE r e _) (ncV s t r _ _)
      (a e).1.property.2 negNorm,
    wing_len hm (rcE r e _) (a e).2.property.1 (rcV s t r _ _) negNorm
      (a e).2.property.2 (ncV s t r _ _)]
  have ang (x y : ℍ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      angle x y = arccos ⟪x,y⟫ := by simp [angle,hx,hy]
  rw [ang _ _ (ncV s t r _ _) (a e).1.property.2,ang _ _ negNorm (a e).1.property.2,
    ang _ _ negNorm (a e).2.property.2,ang _ _ (ncV s t r _ _) (a e).2.property.2]
  simp only [cost,turnV,turnE,Set.Icc.coe_one,one_mul,inner_neg_left,inner_neg_right]
  abel
end Motion

section Compound
variable {J : Type} {Z : Type} [TopologicalSpace Z] {m l : ℕ}
def link (m l : ℕ) (a b c : ℕ → Z → ℍ) := glue m a (glue (l*m) b c)

lemma link_length (m l : ℕ) : (l+2)*m = m+(l*m+m) := by ring
lemma link_start {a b c : ℕ → Z → ℍ} : link m l a b c 0 = a 0 := glue_left _ _ (by omega)
lemma link_end {a b c : ℕ → Z → ℍ} (hab : a m = b 0) (hbc : b (l*m) = c 0) :
    link m l a b c ((l+2)*m) = c m := by
  have h : a m = glue (l*m) b c 0 := hab.trans (glue_left _ _ (Nat.zero_le _)).symm
  rw [link,link_length,glue_right h,glue_right hbc]

lemma link_piece {a b c : ℕ → Z → ℍ} {r : ℝ} (ha : Piece m r a)
    (hb : Piece (l*m) r b) (hc : Piece m r c)
    (hab : a m = b 0) (hbc : b (l*m) = c 0) :
    Piece ((l+2)*m) r (link m l a b c) := by
  rw [link_length]
  exact ha.glue_part (hb.glue_part hc hbc) (hab.trans (glue_left _ _ (Nat.zero_le _)).symm)

lemma link_len {a b c : ℕ → Z → ℍ} (hab : a m = b 0) (hbc : b (l*m) = c 0) (z : Z) :
    len (fun i => link m l a b c i z) ((l+2)*m) =
      len (fun i => a i z) m + (len (fun i => b i z) (l*m) + len (fun i => c i z) m) := by
  have h : a m = glue (l*m) b c 0 := hab.trans (glue_left _ _ (Nat.zero_le _)).symm
  rw [link_length]
  exact (glue_len _ h z).trans (congrArg (_ + ·) (glue_len _ hbc z))

def innerId (ids : Fin (l+2) → J) (j : Fin l) := ids ⟨j.val+1,by omega⟩

lemma link_word {a b c : ℕ → Time × Dom J → ℍ}
    (hab : a m = b 0) (hbc : b (l*m) = c 0) (ids : Fin (l+2) → J)
    (ha : Block (fun i x => a i (0,x)) m (ids 0))
    (hb : Word (fun i x => b i (0,x)) m (innerId ids))
    (hc : Block (fun i x => c i (0,x)) m (ids (Fin.last (l+1)))) :
    Word (fun i x => link m l a b c i (0,x)) m ids := by
  have h : a m = glue (l*m) b c 0 := hab.trans (glue_left _ _ (Nat.zero_le _)).symm
  intro i
  by_cases h0 : i.val = 0
  · have hi : i = 0 := Fin.ext h0
    subst i
    apply block_congr ha
    intro k hk x
    simp only [link,Fin.val_zero,zero_mul,zero_add,glue_left _ _ hk]
  by_cases he : i.val = l+1
  · have hi : i = Fin.last (l+1) := Fin.ext he
    subst i
    apply block_congr hc
    intro k hk x
    have ht : (l+1)*m + k = m+(l*m+k) := by ring
    simp only [link,Fin.val_last,ht,glue_right h,glue_right hbc]
  let j : Fin l := ⟨i.val-1,by omega⟩
  have hj : i.val = j.val+1 := by dsimp [j]; omega
  have hi : ids i = innerId ids j := congrArg ids (Fin.ext hj)
  rw [hi]
  apply block_congr (hb j)
  intro k hk x
  have ht : i.val*m + k = m+(j.val*m+k) := by rw [hj];ring
  have hu : j.val*m+k ≤ l*m := by
    have := Nat.mul_le_mul_right m j.isLt
    rw [Nat.succ_mul] at this
    omega
  simp only [link,ht,glue_right h,glue_left _ _ hu]
end Compound

section Build
variable {V E J : Type} [Fintype E] [DecidableEq V]
variable (s t : E → V) (r : ℝ) (m : ℕ) (ρ B : ℝ)

structure Family (l : ℕ) (ids : E → Fin l → J) where
  phase : Bool
  p : V → Time × Dom J → ℍ
  f : E → ℕ → Time × Dom J → ℍ
  cont : ∀ v, Continuous (p v)
  norm : ∀ v x, ‖p v x‖ = 1
  init : ∀ v x, p v (0,x) = poleSign phase
  good : ∀ e, Piece (l*(2*m)) ρ (f e)
  left : ∀ e, f e 0 = p (s e)
  right : ∀ e, f e (l*(2*m)) = p (t e)
  words : ∀ e, Word (fun i x => f e i (0,x)) (2*m) (ids e)
  length : ∀ x, (∑ e, len (fun i => f e i (1,x)) (l*(2*m))) ≤ (l:ℝ)/2 * B

def beginFamily (ids : E → Fin 0 → J) : Family s t m ρ B 0 ids where
  phase := true
  p := fun _ _ => 1
  f := fun _ _ _ => 1
  cont _ := continuous_const
  norm _ _ := norm_one
  init _ _ := rfl
  good _ := ⟨fun _ _ => continuous_const,fun _ _ _ => norm_one,fun i hi => by simp at hi⟩
  left _ := rfl
  right _ := rfl
  words _ := fun i => Fin.elim0 i
  length _ := by simp [len]

variable {l : ℕ}
def fresh (ids : E → Fin (l+2) → J) (b : Bool) (z : Time × Dom J) : Input E :=
  (z.1, fun e => (direct b (z.2 (ids e 0)),direct b (z.2 (ids e (Fin.last (l+1))))))

lemma fresh_cts (ids : E → Fin (l+2) → J) (b : Bool) : Continuous (fresh ids b) := by
  have hf := direct_cont b
  unfold fresh
  fun_prop
end Build

section Induction
variable {V E J : Type} [Fintype E] [DecidableEq V]
variable {s t : E → V} {r ρ B : ℝ} {m l : ℕ}

/- 每轮给每条边增加两个独立的半圆。右乘单位四元数保持中间旧路径的长度，
再在两端分别接上新路径，保证同一顶点上的所有端点在变形中始终重合。 -/
lemma growFamily (hm : 2 ≤ m)
    (hside : ∀ e, Piece (2*m) ρ (outward s t r e m) ∧ Piece (2*m) ρ (inward s t r e m))
    (hcost : ∀ a, ∑ e, cost s t r a e ≤ B)
    (ids : E → Fin (l+2) → J)
    (F : Family s t m ρ B l (fun e => innerId (ids e))) :
    Nonempty (Family s t m ρ B (l+2) ids) := by
  let b := !F.phase
  let G := fresh ids b
  let T := Time × Dom J
  let q := fun v z => -F.p v z * turnV s t r v (G z)
  let L := fun e i z => -F.p (s e) z * outward s t r e m i (G z)
  let M := fun e i z => F.f e i z * turnE r e (G z)
  let R := fun e i z => -F.p (t e) z * inward s t r e m i (G z)
  have mp : 0 < m := by omega
  have cg : Continuous G := fresh_cts _ _
  have hp (v : V) (z : T) : ‖-F.p v z‖ = 1 := (norm_neg _).trans (F.norm v z)
  have hL (e : E) : Piece (2*m) ρ (L e) :=
    (hside e).1.pull (F.cont (s e)).neg (hp (s e)) cg
  have hM (e : E) : Piece (l*(2*m)) ρ (M e) :=
    (F.good e).move ((ctE r e).comp cg) (fun z => ncE r e (G z))
  have hR (e : E) : Piece (2*m) ρ (R e) :=
    (hside e).2.pull (F.cont (t e)).neg (hp (t e)) cg
  have hlm (e : E) : L e (2*m) = M e 0 := by
    funext z
    have hn : ‖-turnE r e (G z)‖ = 1 := by rw [norm_neg,ncE]
    dsimp only [L,M,outward]
    rw [wing_last mp _ _ _ hn,neg_mul_neg,F.left]
  have hmr (e : E) : M e (l*(2*m)) = R e 0 := by
    funext z
    have hn : ‖-turnE r e (G z)‖ = 1 := by rw [norm_neg,ncE]
    dsimp only [M,R,inward]
    rw [wing_zero _ _ _ _ hn,neg_mul_neg,F.right]
  refine ⟨⟨b,q,fun e => link (2*m) l (L e) (M e) (R e),?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun v => (F.cont v).neg.mul ((ctV s t r v).comp cg)
  · intro v z
    dsimp only [q]
    rw [norm_mul,hp,ncV,one_mul]
  · intro v x
    change -F.p v (0,x) * turnV s t r v (0,(G (0,x)).2) = _
    rw [tv_zero,mul_one,F.init,ps_neg]
  · exact fun e => link_piece (hL e) (hM e) (hR e) (hlm e) (hmr e)
  · intro e
    rw [link_start]
    funext z
    dsimp only [L,outward,q]
    rw [wing_zero _ _ _ _ (ncV s t r _ _)]
  · intro e
    rw [link_end (hlm e) (hmr e)]
    funext z
    dsimp only [R,inward,q]
    rw [wing_last mp _ _ _ (ncV s t r _ _)]
  · intro e
    apply link_word (hlm e) (hmr e)
    · apply block_congr (start_block (ids e 0) hm b)
      intro i _ x
      dsimp only [L,outward]
      rw [F.init,ps_neg]
      change poleSign b * wing m (turnV s t r (s e) (0,(G (0,x)).2))
        (direct b (x (ids e 0))).val (-turnE r e (0,(G (0,x)).2)) i = _
      rw [tv_zero,te_zero]
    · intro j
      apply block_congr (F.words e j)
      intro i _ x
      dsimp only [M]
      change F.f e _ (0,x) * turnE r e (0,(G (0,x)).2) = _
      rw [te_zero,mul_one]
    · apply block_congr (end_block (ids e (Fin.last (l+1))) hm b)
      intro i _ x
      dsimp only [R,inward]
      rw [F.init,ps_neg]
      change poleSign b * wing m (-turnE r e (0,(G (0,x)).2))
        (direct b (x (ids e (Fin.last (l+1))))).val (turnV s t r (t e) (0,(G (0,x)).2)) i = _
      rw [tv_zero,te_zero]
  · intro x
    let z : T := (1,x)
    let a := (G z).2
    have hlen (e : E) : len (fun i => link (2*m) l (L e) (M e) (R e) i z) ((l+2)*(2*m)) =
        len (fun i => F.f e i z) (l*(2*m)) + cost s t r a e := by
      rw [link_len (hlm e) (hmr e)]
      dsimp only [L,M,R]
      rw [len_left _ (hp _ _) (fun i => outward s t r e m i (G z)),
          len_right _ (ncE r e (G z)) (fun i => F.f e i z),
          len_left _ (hp _ _) (fun i => inward s t r e m i (G z))]
      rw [← sides_len s t r mp e a]
      change _ + (_ + _) = _ + (len (fun i => outward s t r e m i (G z)) _ +
          len (fun i => inward s t r e m i (G z)) _)
      abel
    refine (Finset.sum_congr rfl (fun e _ => hlen e)).trans_le ?_
    rw [Finset.sum_add_distrib]
    refine (add_le_add (F.length x) (hcost a)).trans_eq ?_
    push_cast
    ring

lemma iterateFamily (hm : 2 ≤ m)
    (hside : ∀ e, Piece (2*m) ρ (outward s t r e m) ∧ Piece (2*m) ρ (inward s t r e m))
    (hcost : ∀ a, ∑ e, cost s t r a e ≤ B)
    (n : ℕ) (ids : E → Fin (2*n) → J) :
    Nonempty (Family s t m ρ B (2*n) ids) := by
  induction n with
  | zero => exact ⟨beginFamily _ _ _ _ _ ids⟩
  | succ n ih =>
    revert ids
    rw [Nat.mul_succ]
    intro ids
    obtain ⟨F⟩ := ih (fun e => innerId (ids e))
    exact growFamily hm hside hcost ids F
end Induction

lemma parameters (c γ : ℝ) (hc : 0 ≤ c) (hg : 0 < γ) :
    ∃ δ > 0, 2*δ < π ∧ ∃ n : ℕ,
      ((2*n:ℕ):ℝ)/2 * (c*(2*π)-γ) + c*(3*π) < c*((2*n:ℕ):ℝ)*(π-2*δ) := by
  let δ := min (π/4) (γ/(8*(c+1)))
  have hd : 0 < δ := by unfold δ; positivity
  have hu : 2*δ < π := by
    have h : δ ≤ π/4 := min_le_left _ _
    linarith [Real.pi_pos]
  have hr : 0 < γ-4*c*δ := by
    have h : δ ≤ γ/(8*(c+1)) := min_le_right _ _
    have ht := (le_div_iff₀ (by positivity : (0:ℝ) < 8*(c+1))).mp h
    nlinarith
  obtain ⟨n,hn⟩ := exists_nat_gt (c*(3*π)/(γ-4*c*δ))
  refine ⟨δ,hd,hu,n,?_⟩
  push_cast
  linarith only [(div_lt_iff₀ hr).mp hn]

lemma cannot_shorten (w : E → ℤ) (hnz : ∀ e, w e ≠ 0) (hw : Balanced s t w)
    (δ : ℝ) (hd : 0 < δ) (hu : 2*δ < π) (m l : ℕ) (B : ℝ)
    (F : Family s t m (sin δ/8) B l (fun e i => (e,i)))
    (hb : (l:ℝ)/2*B + (Fintype.card E:ℝ)*(3*π) <
      ((Fintype.card E*l:ℕ):ℝ)*(π-2*δ)) : False := by
  classical
  obtain ⟨ε,he,h₄,h⟩ := obstruction s t (Fintype.card E*l) (l*(2*m)) w hw δ hd hu F.f
    (fun e => (F.good e).c) (fun e => (F.good e).unit)
    ⟨F.p,fun e => ⟨F.left e,F.right e⟩⟩ (fun e => (F.good e).short)
    (fun x => (add_le_add (F.length x) le_rfl).trans_lt hb)
  obtain ⟨P,hP⟩ := detect he _ (nodup_labels E l)
  exact initial_ne_zero P h₄ hP (2*m) w hnz (fun e i x => F.f e i (0,x)) F.words
    (fun e x => by rw [F.left, F.init, ps_im])
    (fun e x => by rw [F.right, F.init, ps_im]) (h P)

theorem exists_flow (hb : Bridgeless s t) : Good s t := by
  by_contra bad
  obtain ⟨w,hnz,hw⟩ := weights s t hb
  obtain ⟨r,γ,_,hg,hcost⟩ := gap s t bad
  obtain ⟨δ,hd,hu,n,hn⟩ := parameters (Fintype.card E) γ (by positivity) hg
  have hs := sin_pos_of_pos_of_lt_pi hd (by linarith)
  obtain ⟨m,hm,hside⟩ := sides s t r (sin δ/8) (by positivity)
  obtain ⟨F⟩ := iterateFamily hm hside hcost n (fun e i => (e,i))
  apply cannot_shorten s t w hnz hw δ hd hu m (2*n) _ F
  rw [Nat.cast_mul (Fintype.card E)]
  exact hn

end Arcs
end UnitFlow

theorem OMA.solution : type_of% @OMA.S_opg_unit_vector_flows.main := by
  intro V E _ _ _ s t hb
  exact UnitFlow.Arcs.exists_flow s t hb

end
