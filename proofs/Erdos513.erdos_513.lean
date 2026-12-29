import FormalConjectures.ErdosProblems.«513»
import Mathlib

/-!
用可数图的超限删点给出常数的二进制级数。

对每个正整数 R 和二进分数 q，顶点 (n,D,a) 使用有限高斯有理数表 a。
固定两个顶点后，边的判定只涉及实闭域上的有限公式。把复数拆成实部和虚部，
模长用非负平方根表示，系数的下标只需检查 0 到多项式次数。
第 0 轮删掉没有后继的顶点。第 α 轮删掉每个后继都在某轮 β < α 被删的顶点。
若某个 R 的图在 ω₁ 轮后仍有顶点，就保留本次试加的二进制位。
这是超限递推公式，未提供有限时间内算出数位的算法。

证明的两个方向分别见 below 和 above。前者用增长点和一致逼近构造链，
后者由几何误差恢复整函数，利用增长点排除每个可能的代数关系。
在等号处无需判定删点结果，两种二进制展开都给出相同的和。
-/

noncomputable section
open Filter Polynomial
open scoped Nat Topology Ordinal
namespace DiskSieve

abbrev Table := List (ℕ × ℚ × ℚ)

def poly (a : Table) : ℂ[X] :=
  (a.map fun u => monomial u.1 ((u.2.1 : ℂ) + (u.2.2 : ℂ) * Complex.I)).sum

def e (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

abbrev V := ℕ × ℕ × Table

/-- 顶点记录精度、圆盘半径与有限表。两个检验分别限制增长和环域上的值。 -/
def checkDisk (q : ℝ) (R n D : ℕ) (p : ℂ[X]) : Prop :=
  n ≤ D ∧
  (∃ z : ℂ, (n : ℝ) + 2 ≤ ‖z‖ ∧ ‖z‖ ≤ D ∧ ‖z‖ ^ n + 2 < ‖p.eval z‖) ∧
  ∀ z : ℂ, (R : ℝ) ≤ ‖z‖ → ‖z‖ ≤ D →
    ∃ i ≤ p.natDegree, q * ‖p.eval z‖ ≤ ‖p.coeff i‖ * ‖z‖ ^ i + e n

def edge (q : ℝ) (R : ℕ) (u v : V) : Prop :=
  v.1 < u.1 ∧ v.2.1 ≤ u.2.1 ∧ checkDisk q R v.1 v.2.1 (poly v.2.2) ∧
  ∀ z : ℂ, ‖z‖ ≤ v.2.1 →
    dist ((poly v.2.2).eval z) ((poly u.2.2).eval z) ≤ e v.1

/-- 在第 a 轮删去所有后继均已被删去的顶点。 -/
def eraseAt (E : V → V → Prop) (a : Ordinal.{0}) (v : V) : Prop :=
  ∀ u, E u v → ∃ b : Set.Iio a, eraseAt E b.val u
termination_by a
decreasing_by exact b.property

def survives (q : ℝ) : Prop :=
  ∃ R : ℕ, 0 < R ∧ ∃ v, ¬ eraseAt (edge q R) ω₁ v

open scoped Classical in
def trunc : ℕ → ℝ
  | 0 => 0
  | n + 1 => let x := trunc n
             if survives (x + e (n+1)) then x + e (n+1) else x

end DiskSieve

/-- 精确值。第 n 项为 0 或 2^(-n-1)，前 N 项的余差至多 2^(-N)。 -/
noncomputable def OMA.answer : ℝ :=
  ∑' n : ℕ, (DiskSieve.trunc (n+1) - DiskSieve.trunc n)

namespace DiskSieve

lemma erased_iff (E : V → V → Prop) (v : V) :
    eraseAt E ω₁ v ↔ Acc E v := by
  constructor
  · suffices ∀ a : Ordinal.{0}, ∀ w, eraseAt E a w → Acc E w from this _ _
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro w hw
      rw [eraseAt] at hw
      refine Acc.intro w fun u hu => ?_
      obtain ⟨b, h⟩ := hw u hu
      exact ih b b.property u h
  · intro hv
    have aux : ∀ w : V, ∀ h : Acc E w, h.rank < ω₁ ∧ eraseAt E h.rank w := by
      intro w h
      induction h with
      | intro w h ih =>
        constructor
        · rw [Acc.rank_eq]
          apply Ordinal.iSup_lt_omega_one
          intro i
          exact (Cardinal.isSuccLimit_omega 1).succ_lt (ih i i.2).1
        · rw [eraseAt]
          exact fun u hu => ⟨⟨_, Acc.rank_lt_of_rel (Acc.intro w h) hu⟩, (ih u hu).2⟩
    rw [eraseAt]
    exact fun u hu => ⟨⟨_, (aux u (hv.inv hu)).1⟩, (aux u (hv.inv hu)).2⟩

lemma survives_iff (q : ℝ) :
    survives q ↔ ∃ R : ℕ, 0 < R ∧ ∃ v : ℕ → V, ∀ n, edge q R (v (n+1)) (v n) := by
  simp only [survives, erased_iff, not_acc_iff_exists_descending_chain]
  constructor
  · rintro ⟨R,hR,_,v,_,hv⟩
    exact ⟨R,hR,v,hv⟩
  · rintro ⟨R,hR,v,hv⟩
    exact ⟨R,hR,_,v,rfl,hv⟩

lemma epos (n : ℕ) : 0 < e n := by unfold e; positivity

lemma enull : Tendsto e atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma emono : Antitone e := by
  intro i j hij
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij

def c (f : ℂ → ℂ) (i : ℕ) := iteratedDeriv i f 0 * ((i ! : ℝ) : ℂ)⁻¹

lemma cp (p : ℂ[X]) (i : ℕ) : c p.eval i = p.coeff i := by
  have h : deriv^[i] p.eval = (derivative^[i] p).eval := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact funext fun _ => Polynomial.deriv _
  rw [c, iteratedDeriv_eq_iterate, h]
  simp only [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul, mul_right_comm, Nat.factorial_ne_zero]

def term (f : ℂ → ℂ) (r : ℝ) (i : ℕ) : ℝ := ‖c f i‖ * r ^ i

lemma cauchy {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r M : ℝ} (hr : 0 < r)
    (hM : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ M) (i : ℕ) : term f r i ≤ M := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hr
    (hf.diffContOnCl (s := Metric.ball (0 : ℂ) r)) (C := M)
    (fun z hz => hM z (by simpa [Metric.mem_sphere] using hz))
  have hi : (0:ℝ) < i ! := by positivity
  rw [term, c, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hi.le]
  rw [le_div_iff₀ (by positivity)] at h
  rw [mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ hi, mul_comm M]
  exact h

/-- 由差函数的 Cauchy 估计，同时控制所有阶的系数项。 -/
lemma perturb {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {r d : ℝ} (hr : 0 < r) (hd : ∀ z : ℂ, ‖z‖ = r → dist (f z) (g z) ≤ d)
    (i : ℕ) : term f r i ≤ term g r i + d := by
  have h := cauchy (hf.sub hg) hr
    (M := d) (fun z hz => by simpa [dist_eq_norm] using hd z hz) i
  have he : c (f - g) i = c f i - c g i := by
    rw [c,c,c,iteratedDeriv_sub hf.contDiff.contDiffAt hg.contDiff.contDiffAt, sub_mul]
  rw [term, he] at h
  have ht := mul_le_mul_of_nonneg_right (norm_le_norm_sub_add (c f i) (c g i))
    (pow_nonneg hr.le i)
  unfold term
  rw [add_mul] at ht
  linarith

def M (f : ℂ → ℂ) (r : ℝ) := ⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖
def mu (f : ℂ → ℂ) (r : ℝ) := ⨆ i, term f r i

lemma req (f : ℂ → ℂ) {r : ℝ} (hr : 0 < r) : Erdos513.ratio r f = mu f r / M f r := by
  unfold Erdos513.ratio mu M term c
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.ofReal_natCast, Complex.ofReal_inv]

lemma leM {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (z : ℂ)
    (hz : ‖z‖ = r) : ‖f z‖ ≤ M f r := by
  obtain ⟨b, hb⟩ := (isCompact_sphere (0 : ℂ) r).bddAbove_image hf.continuous.norm.continuousOn
  refine le_ciSup (f := fun w : {w : ℂ // ‖w‖ = r} => ‖f w‖) ?_ ⟨z,hz⟩
  refine ⟨b, ?_⟩
  rintro _ ⟨w,rfl⟩
  exact hb ⟨w.val, by simpa [Metric.mem_sphere] using w.property, rfl⟩

lemma tbd {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r) :
    BddAbove (Set.range (term f r)) :=
  ⟨M f r, by rintro _ ⟨i,rfl⟩; exact cauchy hf hr (leM hf) i⟩

lemma rnn (f : ℂ → ℂ) (r : ℝ) : 0 ≤ Erdos513.ratio r f :=
  div_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) (Real.iSup_nonneg fun _ => norm_nonneg _)

lemma rbd {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∀ᶠ r : ℝ in atTop, Erdos513.ratio r f ≤ 1 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [req f hr]
  have h : mu f r ≤ M f r := ciSup_le (cauchy hf hr (leM hf))
  by_cases he : M f r = 0
  · simp [he]
  exact (div_le_one (lt_of_le_of_ne (Real.iSup_nonneg fun _ => norm_nonneg _) (Ne.symm he))).2 h

abbrev Family := {f : ℂ → ℂ // Transcendental ℂ[X] f ∧ Differentiable ℂ f}

def beta (f : Family) := liminf (fun r => Erdos513.ratio r f) atTop

lemma beta_le (f : Family) : beta f ≤ 1 := by
  refine liminf_le_of_le (isBoundedUnder_of_eventually_ge (Eventually.of_forall (rnn f))) ?_
  intro b hb
  obtain ⟨_, hx, hy⟩ := (hb.and (rbd f.property.2)).exists
  exact hx.trans hy

lemma beta_nn (f : Family) : 0 ≤ beta f :=
  le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ (rbd f.property.2))
    (Eventually.of_forall (rnn f))

lemma beta_bd : BddAbove (Set.range beta) := ⟨1, by rintro _ ⟨f,rfl⟩; exact beta_le f⟩

lemma value_le : Erdos513.maxTermConstant ≤ 1 := by
  change (⨆ f, beta f) ≤ 1
  cases isEmpty_or_nonempty Family with
  | inl h => rw [Real.iSup_of_isEmpty]; exact zero_le_one
  | inr h => exact ciSup_le beta_le

lemma value_nn : 0 ≤ Erdos513.maxTermConstant := Real.iSup_nonneg beta_nn

lemma taylor {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun i => c f i * z ^ i) (f z) := by
  convert! Complex.hasSum_taylorSeries_of_entire hf 0 z using 1
  funext i
  simp only [c, smul_eq_mul, sub_zero, Complex.ofReal_natCast]
  ring

lemma high {f : ℂ → ℂ} (ht : Transcendental ℂ[X] f) (hf : Differentiable ℂ f)
    (n : ℕ) : ∃ i, n < i ∧ c f i ≠ 0 := by
  by_contra! h
  let p : ℂ[X] := ∑ i ∈ Finset.range (n+1), monomial i (c f i)
  have hp : f = algebraMap ℂ[X] (ℂ → ℂ) p := by
    funext z
    rw [algebraMap_algebraPi, coe_aeval_eq_eval, ← (taylor hf z).tsum_eq,
      tsum_eq_sum (s := Finset.range (n+1))]
    · simp [p, Polynomial.eval_finsetSum, eval_monomial]
    · intro i hi
      simp [h i (by simp at hi; omega)]
  exact ht (hp.symm ▸ (isAlgebraic_algebraMap (A := ℂ → ℂ) p))

lemma Mpos {f : ℂ → ℂ} (ht : Transcendental ℂ[X] f) (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) : 0 < M f r := by
  obtain ⟨i,_,hi⟩ := high ht hf 0
  exact lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr hi) (pow_pos hr i))
    (cauchy hf hr (leM hf) i)

lemma growth {f : ℂ → ℂ} (ht : Transcendental ℂ[X] f) (hf : Differentiable ℂ f)
    (n : ℕ) : ∃ z : ℂ, (n : ℝ) + 2 ≤ ‖z‖ ∧ ‖z‖ ^ n + 3 < ‖f z‖ := by
  obtain ⟨i,hi,hc⟩ := high ht hf n
  have hp := norm_pos_iff.mpr hc
  let r := (n:ℝ) + 3
  have hr : (n:ℝ) + 2 < r := by unfold r; linarith
  let s := max r (5 / ‖c f i‖)
  have hs : (n:ℝ) + 2 ≤ s := hr.le.trans (le_max_left _ _)
  have hs1 : 1 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs2 : 5 ≤ ‖c f i‖ * s := (div_le_iff₀' hp).mp (le_max_right _ _)
  by_contra! h
  have hc' := cauchy hf (zero_lt_one.trans_le hs1) (M := s ^ n + 3)
    (fun z hz => by simpa [hz] using h z (hz.symm ▸ hs)) i
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1 hi) hp.le
  rw [pow_succ] at hl
  unfold term at hc'
  nlinarith [mul_le_mul_of_nonneg_right hs2 (pow_nonneg (zero_le_one.trans hs1) n),
    one_le_pow₀ hs1 (n := n)]

/- 高斯有理系数表的稠密性。 -/
lemma gaussian (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a b : ℚ, ‖z - ((a : ℂ) + (b : ℂ) * Complex.I)‖ < δ := by
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show z.re - δ/2 < z.re by linarith)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show z.im - δ/2 < z.im by linarith)
  refine ⟨a,b,(Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ratCast_re,
    Complex.ratCast_im, mul_one, mul_zero, sub_zero, add_zero, zero_add]
  rw [abs_of_pos (sub_pos.mpr ha'), abs_of_pos (sub_pos.mpr hb')]
  linarith

lemma closePoly (p : ℂ[X]) (D : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : Table, ∀ z : ℂ, ‖z‖ ≤ D → dist (p.eval z) ((poly a).eval z) < δ := by
  induction p using Polynomial.induction_on' generalizing δ with
  | add p q ih jh =>
    obtain ⟨a,ha⟩ := ih (half_pos hδ)
    obtain ⟨b,hb⟩ := jh (half_pos hδ)
    refine ⟨a ++ b, fun z hz => ?_⟩
    rw [show poly (a ++ b) = poly a + poly b by simp [poly], eval_add, eval_add]
    exact (dist_add_add_le _ _ _ _).trans_lt (by linarith [ha z hz, hb z hz])
  | monomial i w =>
    obtain ⟨a,b,hab⟩ := gaussian w (show 0 < δ / ((D:ℝ)^i + 1) by positivity)
    refine ⟨[(i,a,b)], fun z hz => ?_⟩
    simp only [poly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      eval_monomial, dist_eq_norm, ← sub_mul, norm_mul, norm_pow]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      ((lt_div_iff₀ (by positivity)).mp hab)
    exact (pow_le_pow_left₀ (norm_nonneg z) hz i).trans (le_add_of_nonneg_right zero_le_one)

lemma closeEntire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (D : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : Table, ∀ z : ℂ, ‖z‖ ≤ D → dist (f z) ((poly a).eval z) < δ := by
  have hs := (taylor hf (D : ℂ)).summable.norm
  have hu := tendstoUniformlyOn_tsum_nat (s := {z : ℂ | ‖z‖ ≤ D})
    (f := fun i z => c f i * z ^ i) hs (by
      intro i z hz
      simp only [norm_mul, norm_pow, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz i) (norm_nonneg _))
  obtain ⟨N,hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hδ)).exists
  let p : ℂ[X] := ∑ i ∈ Finset.range N, monomial i (c f i)
  obtain ⟨a,ha⟩ := closePoly p D (half_pos hδ)
  refine ⟨a, fun z hz => (dist_triangle _ (p.eval z) _).trans_lt ?_⟩
  have hb : dist (f z) (p.eval z) < δ/2 := by
    simpa only [p, eval_finsetSum, eval_monomial, (taylor hf z).tsum_eq] using hN z hz
  linarith [ha z hz]

lemma diffnorm {x y : ℂ} {d : ℝ} (hd : dist x y ≤ d) : ‖x‖ ≤ ‖y‖ + d := by
  rw [dist_eq_norm] at hd
  linarith [norm_sub_norm_le x y]

lemma fit {f : ℂ → ℂ} (ht : Transcendental ℂ[X] f) (hf : Differentiable ℂ f)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {R : ℕ} (hR : 0 < R)
    (hb : ∀ r : ℝ, R ≤ r → q < Erdos513.ratio r f)
    (n D : ℕ) (hn : n ≤ D)
    (hg : ∃ z : ℂ, (n : ℝ) + 2 ≤ ‖z‖ ∧ ‖z‖ ≤ D ∧ ‖z‖ ^ n + 3 < ‖f z‖)
    (p : ℂ[X]) (hp : ∀ z : ℂ, ‖z‖ ≤ D → dist (f z) (p.eval z) < e n / 2) :
    checkDisk q R n D p := by
  refine ⟨hn, ?_, ?_⟩
  · obtain ⟨z,hz,hz',hz''⟩ := hg
    refine ⟨z,hz,hz',?_⟩
    have he : e n ≤ 1 := emono (Nat.zero_le n)
    linarith [diffnorm (hp z hz').le]
  intro z h1 h2
  have hr : 0 < ‖z‖ := lt_of_lt_of_le (by exact_mod_cast hR) h1
  have hx := hb ‖z‖ h1
  rw [req f hr, lt_div_iff₀ (Mpos ht hf hr)] at hx
  obtain ⟨i,hi⟩ := (lt_ciSup_iff (tbd hf hr)).mp hx
  have hl := perturb hf p.differentiable hr (d := e n / 2)
    (fun w hw => (hp w (hw.trans_le h2)).le) i
  conv_rhs at hl => rw [term, cp]
  have hy : q * ‖p.eval z‖ ≤ ‖p.coeff i‖ * ‖z‖ ^ i + e n := by
    have hd := diffnorm (show dist (p.eval z) (f z) ≤ e n / 2 by
      rw [dist_comm]; exact (hp z h2).le)
    have ha := mul_le_mul_of_nonneg_left hd hq.le
    have hc := mul_le_mul_of_nonneg_left (leM hf z rfl) hq.le
    linarith [mul_le_mul_of_nonneg_right hq1 (epos n).le]
  by_cases hi' : i ≤ p.natDegree
  · exact ⟨i,hi',hy⟩
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi'), norm_zero, zero_mul] at hy
    exact ⟨0, Nat.zero_le _, hy.trans (by simp)⟩

lemma below {q : ℝ} (hq : 0 < q) (h : q < Erdos513.maxTermConstant) : survives q := by
  have hq1 := h.le.trans value_le
  have : Nonempty Family := by
    by_contra! hh
    change q < ⨆ f, beta f at h
    rw [Real.iSup_of_isEmpty] at h
    exact h.not_ge hq.le
  obtain ⟨f,hf⟩ := (lt_ciSup_iff beta_bd).mp h
  obtain ⟨ht,hd⟩ := f.property
  obtain ⟨r,hr⟩ := eventually_atTop.1
    (eventually_lt_of_lt_liminf hf (isBoundedUnder_of_eventually_ge (Eventually.of_forall (rnn f))))
  obtain ⟨R,hR⟩ := exists_nat_gt (max r 0)
  have hR0 : 0 < R := by exact_mod_cast ((le_max_right r 0).trans_lt hR)
  have hb : ∀ s : ℝ, R ≤ s → q < Erdos513.ratio s f :=
    fun s hs => hr s ((le_max_left _ _).trans (hR.le.trans hs))
  choose z hz hz' using growth ht hd
  let D (n : ℕ) := ∑ i ∈ Finset.range (n+1), (i + ⌈‖z i‖⌉₊)
  have hD (n : ℕ) : n + ⌈‖z n‖⌉₊ ≤ D n :=
    Finset.single_le_sum (f := fun i => i + ⌈‖z i‖⌉₊) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hinc (n : ℕ) : D n ≤ D (n+1) := by
    unfold D
    rw [Finset.sum_range_succ _ (n+1)]
    exact Nat.le_add_right _ _
  choose a ha using fun n => closeEntire hd (D n) (half_pos (epos n))
  refine (survives_iff q).2 ⟨R,hR0,fun n => (n,D n,a n),fun n => ?_⟩
  refine ⟨Nat.lt_succ_self _,hinc n,fit ht hd hq hq1 hR0 hb n (D n) (by have := hD n; omega)
    ⟨z n,hz n,?_,hz' n⟩ _ (ha n),?_⟩
  · exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_left _ n).trans (hD n))
  · intro w hw
    have hw' := hw.trans (Nat.cast_le.mpr (hinc n))
    refine (dist_triangle _ (f.val w) _).trans ?_
    rw [dist_comm _ (f.val w)]
    change dist (f.val w) ((poly (a n)).eval w) +
      dist (f.val w) ((poly (a (n+1))).eval w) ≤ e n
    linarith [ha n w hw, ha (n+1) w hw', emono (Nat.le_succ n)]

/- 任意一列点上的超多项式增长都排除代数关系。
   先除去单个 f，再在假设的代数关系中除以 f 的最高次幂。 -/
lemma rapid {z : ℕ → ℂ} {f : ℂ → ℂ}
    (hz : ∀ n : ℕ, (n:ℝ) + 2 ≤ ‖z n‖) (hg : ∀ n, ‖z n‖ ^ n < ‖f (z n)‖)
    (p : ℂ[X]) : Tendsto (fun n => p.eval (z n) / f (z n)) atTop (𝓝 0) := by
  have htop : Tendsto (fun n => ‖z n‖) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [hz n]) tendsto_natCast_atTop_atTop
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    simpa only [eval_add, add_div, add_zero] using ih.add jh
  | monomial k a =>
    have hm : Tendsto (fun n => (z n) ^ k / f (z n)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
        (tendsto_inv_atTop_zero.comp htop)
      filter_upwards [eventually_gt_atTop k] with n hn
      have h1 : 1 ≤ ‖z n‖ := by linarith [hz n, Nat.cast_nonneg (α := ℝ) n]
      have h2 := (pow_nonneg (norm_nonneg _) n).trans_lt (hg n)
      simp only [Function.comp_apply, norm_div, norm_pow]
      rw [← one_div, div_le_div_iff₀ h2 (zero_lt_one.trans_le h1), one_mul, ← pow_succ]
      exact (pow_le_pow_right₀ h1 hn).trans (hg n).le
    simpa only [eval_monomial, mul_div_assoc, mul_zero] using hm.const_mul a

lemma transcend {z : ℕ → ℂ} {f : ℂ → ℂ}
    (hz : ∀ n : ℕ, (n:ℝ) + 2 ≤ ‖z n‖) (hg : ∀ n, ‖z n‖ ^ n < ‖f (z n)‖) :
    Transcendental ℂ[X] f := by
  rintro ⟨P,hP,hzero⟩
  let d := P.natDegree
  have hn (n : ℕ) : f (z n) ≠ 0 :=
    norm_pos_iff.mp ((pow_nonneg (norm_nonneg _) n).trans_lt (hg n))
  have hinv : Tendsto (fun n => (f (z n))⁻¹) atTop (𝓝 0) := by
    simpa using rapid hz hg 1
  let A (i n : ℕ) := (P.coeff i).eval (z n) * (f (z n)) ^ i / (f (z n)) ^ d
  have ha (i : ℕ) (hi : i ∈ Finset.range d) : Tendsto (A i) atTop (𝓝 0) := by
    have hi' := Finset.mem_range.mp hi
    have he : d = i + 1 + (d - (i + 1)) := by omega
    have hh := (rapid hz hg (P.coeff i)).mul (hinv.pow (d - (i+1)))
    rw [zero_mul] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    dsimp [A]
    conv_rhs => rw [he, pow_add, pow_succ]
    rw [inv_pow]
    field_simp [hn n]
  have ht : Tendsto (fun n => ∑ i ∈ Finset.range d, A i n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range d) ha
  have hlead : Tendsto (fun n => P.leadingCoeff.eval (z n)) atTop (𝓝 0) := by
    have hu := ht.neg
    rw [neg_zero] at hu
    refine hu.congr' (Eventually.of_forall fun n => ?_)
    have he := congrFun hzero (z n)
    rw [aeval_eq_sum_range, Finset.sum_range_succ] at he
    simp only [Algebra.smul_def, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply,
      algebraMap_algebraPi, coe_aeval_eq_eval, Pi.zero_apply] at he
    have hd : (f (z n)) ^ d ≠ 0 := pow_ne_zero d (hn n)
    change -(∑ i ∈ Finset.range d, (P.coeff i).eval (z n) * (f (z n)) ^ i /
      (f (z n)) ^ d) = (P.coeff d).eval (z n)
    rw [← Finset.sum_div, ← neg_div, div_eq_iff hd, neg_eq_iff_add_eq_zero]
    exact he
  by_cases hdeg : 0 < P.leadingCoeff.degree
  · have htop : Tendsto (fun n => ‖z n‖) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith [hz n]) tendsto_natCast_atTop_atTop
    have ht' := P.leadingCoeff.tendsto_norm_atTop hdeg htop
    obtain ⟨n,hl,hr⟩ := ((ht'.eventually (eventually_gt_atTop 1)).and
      (hlead.norm.eventually (gt_mem_nhds (by norm_num : ‖(0:ℂ)‖ < 1)))).exists
    exact (not_lt_of_ge (le_of_lt hl)) hr
  · have he := eq_C_of_degree_le_zero (le_of_not_gt hdeg)
    rw [show (fun n => P.leadingCoeff.eval (z n)) =
        (fun _ : ℕ => P.leadingCoeff.coeff 0) by funext n; conv_lhs => rw [he, eval_C]] at hlead
    have hc := tendsto_nhds_unique tendsto_const_nhds hlead
    exact (leadingCoeff_ne_zero.mpr hP) (he.trans (by rw [hc, map_zero]))

/- 由一条未被剪掉的链恢复整函数。每个圆盘上的尾误差一致有界。 -/
lemma chainLimit (P : ℕ → ℂ[X]) (D : ℕ → ℕ) (hD : Monotone D)
    (hN : ∀ n, n ≤ D n)
    (hs : ∀ n (z : ℂ), ‖z‖ ≤ D n → dist ((P n).eval z) ((P (n+1)).eval z) ≤ e n) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ n (z : ℂ), ‖z‖ ≤ D n → dist ((P n).eval z) (f z) ≤ 2 * e n := by
  let u (z : ℂ) (n : ℕ) := (P n).eval z
  have step (z : ℂ) (n : ℕ) (hz : ‖z‖ ≤ D n) (k : ℕ) :
      dist (u z (k+n)) (u z (k+1+n)) ≤ e n * (1/2:ℝ)^k := by
    rw [show k+1+n = k+n+1 by omega]
    have hk := hs (k+n) z (hz.trans (Nat.cast_le.mpr (hD (Nat.le_add_left n k))))
    simpa only [e, pow_add, mul_comm] using hk
  have ex (z : ℂ) : ∃ w, Tendsto (u z) atTop (𝓝 w) := by
    obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
    have hz := hn.le.trans (Nat.cast_le.mpr (hN n))
    have h := cauchySeq_of_le_geometric (f := fun k => u z (k+n))
      (1/2) (e n) (by norm_num) (step z n hz)
    obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete h
    exact ⟨w, (tendsto_add_atTop_iff_nat n).mp hw⟩
  choose f hf using ex
  have hb (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ D n) : dist ((P n).eval z) (f z) ≤ 2 * e n := by
    have ha := dist_le_of_le_geometric_of_tendsto₀ (f := fun k => u z (k+n))
      (1/2) (e n) (by norm_num) (step z n hz) ((tendsto_add_atTop_iff_nat n).mpr (hf z))
    rw [zero_add, show e n / (1 - 1/2) = 2 * e n by ring] at ha
    exact ha
  refine ⟨f,?_,hb⟩
  have hu : TendstoLocallyUniformly (fun n => (P n).eval) f atTop := by
    apply Metric.tendstoLocallyUniformly_iff.mpr
    intro δ hδ x
    refine ⟨{z : ℂ | ‖z‖ < ‖x‖ + 1}, continuous_norm.continuousAt
      (gt_mem_nhds (by linarith : ‖x‖ < ‖x‖ + 1)), ?_⟩
    filter_upwards [enull.eventually (gt_mem_nhds (half_pos hδ)),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (‖x‖+1))]
      with n hn hxn
    intro z hz
    change e n < δ / 2 at hn
    have hz' : ‖z‖ ≤ D n :=
      (show ‖z‖ < ‖x‖ + 1 from hz).le.trans (hxn.trans (Nat.cast_le.mpr (hN n)))
    rw [dist_comm]
    exact (hb n z hz').trans_lt (by linarith)
  exact differentiableOn_univ.mp ((tendstoLocallyUniformlyOn_univ.mpr hu).differentiableOn
    (Eventually.of_forall fun n => (P n).differentiable.differentiableOn) isOpen_univ)

/-- 取极限时允许每一步选取的项数不同。圆周误差、系数误差和检验容差之和至多为 5·2⁻ⁿ。 -/
lemma pass {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {R : ℕ} (hR : 0 < R)
    {k D : ℕ → ℕ} (hk : ∀ n, n ≤ k n)
    {P : ℕ → ℂ[X]} (hp : ∀ n, checkDisk q R (k n) (D n) (P n))
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : ∀ n (z : ℂ), ‖z‖ ≤ D n → dist ((P n).eval z) (f z) ≤ 2 * e n)
    (z : ℂ) (hz : (R : ℝ) ≤ ‖z‖) : q * ‖f z‖ ≤ mu f ‖z‖ := by
  have hr : 0 < ‖z‖ := lt_of_lt_of_le (by exact_mod_cast hR) hz
  have ht : Tendsto (fun n => mu f ‖z‖ + 5 * e n) atTop (𝓝 (mu f ‖z‖)) := by
    simpa using (enull.const_mul 5).const_add (mu f ‖z‖)
  refine ge_of_tendsto ht ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ‖z‖)]
    with n hn
  have hd : ‖z‖ ≤ D n := hn.trans (Nat.cast_le.mpr ((hk n).trans (hp n).1))
  obtain ⟨i,_,hi⟩ := (hp n).2.2 z hz hd
  have hc := perturb (P n).differentiable hf hr (d := 2 * e n)
    (fun w hw => hb n w (hw.trans_le hd)) i
  have hu : term f ‖z‖ i ≤ mu f ‖z‖ := le_ciSup (tbd hf hr) i
  rw [term,cp] at hc
  have hx := diffnorm (show dist (f z) ((P n).eval z) ≤ 2 * e n by
    rw [dist_comm]; exact hb n z hd)
  have hy := mul_le_mul_of_nonneg_left hx hq.le
  linarith [emono (hk n),mul_le_mul_of_nonneg_right hq1 (epos n).le]

lemma above {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (h : survives q) :
    q ≤ Erdos513.maxTermConstant := by
  obtain ⟨R,hR,v,hv⟩ := (survives_iff q).mp h
  let k (n : ℕ) := (v n).1
  let D (n : ℕ) := (v n).2.1
  let P (n : ℕ) := poly (v n).2.2
  have hk : ∀ n, n ≤ k n := (strictMono_nat_of_lt_succ (f := k) fun n => (hv n).1).id_le
  have hD : Monotone D := monotone_nat_of_le_succ fun n => (hv n).2.1
  have hp : ∀ n, checkDisk q R (k n) (D n) (P n) := fun n => (hv n).2.2.1
  obtain ⟨f,hf,hb⟩ := chainLimit P D hD (fun n => (hk n).trans (hp n).1)
    (fun n z hz => ((hv n).2.2.2 z hz).trans (emono (hk n)))
  choose z hz hz' hg using fun n => (hp n).2.1
  have hl (n : ℕ) : (n:ℝ) + 2 ≤ ‖z n‖ :=
    (add_le_add (Nat.cast_le.mpr (hk n)) (le_refl 2)).trans (hz n)
  have ht : Transcendental ℂ[X] f := by
    apply transcend hl
    intro n
    have h1 : 1 ≤ ‖z n‖ := by linarith [hl n,Nat.cast_nonneg (α := ℝ) n]
    have he : e n ≤ 1 := emono (Nat.zero_le n)
    linarith [diffnorm (hb n (z n) (hz' n)), hg n, pow_le_pow_right₀ h1 (hk n)]
  refine le_trans ?_ (le_ciSup beta_bd (⟨f,ht,hf⟩ : Family))
  refine le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ (rbd hf)) ?_
  filter_upwards [eventually_ge_atTop (R:ℝ)] with r hr
  have hr0 : 0 < r := (show (0:ℝ) < R by exact_mod_cast hR).trans_le hr
  change q ≤ Erdos513.ratio r f
  rw [req f hr0, le_div_iff₀ (Mpos ht hf hr0), mul_comm, ← le_div_iff₀ hq]
  have : Nonempty {w : ℂ // ‖w‖ = r} :=
    ⟨⟨r, by simp [Real.norm_of_nonneg hr0.le]⟩⟩
  refine ciSup_le fun w => (le_div_iff₀ hq).mpr ?_
  rw [mul_comm]
  simpa only [w.property] using pass hq hq1 hR hk hp hf hb w.val (hr.trans_eq w.property.symm)

lemma interval (n : ℕ) :
    0 ≤ trunc n ∧ trunc n ≤ Erdos513.maxTermConstant ∧
    Erdos513.maxTermConstant ≤ trunc n + e n ∧ trunc n + e n ≤ 1 := by
  induction n with
  | zero => simpa [trunc,e] using And.intro value_nn value_le
  | succ n ih =>
    obtain ⟨h0,h1,h2,h3⟩ := ih
    have he : e (n+1) = e n / 2 := by unfold e; rw [pow_succ]; ring
    have hp : 0 < trunc n + e (n+1) := add_pos_of_nonneg_of_pos h0 (epos _)
    have hl : trunc n + e (n+1) ≤ 1 := by linarith [epos n]
    rw [trunc]
    split
    · next h => exact ⟨hp.le, above hp hl h, by linarith, by linarith⟩
    · next h => exact ⟨h0,h1, le_of_not_gt (fun hx => h (below hp hx)), hl⟩

lemma digits (n : ℕ) : trunc (n+1) - trunc n = 0 ∨ trunc (n+1) - trunc n = e (n+1) := by
  rw [trunc]
  split <;> simp

lemma series : HasSum (fun n => trunc (n+1) - trunc n) Erdos513.maxTermConstant := by
  have h (n : ℕ) : 0 ≤ trunc (n+1) - trunc n := by
    rcases digits n with he | he
    · exact he.ge
    · exact (epos _).le.trans_eq he.symm
  rw [hasSum_iff_tendsto_nat_of_nonneg h]
  simp only [Finset.sum_range_sub, show trunc 0 = 0 from rfl, sub_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n => Erdos513.maxTermConstant - e n) (h := fun _ => Erdos513.maxTermConstant)
  · simpa using (tendsto_const_nhds (x := Erdos513.maxTermConstant)).sub enull
  · exact tendsto_const_nhds
  · intro n
    exact sub_le_iff_le_add.mpr (interval n).2.2.1
  · intro n
    exact (interval n).2.1

end DiskSieve

theorem OMA.solution : Erdos513.erdos_513.answer = OMA.answer → type_of% @Erdos513.erdos_513 := by
  intro h
  rw [h]
  exact DiskSieve.series.tsum_eq.symm

end
