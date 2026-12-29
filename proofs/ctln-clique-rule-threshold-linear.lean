import OMAStatements.S_ctln_clique_rule_threshold_linear

/-!
反证的思路。N 为缺边矩阵，L 为其中的 1 的个数，J 为全一矩阵。令
t = ε/(δ+ε)，a = (1-ε)/(δ+ε)，C = na，B = N+aJ。假设 q ≥ cn 且 n 无界。
B 的特征值满足 Re λ ≥ -t，nt ≤ 1/c 且 (nt)² ≤ C/c。正固定点保证 N 的任一非零行
所指向的行仍非零，故 N 含有有向圈，ρ(B) ≥ ρ(N) ≥ 1。非零特征值共 m 个。
它们的实部和为 C，平方的实部和至少 C²+2CL/n，m ≤ min(n,L+1)。
从 ∑|λ|² ≤ 2(C+2nt)² 知 C 有正常数下界，二阶迹又给出 L = O(n)。
去掉实部最大的一个 λ₀ 后，其余实部绝对值总和为 O(mt)，且 |λ₀| = O(C)。

令 P(X) = det(I-XB)，F(s) = ∑ |Pᵢ| sⁱ。以下 H 表示固定半径，代码中写作 exp H。
关键是对任意固定 H ≥ 1 和 η > 0，
当 n 充分大时，F(H) ≤ O(1) C H exp(η L)。取足够小的固定 θ > 0。
用一条缺边两端总度的较大值对它分层。在有限个不相交区间中选取一个区间
(d,d+16d²/θ⁵]，使属于它的缺边数至多 θ²L。取 s 为 θ/d 或 θ/(4d)，使 |1-Cs| ≥ (1+Cs)/4。
右乘 (I-saJ)⁻¹ 将 P(s)/(1-Cs) 化为 det(I-sN+xsNJ/n)，其中 |x| ≤ 4。
两边各乘对角元 wᵢ = 1/(1+θ²s²degᵢ) 的矩阵 W，行列式损失至多 exp(4θ²s²L)。
保留低度端点间的 WNW，把它拆成严格上下三角阵 T,U。此时矩阵为 I-s(T+U)+E，
tr E ≤ 4sL/n，‖E‖²_F = O(θ²s²L)。这是因为总度超过区间上端的顶点有 wᵢ ≤ θ，
且 ‖WNJW/n‖²_F ≤ L/(nθ²s²)。依次左乘 I+sT 和 I+sU，两个乘子的行列式都是 1。
每次消去一项，误差的平方范数仍为 O(θ²s²L)，迹至多增加 O(θs²L)。
再用 |det(I+E)| ≤ exp(tr E+‖E‖²_F/2)。因 λ₀ 的实部与 C 相差 O(mt)，
其余实部绝对值和为 O(mt)，比较特征值乘积得 ∏_{λ≠λ₀}(1+s²|λ|²) ≤ exp(O(θs²L))。
用 (1+Hy)² ≤ (1+H²/(k s²))(1+s²y²)^k，取 k 约为 H²/(ηs²)，即得所需估计。

D = det(I-XN) 非常数，P = D - aX(nD + XE)，其中 D,E 为整系数多项式，
各系数绝对值至多 exp(3L)。取 α 很小，再取 H 足够大，则 i≥2 且 i-1≥αL 时
|Pᵢ| < C exp(-6L)/4。若 n>2exp(3L)，考察 i=deg D+1 得 deg D<αL，
于是这些高次项皆为 -a 倍的整数。若 n≤2exp(3L)，这些高次项的两个整数坐标
组成的所有二阶子式都小于 1，故为 0。两种情形下 L 都趋于无穷，且非零高次项
的绝对值之比不超过 exp(3L)。

最后取固定小常数 b，终点半径 R = 1/(2000000t)。由二阶迹可令 m≥bL。
对 Rλ 按模是否超过 4 分组。要么大组数目 ≥ bL，要么小组实部和 ≤ -bL。
在后一种情形，用小组在 bR/1024 处的取值作下界。两种情形都对大组逐项
使用反三角不等式。得 F(R) ≥ exp(βL) F(rR)，β=b²/100000，r=b²/10⁸。
而固定 H 处由 F(rH) ≥ rHC 及上界，取 η<β 则有反向不等式。取临界半径
s ∈ [H,R] 使两边相等。由于 s Re λ ≥ -1/2000000，逐因子估计给出
F(rs)^4095 F(16s) ≤ exp(m/4) F(s)^4096。于是 F(s) 的最大项下标 i
大于 2αL 且小于 m/2。比较它和最高项，得到 |Pᵢ| > exp(3L)|Pₘ|，矛盾。
-/

open OMA.S_ctln_clique_rule_threshold_linear
open Matrix Polynomial Finset Real
noncomputable section
namespace Clique

-- 加权系数绝对值之和。乘以一个一次因子时，正反两个三角不等式都要用。
def mass (p : ℂ[X]) (r : ℝ) := p.sum fun i a => ‖a‖ * r ^ i

lemma mass_nn (p : ℂ[X]) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ mass p r :=
  sum_nonneg fun _ _ => by positivity

lemma mass_coeff (p : ℂ[X]) {r : ℝ} (hr : 0 ≤ r) (i : ℕ) :
    ‖p.coeff i‖ * r ^ i ≤ mass p r := by
  by_cases hi : i ∈ p.support
  · exact single_le_sum (f := fun j => ‖p.coeff j‖ * r ^ j) (fun _ _ => by positivity) hi
  · rw [notMem_support_iff.mp hi, norm_zero, zero_mul]
    exact mass_nn p hr

lemma mass_eval (p : ℂ[X]) {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖p.eval z‖ ≤ mass p r := by
  rw [eval_eq_sum, sum_def]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz i) (norm_nonneg _)

lemma mass_add (p q : ℂ[X]) {r : ℝ} (hr : 0 ≤ r) :
    mass (p + q) r ≤ mass p r + mass q r := by
  let n := (p+q).natDegree + p.natDegree + q.natDegree + 1
  have hu (a : ℂ[X]) (ha : a.natDegree < n) :
      mass a r = ∑ i ∈ range n, ‖a.coeff i‖ * r ^ i :=
    a.sum_over_range' (by simp) n ha
  rw [hu _ (by unfold n; omega), hu p (by unfold n; omega), hu q (by unfold n; omega),
    ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [coeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

lemma mass_shift (p : ℂ[X]) (a : ℂ) (r : ℝ) :
    mass (C a * p * X) r = r * ‖a‖ * mass p r := by
  unfold mass
  rw [sum_over_range' _ (by simp) (p.natDegree+2) (by
    have h := natDegree_mul_le (p := C a * p) (q := X)
    have g := natDegree_mul_le (p := C a) (q := p)
    rw [natDegree_X] at h
    rw [natDegree_C] at g
    omega), sum_over_range p (by simp), sum_range_succ', Finset.mul_sum]
  simp only [coeff_mul_X_zero, norm_zero, zero_mul, add_zero, coeff_mul_X, coeff_C_mul,
    norm_mul, pow_succ]
  apply sum_congr rfl
  intros
  ring

def lin (a : ℂ) := (1 - C a * X : ℂ[X])

lemma mass_factor (p : ℂ[X]) (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    mass (lin a * p) r ≤ (1 + r * ‖a‖) * mass p r ∧
    (r * ‖a‖ - 1) * mass p r ≤ mass (lin a * p) r := by
  constructor
  · have h := mass_add p (C (-a) * p * X) hr
    rw [mass_shift, norm_neg] at h
    rw [show lin a * p = p + C (-a) * p * X by unfold lin; rw [map_neg]; ring]
    linarith only [h]
  · have hn (q : ℂ[X]) : mass (-q) r = mass q r := by
      simp [mass, sum_def]
    have t := mass_add p (-(lin a * p)) hr
    rw [hn, show p + -(lin a * p) = C a * p * X by unfold lin; ring, mass_shift] at t
    linarith only [t]

variable {ι : Type} (S : Finset ι) (u : ι → ℂ)

def poly := ∏ i ∈ S, lin (u i)

lemma poly_eval (z : ℂ) : (poly S u).eval z = ∏ i ∈ S, (1 - u i * z) := by
  simp [poly, lin, eval_prod]

lemma mass_upper {r : ℝ} (hr : 0 ≤ r) :
    mass (poly S u) r ≤ ∏ i ∈ S, (1 + r * ‖u i‖) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [poly, prod_empty, prod_empty, mass, sum_over_range _ (by simp)]
    simp
  | @insert i S hi ih =>
    rw [poly, prod_insert hi, prod_insert hi]
    exact (mass_factor _ _ hr).1.trans (mul_le_mul_of_nonneg_left ih (by positivity))

lemma mass_lower (T : Finset ι) (ht : Disjoint T S) {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i ∈ T, 1 ≤ r * ‖u i‖) :
    (∏ i ∈ T, (r * ‖u i‖ - 1)) * mass (poly S u) r ≤
      mass (poly T u * poly S u) r := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [poly]
  | @insert i T hi ih =>
    unfold poly
    rw [prod_insert hi, prod_insert hi, mul_assoc (_ - 1), mul_assoc (lin _)]
    refine le_trans ?_ (mass_factor _ _ hr).2
    exact mul_le_mul_of_nonneg_left
      (ih (disjoint_insert_left.mp ht).2 (fun j hj => hx j (mem_insert_of_mem hj)))
      (sub_nonneg.mpr (hx _ (mem_insert_self ..)))



-- 在特征值实部有下界的尺度内，系数总量不能骤然从低次项跳到高次项。
lemma mass_pos (r : ℝ) (hr : 0 ≤ r) : 0 < mass (poly S u) r := by
  have h := mass_eval (poly S u) (z := 0) (by simpa using hr)
  rw [poly_eval] at h
  simp only [mul_zero, sub_zero, prod_const_one, norm_one] at h
  exact lt_of_lt_of_le zero_lt_one h

lemma mod_sq (z : ℂ) (s : ℝ) :
    ‖1 - z * (s : ℂ)‖ ^ 2 = 1 - 2 * (s * z.re) + (s * ‖z‖)^2 := by
  rw [Complex.sq_norm, mul_pow, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

set_option maxHeartbeats 1000000 in
lemma mass_growth_aux (x y r : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (hr' : r ≤ 1/1000000) (hb : 1 - 1/1000000 + x^2 ≤ y^2) :
    (1 + r*x)^4095 * (1 + 16*x) ≤ exp (1/4) * y^4096 := by
  have hl : 1 + x / 100 ≤ exp (1/16384) * y := by
    have he := Real.add_one_le_exp (1/16384)
    have hm : 1 + x / 100 ≤ (1/16384+1) * y := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left hb
        (by norm_num : (0 : ℝ) ≤ (1/16384+1)^2),
        sq_nonneg (x - 1/100), sq_nonneg x]
    exact hm.trans (mul_le_mul_of_nonneg_right he hy)
  have hk : (1 + r*x)^4095 * (1 + 16*x) ≤ (1 + x/100)^4096 := by
    let a := 1 + r*x
    let b := x/200
    have ha : 0 ≤ a := by unfold a; positivity
    have ha' : a + b ≤ 1 + x/100 := by
      unfold a b
      nlinarith
    have hh : a^4095 * (1 + 16*x) ≤ (a+b)^4096 := by
      have aux (k : ℕ) : a^k * (a + (k+1 : ℝ)*b) ≤ (a+b)^(k+1) := by
        induction k with
        | zero => simp
        | succ k ih =>
          have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ a + b by unfold b; positivity)
          rw [pow_succ a, pow_succ (a+b) (k+1), Nat.cast_succ]
          apply le_trans _ h
          have hp : 0 ≤ a^k * (k+1 : ℝ) * b^2 := by positivity
          linarith only [hp]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg ha _)) (aux 4095)
      unfold a b
      push_cast
      nlinarith
    exact hh.trans (pow_le_pow_left₀ (show 0 ≤ a+b by unfold b; positivity) ha' _)
  refine hk.trans ((pow_le_pow_left₀ (by positivity) hl 4096).trans ?_)
  rw [mul_pow, ← Real.exp_nat_mul]
  norm_num

set_option maxHeartbeats 1000000 in
lemma growth {r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/1000000) (hs : 0 ≤ s)
    (hx : ∀ i ∈ S, -(1/2000000) ≤ s * (u i).re) :
    mass (poly S u) (r*s) ^ 4095 * mass (poly S u) (16*s) ≤
      exp (S.card / 4) * mass (poly S u) s ^ 4096 := by
  have h := mass_eval (poly S u) (z := -(s : ℂ)) (r := s) (by simp [abs_of_nonneg hs])
  rw [poly_eval, norm_prod] at h
  refine (mul_le_mul (pow_le_pow_left₀ (mass_nn _ (by positivity))
    (mass_upper S u (mul_nonneg hr hs)) 4095) (mass_upper S u (by positivity : 0 ≤ 16*s))
    (mass_nn _ (by positivity)) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h 4096) (exp_pos _).le)
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_pow,
    show exp (S.card / 4) = ∏ _i ∈ S, exp (1/4) by
      rw [prod_const, ← Real.exp_nat_mul]; congr 1; ring, ← prod_mul_distrib]
  apply prod_le_prod (fun i _ => by positivity)
  intro i hi
  rw [mul_assoc, mul_assoc (16:ℝ)]
  apply mass_growth_aux _ _ _ (by positivity) (by positivity) hr hr'
  rw [← Complex.ofReal_neg, mod_sq]
  nlinarith [hx i hi]


-- 在给定半径处将乘积分为大、小两部分。
lemma exp_minor {x : ℝ} (h : |x| ≤ 1/2) :
    exp (-x - 2*x^2) ≤ 1 - x := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have h1 : 0 < 1-x := by linarith
  rw [show -x - 2*x^2 = -(x + 2*x^2) by ring, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp (x+2*x^2)) h1.le,
    mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

set_option maxHeartbeats 1000000 in
lemma small_factor (a : ℂ) {r s d : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hd' : d ≤ 1/8) (ha : s * ‖a‖ ≤ 4) :
    exp (-(d * (s*a.re)) - 32*d^2 - 4*r) * (1 + r*s*‖a‖) ≤ ‖1 - a * ↑(d*s)‖ := by
  have hw : |s*a.re| ≤ 4 := by
    rw [abs_mul, abs_of_nonneg hs]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hs).trans ha
  have hx : |d * (s*a.re)| ≤ 4*d := by
    rw [abs_mul, abs_of_nonneg hd, mul_comm 4]
    gcongr
  have hb : 1 + r*s*‖a‖ ≤ exp (4*r) := by
    nlinarith [mul_le_mul_of_nonneg_left ha hr, add_one_le_exp (4*r)]
  refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans ?_
  rw [← exp_add, sub_add_cancel]
  refine le_trans (exp_le_exp.mpr ?_) ((exp_minor (hx.trans (by linarith))).trans ?_)
  · nlinarith [sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2]
  · apply le_trans _ (Complex.re_le_norm _)
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    exact le_of_eq (by ring)

lemma large_factor {r x : ℝ} (hr : r ≤ 1/16) (hx : 4 ≤ x) :
    exp (1/2) * (1 + r*x) ≤ x - 1 := by
  have he : exp (1/2) ≤ 2 := by
    have h := Real.exp_one_lt_three
    rw [show (1 : ℝ) = 1/2+1/2 by norm_num, exp_add] at h
    nlinarith
  have hx' : 0 ≤ x := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hr hx',
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hx') (exp_pos (1/2)).le,
    mul_le_mul_of_nonneg_right he hx']

set_option maxHeartbeats 1000000 in
lemma split_mass (T : Finset ι) (ht : Disjoint T S) {r s d : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1/16) (hs : 0 ≤ s) (hd : 0 ≤ d) (hd' : d ≤ 1/8)
    (ha : ∀ i ∈ S, s * ‖u i‖ ≤ 4) (hb : ∀ i ∈ T, 4 ≤ s * ‖u i‖) :
    exp ((T.card : ℝ)/2 - d * (∑ i ∈ S, s * (u i).re) - S.card * (32*d^2 + 4*r)) *
       mass (poly T u * poly S u) (r*s) ≤ mass (poly T u * poly S u) s := by
  classical
  have he : poly T u * poly S u = poly (T ∪ S) u := (prod_union ht).symm
  have hm := mass_upper (T ∪ S) u (mul_nonneg hr hs)
  rw [← he, prod_union ht] at hm
  refine le_trans (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
    (le_trans ?_ (mass_lower S u T ht hs (fun i hi => le_trans (by norm_num) (hb i hi))))
  have hh := mass_eval (poly S u) (z := ↑(d*s)) (r := s) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd hs)]
    nlinarith)
  rw [poly_eval, norm_prod] at hh
  have ee : (T.card : ℝ)/2 - d * (∑ i ∈ S, s * (u i).re) - S.card * (32*d^2 + 4*r) =
      (∑ _i ∈ T, (1:ℝ)/2) + ∑ i ∈ S, (-(d * (s*(u i).re)) - 32*d^2 - 4*r) := by
    simp only [sum_sub_distrib, sum_neg_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [ee, exp_add, Real.exp_sum, Real.exp_sum, mul_mul_mul_comm, ← prod_mul_distrib,
      ← prod_mul_distrib]
  refine mul_le_mul ?_ (le_trans ?_ hh) (by positivity)
    (prod_nonneg (fun i hi => by linarith [hb i hi]))
  · apply prod_le_prod (fun i _ => by positivity)
    intro i hi
    rw [mul_assoc]
    exact large_factor hr' (hb i hi)
  · exact prod_le_prod (fun i _ => by positivity) (fun i hi => small_factor _ hr hs hd hd' (ha i hi))


lemma real_sq_sum_bound (v : ι → ℝ) (h : ∀ i ∈ S, -1 ≤ v i) :
    ∑ i ∈ S, v i ^ 2 ≤ ((∑ i ∈ S, v i) + 2*S.card)^2 := by
  have ha : ∑ i ∈ S, |v i| ≤ (∑ i ∈ S, v i) + 2*S.card := by
    have hu : ∑ i ∈ S, |v i| ≤ ∑ i ∈ S, (v i + 2) := by
      apply sum_le_sum
      intro i hi
      exact abs_le.mpr ⟨by linarith [h i hi], by linarith⟩
    simpa [sum_add_distrib, mul_comm] using hu
  have hleft : ∑ i ∈ S, v i ^ 2 ≤ (∑ i ∈ S, |v i|)^2 := by
    rw [sq, Finset.sum_mul]
    apply sum_le_sum
    intro i hi
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => |v j|)
      (fun _ _ => abs_nonneg _) hi) (abs_nonneg _)
  exact hleft.trans (pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) ha 2)

set_option maxHeartbeats 1000000 in
lemma split_trace (T : Finset ι) {L b D s : ℝ} (hL : 0 < L) (hb : 0 < b)
    (hd : 64 ≤ b*D) (hD : b*L ≤ D) (hs : 0 ≤ s) (hc : (S.card : ℝ) ≤ 2*L)
    (hh : ∀ i ∈ S, s * ‖u i‖ ≤ 4) (ht : ∀ i ∈ T, -1 ≤ s * (u i).re)
    (h1 : (∑ i ∈ S, s * (u i).re) + (∑ i ∈ T, s * (u i).re) = D)
    (h2 : D^2 + 20*b*D*L ≤ (∑ i ∈ S, (s * (u i).re)^2) + ∑ i ∈ T, (s * (u i).re)^2) :
    b*L ≤ T.card ∨ (∑ i ∈ S, s * (u i).re) ≤ -(b*L) := by
  by_contra! h
  have hu : ∑ i ∈ S, (s * (u i).re)^2 ≤ 32*L := by
    calc
      _ ≤ ∑ _i ∈ S, (4:ℝ)^2 := by
        apply sum_le_sum
        intro i hi
        rw [← sq_abs, abs_mul, abs_of_nonneg hs]
        exact pow_le_pow_left₀ (by positivity)
          ((mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hs).trans (hh i hi)) 2
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; linarith
  have hlow : 0 ≤ (∑ i ∈ T, s * (u i).re) + 2*T.card := by
    have he := sum_le_sum ht
    rw [sum_const, nsmul_eq_mul] at he
    linarith [Nat.cast_nonneg (α := ℝ) T.card]
  have hk := (real_sq_sum_bound T _ ht).trans
    (pow_le_pow_left₀ hlow (show _ ≤ D + 3*b*L by linarith [h.1, h.2]) 2)
  linarith only [hk, hu, h2, mul_le_mul_of_nonneg_left hD (mul_pos hb hL).le,
    mul_le_mul_of_nonneg_right hd hL.le, hL]


set_option maxHeartbeats 1000000 in
lemma terminal {L b D s : ℝ} (hL : 0 < L) (hb : 0 < b) (hb' : b ≤ 1)
    (hd : 64 ≤ b*D) (hD : b*L ≤ D) (hs : 0 ≤ s) (hc : (S.card : ℝ) ≤ 2*L)
    (ht : ∀ i ∈ S, -1 ≤ s * (u i).re)
    (h1 : (∑ i ∈ S, s * (u i).re) = D)
    (h2 : D^2 + 20*b*D*L ≤ ∑ i ∈ S, (s * (u i).re)^2) :
    b*L ≤ S.card ∧
    exp (b^2/100000 * L) * mass (poly S u) (b^2/100000000*s) ≤ mass (poly S u) s := by
  classical
  let T := S.filter (fun i => 4 ≤ s * ‖u i‖)
  let U := S \ T
  have hu : U ⊆ S := sdiff_subset
  have hv : T ⊆ S := filter_subset _ _
  have hj : Disjoint T U := disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h
  have he : T ∪ U = S := union_sdiff_of_subset hv
  have hl (i : ι) (hi : i ∈ U) : s * ‖u i‖ ≤ 4 :=
    le_of_not_ge (fun g => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hu hi, g⟩))
  have hh (i : ι) (hi : i ∈ T) : 4 ≤ s * ‖u i‖ := (mem_filter.mp hi).2
  have huc : (U.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hu
  have htc : (T.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hv
  have hx := split_trace U u T hL hb hd hD hs (huc.trans hc) hl
    (fun i hi => ht i (hv hi)) (by rw [add_comm, ← sum_union hj, he, h1])
    (by rw [add_comm (∑ i ∈ U, _), ← sum_union hj, he]; exact h2)
  have hw : -(U.card : ℝ) ≤ (∑ i ∈ U, s * (u i).re) := by
    simpa using sum_le_sum (s := U) (f := fun _ => (-1:ℝ)) (fun i hi => ht i (hu hi))
  have hw' : (∑ i ∈ U, s * (u i).re) ≤ 4*U.card := by
    have h := sum_le_sum (s := U) (g := fun _ => (4:ℝ)) fun i hi =>
      (mul_le_mul_of_nonneg_left (Complex.re_le_norm (u i)) hs).trans (hl i hi)
    simpa [mul_comm] using h
  have hbb : b^2 ≤ b := by nlinarith
  constructor
  · rcases hx with h|h <;> linarith
  · have hh' := split_mass U u T hj (by positivity : 0 ≤ b^2/100000000)
      (by linarith) hs (by positivity : 0 ≤ b/1024) (by linarith) hl hh
    rw [show poly T u * poly U u = poly S u by unfold poly; rw [← prod_union hj, he]] at hh'
    refine le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_)
      (mass_nn _ (by positivity))) hh'
    have ht' := mul_le_mul_of_nonneg_right (huc.trans hc) (sq_nonneg b)
    have hk := mul_le_mul_of_nonneg_right hbb hL.le
    rcases hx with h|h
    · linarith only [ht', hk, h, mul_le_mul_of_nonneg_left (hw'.trans
        (mul_le_mul_of_nonneg_left (huc.trans hc) (by norm_num))) hb.le, mul_pos hb hL]
    · linarith only [ht', mul_le_mul_of_nonneg_left h hb.le, Nat.cast_nonneg (α := ℝ) T.card,
        mul_pos (sq_pos_of_pos hb) hL]


-- 若两尺度之比取临界值，则某个不靠近首尾的系数必须大。
lemma largest_term (p : ℂ[X]) {s B : ℝ} (hp : 0 < mass p s)
    (hb : (p.natDegree : ℝ)+1 < exp B) :
    ∃ i : ℕ, mass p s < exp B * (‖p.coeff i‖ * s^i) := by
  by_contra! h
  have g := sum_le_sum (s := range (p.natDegree+1)) (fun i _ => h i)
  rw [← Finset.mul_sum, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at g
  rw [← (show mass p s = ∑ i ∈ range (p.natDegree+1), ‖p.coeff i‖ * s^i from
    p.sum_over_range (by simp))] at g
  exact (not_lt.mpr g) (mul_lt_mul_of_pos_right hb hp)

set_option maxHeartbeats 1000000 in
lemma transition (p : ℂ[X]) {m : ℕ} {B s r K a A H : ℝ}
    (hm : p.natDegree = m) (hB : 0 < B) (hp : 0 < mass p s)
    (hr : exp (-K) ≤ r) (hr' : 0 ≤ K) (hs : exp H ≤ s) (hH : 0 ≤ H)
    (ha : K*a ≤ B/2) (hA : A+B ≤ H*(m:ℝ)/2)
    (hcard : (m:ℝ)+1 < exp (B/2)) (hsize : 20000*B ≤ m)
    (heq : exp B * mass p (r*s) = mass p s)
    (hg : mass p (r*s)^4095 * mass p (16*s) ≤ exp ((m:ℝ)/4) * mass p s^4096) :
    ∃ i : ℕ, a < i ∧ ‖p.coeff m‖ * exp A < ‖p.coeff i‖ := by
  have hs' : 0 < s := (exp_pos H).trans_le hs
  have hr'' : 0 < r := (exp_pos _).trans_le hr
  obtain ⟨i, hi⟩ := largest_term p hp (hm ▸ hcard : (p.natDegree:ℝ)+1 < exp (B/2))
  let W := ‖p.coeff i‖ * s^i
  change mass p s < exp (B/2) * W at hi
  have hw : 0 ≤ W := by unfold W; positivity
  have hscale (t : ℝ) (ht : 0 < t) : t^i * W ≤ mass p (t*s) := by
    have h := mass_coeff p (mul_pos ht hs').le i
    rw [mul_pow, mul_left_comm] at h
    exact h
  have hlo : a < i := by
    by_contra! hn
    have hrp := pow_le_pow_left₀ (exp_pos (-K)).le hr i
    rw [← exp_nat_mul] at hrp
    have z := (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hrp hw).trans
      (hscale r hr'')) (exp_pos B).le).trans heq.le
    rw [← mul_assoc, ← exp_add] at z
    exact hi.not_ge ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (by nlinarith [mul_le_mul_of_nonneg_left hn hr'])) hw).trans z)
  have hhi : (i : ℝ) < m/2 := by
    by_contra! hn
    have hu : exp ((m:ℝ)/2) * mass p s ≤ mass p (16*s) := by
      have ht : exp 2 ≤ 16 := by
        rw [show (2 : ℝ) = 1+1 by norm_num, exp_add]
        nlinarith [exp_one_lt_three, exp_pos 1]
      have g := pow_le_pow_left₀ (exp_pos _).le ht i
      rw [← exp_nat_mul] at g
      refine le_trans (mul_le_mul_of_nonneg_left hi.le (exp_pos _).le) ?_
      rw [← mul_assoc, ← exp_add]
      exact le_trans (mul_le_mul_of_nonneg_right
        ((exp_le_exp.mpr (by linarith)).trans g) hw) (hscale 16 (by norm_num))
    have hk : mass p s ^ 4095 * (exp ((m:ℝ)/2) * mass p s) ≤
        exp B ^ 4095 * (exp ((m:ℝ)/4) * mass p s ^ 4096) := by
      have g := mul_le_mul_of_nonneg_left hg (pow_nonneg (exp_pos B).le 4095)
      rw [← mul_assoc, ← mul_pow, heq] at g
      exact (mul_le_mul_of_nonneg_left hu (pow_nonneg hp.le _)).trans g
    rw [mul_left_comm, ← pow_succ, ← exp_nat_mul, ← mul_assoc, ← exp_add] at hk
    have hh := (mul_le_mul_iff_left₀ (pow_pos hp 4096)).mp hk
    rw [exp_le_exp] at hh
    norm_num at hh
    linarith
  refine ⟨i, hlo, ?_⟩
  by_contra! h
  have hg' : exp (B/2) * exp A * s^i ≤ s^m := by
    have hmi : i ≤ m := by exact_mod_cast (show (i:ℝ) ≤ m by linarith)
    have ho := pow_le_pow_left₀ (exp_pos H).le hs (m-i)
    rw [← exp_nat_mul, Nat.cast_sub hmi] at ho
    rw [← exp_add]
    calc
      _ ≤ s^(m-i) * s^i := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hhi.le hH])) ho
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hmi]
  apply hi.not_ge
  calc
    _ ≤ exp (B/2) * (‖p.coeff m‖ * exp A * s^i) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity)) (exp_pos _).le
    _ = ‖p.coeff m‖ * (exp (B/2) * exp A * s^i) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hg' (norm_nonneg _)).trans (mass_coeff p hs'.le m)


lemma deg_poly (hu : ∀ i ∈ S, u i ≠ 0) : (poly S u).natDegree = S.card := by
  have hh (i : ι) (hi : i ∈ S) : (lin (u i)).natDegree = 1 := by
    unfold lin
    rw [natDegree_sub_eq_right_of_natDegree_lt, natDegree_C_mul_X _ (hu i hi)]
    simp [natDegree_C_mul_X _ (hu i hi)]
  rw [poly, natDegree_prod]
  · exact (sum_congr rfl hh).trans (by simp)
  · intro i hi he
    simpa [he] using hh i hi

lemma mass_cont (p : ℂ[X]) : Continuous (mass p) := by
  unfold mass Polynomial.sum
  fun_prop

set_option maxHeartbeats 1000000 in
lemma bridge (hu : ∀ i ∈ S, u i ≠ 0) {L b D t K a A H : ℝ}
    (hL : 0 < L) (hb : 0 < b) (hb' : b ≤ 1)
    (hd : 64 ≤ b*D) (hD : b*L ≤ D) (hc : (S.card : ℝ) ≤ 2*L)
    (ht : ∀ i ∈ S, -(1/2000000) ≤ t * (u i).re)
    (h1 : (∑ i ∈ S, t * (u i).re) = D)
    (h2 : D^2 + 20*b*D*L ≤ ∑ i ∈ S, (t * (u i).re)^2)
    (hK : 0 ≤ K) (hK' : exp (-K) ≤ b^2/100000000) (hH : 0 ≤ H) (ht' : exp H ≤ t)
    (hA : A+b^2/100000 * L ≤ H*(b*L)/2) (ha : K*a ≤ b^2/100000 * L / 2)
    (hcard : 2*L+1 < exp (b^2/100000 * L / 2))
    (hstart : mass (poly S u) (exp H) ≤
      exp (b^2/100000 * L) * mass (poly S u) (b^2/100000000 * exp H)) :
    ∃ i : ℕ, a < i ∧ ‖(poly S u).coeff S.card‖ * exp A < ‖(poly S u).coeff i‖ := by
  let p := poly S u
  let B := b^2/100000 * L
  let r := b^2/100000000
  have ht0 := (exp_pos H).trans_le ht'
  have hh := terminal S u hL hb hb' hd hD ht0.le hc (fun i hi => by linarith [ht i hi]) h1 h2
  let f := fun s => mass p s - exp B * mass p (r*s)
  have hf : Continuous f :=
    (mass_cont p).sub (continuous_const.mul ((mass_cont p).comp (continuous_const.mul continuous_id)))
  obtain ⟨s, ⟨hs, hs'⟩, he⟩ := intermediate_value_Icc ht' hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f (exp H)) (f t) from ⟨sub_nonpos.mpr hstart, sub_nonneg.mpr hh.2⟩)
  have hs0 := (exp_pos H).trans_le hs
  refine transition p (deg_poly S u hu) (by positivity) (mass_pos S u s hs0.le)
    hK' hK hs hH ha (hA.trans (by gcongr; exact hh.1))
    (lt_of_le_of_lt (by linarith) hcard) ?_ (sub_eq_zero.mp he).symm ?_
  · have hbb : b^2 ≤ b := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hbb hL.le, hh.1, mul_pos hb hL]
  · apply growth S u (by positivity) (by nlinarith) hs0.le
    intro i hi
    rcases le_total 0 (u i).re with h|h
    · linarith [mul_nonneg hs0.le h]
    · linarith [mul_le_mul_of_nonpos_right hs' h, ht i hi]


-- 行列式展开时在每一行内放宽列互异条件，得到只依赖缺边数的高度界。
lemma mass_sum (f : ι → ℂ[X]) : mass (∑ i ∈ S, f i) 1 ≤ ∑ i ∈ S, mass (f i) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (mass_add _ _ zero_le_one).trans (add_le_add le_rfl ih)

lemma mass_mul (p q : ℂ[X]) : mass (p*q) 1 ≤ mass p 1 * mass q 1 := by
  have hm (a : ℂ) (i : ℕ) : mass (monomial i a) 1 = ‖a‖ := by
    rw [mass, sum_monomial_index _ _ (by simp)]
    simp
  rw [Polynomial.mul_eq_sum_sum]
  apply (mass_sum _ _).trans
  conv_rhs => lhs; unfold mass; rw [sum_def]
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  apply (mass_sum _ _).trans
  conv_rhs => rhs; unfold mass; rw [sum_def]
  rw [Finset.mul_sum]
  simp [hm]

lemma mass_prod (f : ι → ℂ[X]) : mass (∏ i ∈ S, f i) 1 ≤ ∏ i ∈ S, mass (f i) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty, mass, sum_over_range _ (by simp)]
    simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (mass_mul _ _).trans (mul_le_mul_of_nonneg_left ih (mass_nn _ zero_le_one))

lemma mass_sign (v : ℤˣ) (p : ℂ[X]) : mass (v • p) 1 = mass p 1 := by
  rcases Int.units_eq_one_or v with h|h <;> simp [h, Units.smul_def, mass, sum_def]

variable {n : ℕ}
lemma mass_det (M : Matrix (Fin n) (Fin n) ℂ[X]) :
    mass M.det 1 ≤ ∏ i, ∑ j, mass (M i j) 1 := by
  rw [← det_transpose, det_apply]
  apply (mass_sum _ _).trans
  refine le_trans (b := ∑ σ : Equiv.Perm (Fin n), ∏ i, mass (M i (σ i)) 1)
    (sum_le_sum (fun σ _ => ?_)) ?_
  · rw [mass_sign]
    exact mass_prod _ (fun i => M i (σ i))
  · rw [Fintype.prod_sum]
    let f : Equiv.Perm (Fin n) → Fin n → Fin n := fun σ => σ
    have hf : Function.Injective f := fun _ _ h => Equiv.ext (congrFun h)
    rw [← sum_image (f := fun g : Fin n → Fin n => ∏ i, mass (M i (g i)) 1) hf.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      prod_nonneg fun _ _ => mass_nn _ zero_le_one

-- 任意交换环上的相同列扰动公式。
set_option maxHeartbeats 1000000 in
lemma det_columns {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) (w : Fin n → R)
    (t : R) :
    (M + Matrix.of (fun i _ => t * w i)).det = M.det + t * ∑ j, M.cramer w j := by
  let U (s : Finset (Fin n)) : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j => if j ∈ s then M i j + t * w i else M i j
  have aux (s : Finset (Fin n)) : (U s).det = M.det + t * ∑ j ∈ s, M.cramer w j := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show U ∅ = M by ext; simp [U]]
      simp
    | @insert i s hi ih =>
      have he : U (insert i s) = (U s).updateCol i ((fun j => U s j i) + t • w) := by
        ext j k
        by_cases h : k = i
        · simp [h, U, hi]
        · simp [U, h]
      have hf : ((U s).updateCol i w).det = (M.updateCol i w).det := by
        rw [← det_transpose, ← det_transpose (M.updateCol i w)]
        apply det_eq_of_forall_row_eq_smul_add_const (fun j => if j ∈ s then t else 0) i
          (by simp [hi])
        intro j k
        by_cases h : j = i
        · simp [h, hi]
        · simp [U, h]; split <;> simp
      rw [he, det_updateCol_add, det_updateCol_smul, hf, updateCol_eq_self, ih, sum_insert hi,
        cramer_apply]
      ring
  rw [show M + Matrix.of (fun i _ => t * w i) = U univ by ext; simp [U]]
  exact aux _


def binary (N : Matrix (Fin n) (Fin n) ℝ) := ∀ i j, N i j = 0 ∨ N i j = 1

variable (N : Matrix (Fin n) (Fin n) ℝ)

def deg (i : Fin n) := ∑ j, N i j
def size := ∑ i, deg N i

lemma nn (h : binary N) (i j : Fin n) : 0 ≤ N i j := by
  rcases h i j with he|he <;> simp [he]

lemma deg_nn (h : binary N) (i : Fin n) : 0 ≤ deg N i :=
  sum_nonneg fun j _ => nn N h i j

lemma entry_le (h : binary N) (i j : Fin n) : N i j ≤ deg N i :=
  single_le_sum (f := N i) (fun k _ => nn N h i k) (mem_univ j)

def pen : Matrix (Fin n) (Fin n) ℂ[X] :=
  1 - Matrix.of fun i j => C (N i j : ℂ) * X

def oneP : Fin n → ℂ[X] := fun _ => 1
def rowP (i : Fin n) : ℂ[X] := C (deg N i : ℂ)
def errP := ∑ i, (pen N).cramer (rowP N) i

set_option maxHeartbeats 1000000 in
lemma pen_decomp (a : ℝ) :
    (pen (N + Matrix.of (fun _ _ => a))).det =
    (pen N).det - C (a:ℂ) * ((C (n:ℂ) * (pen N).det + errP N * X) * X) := by
  have hv : pen N *ᵥ oneP = oneP - (X : ℂ[X]) • rowP N := by
    rw [pen, sub_mulVec, one_mulVec]
    congr 1
    ext i : 1
    simp only [mulVec, dotProduct, oneP, rowP, deg, of_apply, mul_one, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, map_sum, ← Finset.sum_mul]
    ring
  have hu : (pen N).cramer oneP = (pen N).det • oneP + (X : ℂ[X]) • (pen N).cramer (rowP N) := by
    have hi : (pen N).cramer (pen N *ᵥ oneP) = (pen N).det • oneP := by
      rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    rw [hv, map_sub, map_smul] at hi
    exact sub_eq_iff_eq_add.mp hi
  have he : pen (N + Matrix.of (fun _ _ => a)) =
      pen N + Matrix.of (fun i _ => (-(C (a : ℂ)*X)) * oneP (n:=n) i) := by
    apply Matrix.ext
    intro i j
    simp [pen, oneP]
    ring
  rw [he, det_columns, hu]
  simp only [Pi.add_apply, Pi.smul_apply, oneP, smul_eq_mul, mul_one, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, errP, map_natCast]
  ring

def ints : Subring ℂ[X] := (Polynomial.mapRingHom (Int.castRingHom ℂ)).range

lemma integral_coeff {p : ℂ[X]} (hp : p ∈ ints) (i : ℕ) : ∃ a : ℤ, p.coeff i = (a:ℂ) := by
  obtain ⟨q, rfl⟩ := hp
  exact ⟨q.coeff i, coeff_map (p := q) (Int.castRingHom ℂ) i⟩

lemma ints_det (M : Matrix (Fin n) (Fin n) ℂ[X]) (h : ∀ i j, M i j ∈ ints) :
    M.det ∈ ints := by
  rw [det_apply]
  apply ints.sum_mem
  intro σ _
  have g : (∏ i, M (σ i) i) ∈ ints := by
    apply Subring.prod_mem
    exact fun _ _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h'|h' <;>
    simp [h', Units.smul_def, g]

lemma pen_integral (h : binary N) : (pen N).det ∈ ints ∧ errP N ∈ ints := by
  have hu (i j) : C (N i j : ℂ) ∈ ints := by
    rcases h i j with e|e <;> simp [e]
  have hm (i j) : pen N i j ∈ ints := by
    rw [pen, Matrix.sub_apply, Matrix.one_apply, of_apply]
    apply ints.sub_mem
    · split <;> simp
    exact ints.mul_mem (hu i j) ⟨X, by simp⟩
  refine ⟨ints_det _ hm, ints.sum_mem fun i _ => ?_⟩
  rw [cramer_apply]
  apply ints_det
  intro j k
  rw [updateCol_apply]
  split
  · simp only [rowP, deg, Complex.ofReal_sum, map_sum]
    exact ints.sum_mem fun _ _ => hu _ _
  · exact hm _ _

lemma mass_const (z : ℂ) : mass (C z) 1 = ‖z‖ := by
  rw [mass, sum_C_index (by simp)]
  simp

set_option maxHeartbeats 1000000 in
lemma pen_bound (h : binary N) :
    mass (pen N).det 1 ≤ exp (size N) ∧ mass (errP N) 1 ≤ exp (3 * size N) := by
  have hu (i : Fin n) : ∑ j, mass (pen N i j) 1 ≤ 1 + deg N i := by
    calc
      _ ≤ ∑ j, ((if i = j then (1 : ℝ) else 0) + N i j) := by
        apply sum_le_sum
        intro j _
        rw [pen, Matrix.sub_apply, of_apply, Matrix.one_apply, sub_eq_add_neg]
        apply (mass_add _ _ zero_le_one).trans
        have g : mass (-(C (N i j : ℂ)*X)) 1 = N i j := by
          rw [show -(C (N i j : ℂ)*X) = C (-(N i j : ℂ))*1*X by simp, mass_shift,
            norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nn N h _ _)]
          simp [show mass 1 1 = 1 by simpa using mass_const 1]
        rw [g]
        split
        · simp [show mass 1 1 = 1 by simpa using mass_const 1]
        · simp [mass]
      _ = _ := by simp [sum_add_distrib, deg]
  refine ⟨(mass_det _).trans ((prod_le_prod (fun _ _ => sum_nonneg fun _ _ =>
    mass_nn _ zero_le_one) (fun i _ => hu i)).trans
    (Real.prod_one_add_le_exp_sum _ (deg_nn N h))), ?_⟩
  have hh (k : Fin n) : mass ((pen N).cramer (rowP N) k) 1 ≤ deg N k * exp (2 * size N) := by
    by_cases hk : deg N k = 0
    · have hz (j : Fin n) : N k j = 0 := le_antisymm ((entry_le N h _ _).trans hk.le) (nn N h _ _)
      rw [cramer_apply, det_eq_zero_of_row_eq_zero k]
      · simp [mass, hk]
      intro j
      by_cases he : j = k
      · simp [he, rowP, hk]
      simp [updateCol_ne he, pen, Ne.symm he, hz]
    have hon : 1 ≤ deg N k := by
      by_contra! hn
      apply hk
      exact sum_eq_zero fun j _ => (h k j).resolve_right fun he => by linarith [entry_le N h k j]
    rw [cramer_apply]
    apply (mass_det _).trans
    refine le_trans (b := ∏ i, (1 + 2 * deg N i)) ?_ ?_
    · apply prod_le_prod (fun _ _ => sum_nonneg fun _ _ => mass_nn _ zero_le_one)
      intro i _
      calc
        _ ≤ ∑ j, (mass (pen N i j) 1 + if j = k then deg N i else 0) := by
          apply sum_le_sum
          intro j _
          rw [updateCol_apply]
          split
          · rw [rowP, mass_const, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (deg_nn N h i)]
            exact le_add_of_nonneg_left (mass_nn _ zero_le_one)
          · simp
        _ ≤ _ := by rw [sum_add_distrib]; simp; linarith [hu i]
    · rw [size, Finset.mul_sum]
      exact (Real.prod_one_add_le_exp_sum _ (fun i => mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
        (deg_nn N h i))).trans (le_mul_of_one_le_left (exp_pos _).le hon)
  refine (mass_sum _ _).trans ((sum_le_sum (fun i _ => hh i)).trans ?_)
  rw [← Finset.sum_mul, ← show size N = ∑ i, deg N i from rfl]
  have ht := mul_le_mul_of_nonneg_right (show size N ≤ exp (size N) by
    linarith [add_one_le_exp (size N)]) (exp_pos (2*size N)).le
  rwa [← exp_add, show size N + 2*size N = 3*size N by ring] at ht


def lattice (z : ℂ) := ∃ k : ℤ, z = k

lemma lattice_min {z : ℂ} (hz : lattice z) (hn : z ≠ 0) : 1 ≤ ‖z‖ := by
  obtain ⟨k, rfl⟩ := hz
  have hk : k ≠ 0 := by exact_mod_cast hn
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hk

lemma lattice_cross {x y z w : ℂ}
    (hx : lattice x) (hy : lattice y) (hz : lattice z) (hw : lattice w) :
    lattice (x*y-z*w) := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := hz
  obtain ⟨l, rfl⟩ := hw
  exact ⟨i*j-k*l, by push_cast; ring⟩

-- 高次项若同时过小，两个整数向量的二阶子式只能为零。
set_option maxHeartbeats 1000000 in
lemma lattice_ratio {x y z w : ℂ} {a T : ℝ}
    (ha : 0 < a) (hT : 1 ≤ T)
    (hx : lattice x) (hy : lattice y) (hz : lattice z) (hw : lattice w)
    (hx' : ‖x‖ ≤ T) (hz' : ‖z‖ ≤ T)
    (hi : ‖x - a*y‖ * T < a/2) (hm : ‖z - a*w‖ * T < a/2)
    (hne : z - a*w ≠ 0) : ‖x - a*y‖ ≤ ‖z - a*w‖ * T := by
  have hn : z ≠ 0 := by
    intro h
    have hu : w ≠ 0 := by intro g; simp [h,g] at hne
    rw [h, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha] at hm
    have hp := mul_le_mul_of_nonneg_left (lattice_min hw hu) ha.le
    nlinarith [le_mul_of_one_le_right (by positivity : 0 ≤ a * ‖w‖) hT]
  have he : x*w-z*y = 0 := by
    by_contra h
    have hl := lattice_min (lattice_cross hx hw hz hy) h
    have g : ‖(a:ℂ)*(x*w-z*y)‖ < a := by
      rw [show (a:ℂ)*(x*w-z*y) = (x-a*y)*z - (z-a*w)*x by ring]
      apply lt_of_le_of_lt (norm_sub_le _ _)
      rw [norm_mul, norm_mul]
      linarith only [hi, hm, mul_le_mul_of_nonneg_left hz' (norm_nonneg (x-a*y)),
        mul_le_mul_of_nonneg_left hx' (norm_nonneg (z-a*w))]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at g
    nlinarith
  have hu : (x-a*y)*z = (z-a*w)*x := by linear_combination (a:ℂ) * he
  have g := congrArg norm hu
  rw [norm_mul, norm_mul] at g
  exact (le_mul_of_one_le_right (norm_nonneg _) (lattice_min hz hn)).trans
    (g.le.trans (mul_le_mul_of_nonneg_left hx' (norm_nonneg _)))

lemma coeff_repr {P D E : ℂ[X]} {a : ℝ}
    (he : P = D - C (a:ℂ) * ((C (n:ℂ) * D + E * X) * X))
    {i : ℕ} (hi : 2 ≤ i) :
    P.coeff i = D.coeff i - (a:ℂ)*((n:ℂ)*D.coeff (i-1) + E.coeff (i-2)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [he, coeff_sub, coeff_C_mul, coeff_mul_X, coeff_add, coeff_C_mul, coeff_mul_X]
  simp

lemma coeff_lattice {D E : ℂ[X]} (hD : D ∈ ints) (hE : E ∈ ints) (i : ℕ) :
    lattice ((n:ℂ)*D.coeff (i-1) + E.coeff (i-2)) := by
  obtain ⟨j,hj⟩ := integral_coeff hD (i-1)
  obtain ⟨k,hk⟩ := integral_coeff hE (i-2)
  exact ⟨(n : ℤ)*j+k, by rw [hj,hk]; push_cast; ring⟩

lemma top_obstruction {P D E : ℂ[X]} {a T : ℝ}
    (ha : 0 < a) (hn : 2*T < n) (hd : D ∈ ints)
    (hE : ∀ j, ‖E.coeff j‖ ≤ T) (hdeg : 0 < D.natDegree)
    (he : P = D - C (a:ℂ) * ((C (n:ℂ) * D + E * X) * X)) :
    a*n/2 ≤ ‖P.coeff (D.natDegree+1)‖ := by
  have hne : D ≠ 0 := by intro h; simp [h] at hdeg
  have hu := lattice_min (integral_coeff hd D.natDegree) (leadingCoeff_ne_zero.mpr hne)
  rw [coeff_repr he (by omega), coeff_eq_zero_of_natDegree_lt (by omega), zero_sub, norm_neg,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, Nat.add_sub_cancel]
  have h := norm_sub_norm_le ((n:ℂ)*D.coeff D.natDegree) (- E.coeff (D.natDegree+1-2))
  rw [norm_neg, sub_neg_eq_add, norm_mul, Complex.norm_natCast] at h
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ ha.le
  linarith [hE (D.natDegree+1-2), mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) n)]


-- 稀疏矩阵的行列式估计。二次误差用 Frobenius 范数平方来度量。
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def energy (M : Mat n) : ℝ := ∑ i, ∑ j, M i j ^ 2

lemma en_pos (M : Mat n) : 0 ≤ energy M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma en_add (M B : Mat n) : energy (M+B) ≤ 2*energy M + 2*energy B := by
  simp only [energy, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [Matrix.add_apply]
  nlinarith [sq_nonneg (M i j - B i j)]

lemma en_scale (M : Mat n) (s : ℝ) : energy (s • M) = s^2 * energy M := by
  simp [energy, Finset.mul_sum, mul_pow]

lemma en_sub (M B : Mat n) : energy (M-B) ≤ 2*energy M + 2*energy B := by
  simpa [sub_eq_add_neg, energy] using en_add M (-B)

set_option maxHeartbeats 1000000 in
lemma en_det (E : Mat n) : |(1+E).det| ≤ exp (E.trace + energy E/2) := by
  let M : Mat n := 1 + E
  have hp : (Mᵀ * M).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self M
  let h := hp.isHermitian
  have htr : (Eᵀ * E).trace = energy E := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, energy, sq]
    rw [Finset.sum_comm]
  have hh : (Mᵀ * M).trace = (n:ℝ) + 2*E.trace + energy E := by
    simp only [M, transpose_add, transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, trace_add, trace_transpose, trace_one, Fintype.card_fin, htr]
    ring
  have h1 : M.det ^ 2 ≤ exp ((Mᵀ*M).trace - n) := by
    rw [sq, ← det_transpose M, det_transpose, ← show (Mᵀ*M).det = M.det*M.det by
      rw [det_mul, det_transpose], h.det_eq_prod_eigenvalues, h.trace_eq_sum_eigenvalues]
    have he : (∑ i, (h.eigenvalues i : ℝ)) - (n:ℝ) = ∑ i, (h.eigenvalues i - 1) := by
      simp [sum_sub_distrib]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [he, Real.exp_sum]
    exact prod_le_prod (fun i _ => hp.eigenvalues_nonneg i) (fun i _ => by
      linarith [add_one_le_exp (h.eigenvalues i - 1)])
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq_abs, ← Real.exp_nat_mul]
  rw [hh] at h1
  exact h1.trans (exp_le_exp.mpr (by push_cast; linarith))

def capped (T : Mat n) (d : ℝ) :=
  (∀ i j, 0 ≤ T i j) ∧ (∀ i, (∑ j, T i j) ≤ d) ∧ (∀ j, (∑ i, T i j) ≤ d)

set_option maxHeartbeats 1000000 in
lemma en_mul {T : Mat n} (M : Mat n) {d : ℝ} (hd : 0 ≤ d) (ht : capped T d) :
    energy (T*M) ≤ d^2 * energy M := by
  have hh (i j : Fin n) : (T*M) i j ^ 2 ≤ d * ∑ k, T i k * M k j ^ 2 := by
    rw [Matrix.mul_apply]
    refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (f := fun k => T i k) (g := fun k => T i k * M k j ^ 2) (fun k _ => ht.1 i k)
      (fun k _ => mul_nonneg (ht.1 i k) (sq_nonneg _)) (fun k _ => by ring_nf; exact le_rfl)) ?_
    exact mul_le_mul_of_nonneg_right (ht.2.1 i)
      (sum_nonneg fun k _ => mul_nonneg (ht.1 i k) (sq_nonneg _))
  unfold energy
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => hh i j) ?_
  rw [sum_comm, sum_comm (f := fun i j => M i j ^ 2), Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [← Finset.mul_sum, sum_comm, sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hd
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro k _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (ht.2.2 k) (sq_nonneg _)

lemma trace_en (U E : Mat n) (s w : ℝ) :
    2*w*s*(U*E).trace ≤ w^2*s^2*energy U + energy E := by
  have he : energy E = ∑ i, ∑ j, E j i^2 := by unfold energy; rw [sum_comm]
  rw [he]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, energy, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  nlinarith only [sq_nonneg (w*s*U i j - E j i)]

lemma trace_nn_mul {U V : Mat n} (hu : ∀ i j, 0 ≤ U i j) (hv : ∀ i j, 0 ≤ V i j) :
    0 ≤ (U*V).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hu _ _) (hv _ _)


set_option maxHeartbeats 1000000 in
lemma peel {T A E : Mat n} {s d L w : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hw : 0 < w) (hw' : w ≤ 1) (hsd : s*d ≤ w)
    (ht : capped T d) (ha : ∀ i j, 0 ≤ A i j) (hu : energy T ≤ L) (hv : energy A ≤ L)
    (hdet : (1+s • T).det = 1) :
    ∃ F : Mat n, (1-s • A+E).det = (1-s • (A-T)+F).det ∧
      energy F ≤ 8*energy E + 2*w^2*s^2*L ∧
      2*w*F.trace ≤ 2*w*E.trace + w^2*s^2*L + energy E := by
  let F := E+s • (T*E) - s^2 • (T*A)
  refine ⟨F, ?_, ?_, ?_⟩
  · have he : (1+s • T) * (1-s • A+E) = 1-s • (A-T)+F := by
      simp only [F, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, smul_sub, sq]
      abel
    rw [← he, det_mul, hdet, one_mul]
  · have hsd' := pow_le_pow_left₀ (mul_nonneg hs hd) hsd 2
    rw [mul_pow] at hsd'
    have he : energy (s • (T*E)) ≤ energy E := by
      rw [en_scale]
      refine (mul_le_mul_of_nonneg_left (en_mul E hd ht) (sq_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (en_pos _) (by nlinarith)
    have hb : energy (s^2 • (T*A)) ≤ w^2*s^2*L := by
      rw [en_scale]
      refine (mul_le_mul_of_nonneg_left (en_mul A hd ht) (sq_nonneg _)).trans ?_
      rw [show (s^2)^2 * (d^2 * energy A) = s^2 * d^2 * (s^2*energy A) by ring,
        mul_assoc (w^2)]
      exact mul_le_mul hsd' (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (en_pos _)) (sq_nonneg _)
    linarith only [en_sub (E+s • (T*E)) (s^2 • (T*A)), en_add E (s • (T*E)), he, hb]
  · simp only [F, trace_sub, trace_add, trace_smul, smul_eq_mul]
    linarith only [trace_en T E s w, mul_le_mul_of_nonneg_left hu
      (mul_nonneg (sq_nonneg w) (sq_nonneg s)),
      mul_nonneg (mul_nonneg hw.le (sq_nonneg s)) (trace_nn_mul ht.1 ha)]

set_option maxHeartbeats 1000000 in
lemma peel_two {T U E : Mat n} {s d L w : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hw : 0 < w) (hw' : w ≤ 1) (hL : 0 ≤ L) (hsd : s*d ≤ w)
    (ht : capped T d) (hu : capped U d)
    (ht' : energy T ≤ L) (hu' : energy U ≤ L) (ha : energy (T+U) ≤ L)
    (hdet : (1+s • T).det = 1) (hdet' : (1+s • U).det = 1)
    (he : energy E ≤ 100*w^2*s^2*L) (htr : E.trace ≤ w*s^2*L) :
    |(1-s • (T+U)+E).det| ≤ exp (4000*w*s^2*L) := by
  obtain ⟨F, hF, hf, hf'⟩ :=
    peel (A:=T+U) hs hd hw hw' hsd ht (fun i j => add_nonneg (ht.1 i j) (hu.1 i j)) ht' ha hdet (E:=E)
  rw [add_sub_cancel_left] at hF
  obtain ⟨G, hG, hg, hg'⟩ := peel hs hd hw hw' hsd hu hu.1 hu' hu' hdet' (E:=F)
  rw [sub_self, smul_zero, sub_zero] at hG
  rw [hF, hG]
  apply (en_det G).trans
  apply exp_le_exp.mpr
  have hgt : G.trace ≤ 500*w*s^2*L := by
    apply (mul_le_mul_iff_right₀ hw).mp
    linarith only [hf', hg', hf, he, mul_le_mul_of_nonneg_left htr hw.le,
      mul_nonneg (mul_nonneg (sq_nonneg w) (sq_nonneg s)) hL]
  have hww := mul_le_mul_of_nonneg_right (show w^2 ≤ w by nlinarith)
    (mul_nonneg (sq_nonneg s) hL)
  linarith only [hgt, hg, hf, he, hww, mul_nonneg (mul_nonneg hw.le (sq_nonneg s)) hL]


def total (i : Fin n) := deg N i + ∑ j, N j i
def level (i j : Fin n) := max (total N i) (total N j)

lemma total_sum : ∑ i, total N i = 2 * size N := by
  unfold total deg size
  rw [sum_add_distrib, sum_comm (f := fun i j => N j i), two_mul]
  rfl

lemma total_ge (h : binary N) (i : Fin n) :
    deg N i ≤ total N i ∧ (∑ j, N j i) ≤ total N i :=
  ⟨le_add_of_nonneg_right (sum_nonneg fun _ _ => nn N h _ _),
   le_add_of_nonneg_left (deg_nn N h i)⟩

def low (d : ℝ) := ∑ i, ∑ j, if level N i j ≤ d then N i j else 0

lemma low_le (h : binary N) (d : ℝ) : 0 ≤ low N d ∧ low N d ≤ size N := by
  constructor
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split; exact nn N h _ _; exact le_rfl
  · unfold low size deg
    apply sum_le_sum; intro i _
    apply sum_le_sum; intro j _
    split
    · exact le_rfl
    · exact nn N h i j

def cut (w d : ℝ) := d + 16*d^2/w^5

set_option maxHeartbeats 1000000 in
lemma choose_cut {w : ℝ} (hw : 0 < w) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {m : ℕ} (M : Mat m), binary M → 0 < size M →
      ∃ d : ℝ, 1 ≤ d ∧ d ≤ D ∧ low M (cut w d) - low M d ≤ w^2*size M := by
  let f : ℕ → ℝ := fun k => (cut w)^[k] 1
  have hf (k : ℕ) : f (k+1) = cut w (f k) := Function.iterate_succ_apply' _ _ _
  have hmono : Monotone f := by
    apply monotone_nat_of_le_succ
    intro i
    rw [hf, cut]
    exact le_add_of_nonneg_right (by positivity)
  have hge (k : ℕ) : 1 ≤ f k := hmono (Nat.zero_le k)
  obtain ⟨k,hk⟩ := exists_nat_gt (1/w^2)
  refine ⟨f k, hge k, ?_⟩
  intro m M h hL
  by_contra! hn
  have hu (j : ℕ) (hj : j ≤ k) : j * (w^2*size M) ≤ low M (f j) := by
    induction j with
    | zero => simpa using (low_le M h (f 0)).1
    | succ j ih =>
      rw [Nat.cast_succ, hf]
      linarith [ih (by omega), hn (f j) (hge j) (hmono (by omega : j ≤ k))]
  have g := (div_lt_iff₀ (by positivity : 0 < w^2)).mp hk
  linarith [hu k le_rfl, (low_le M h (f k)).2, mul_lt_mul_of_pos_right g hL]

def wt (v : ℝ) (i : Fin n) := (1 + v*total N i)⁻¹
def weighted (v : ℝ) (M : Mat n) : Mat n := diagonal (wt N v) * M * diagonal (wt N v)
def core (v d : ℝ) : Mat n := Matrix.of fun i j =>
  if level N i j ≤ d then weighted N v N i j else 0

lemma weight_ok (h : binary N) {v : ℝ} (hv : 0 ≤ v) (i : Fin n) :
    0 ≤ wt N v i ∧ wt N v i ≤ 1 ∧ wt N v i * (v*total N i) = 1 - wt N v i := by
  have ht := (deg_nn N h i).trans (total_ge N h i).1
  have hpos : 1 ≤ 1+v*total N i := le_add_of_nonneg_right (mul_nonneg hv ht)
  unfold wt
  refine ⟨by positivity, inv_le_one_of_one_le₀ hpos, ?_⟩
  have hg := inv_mul_cancel₀ (by linarith : 1+v*total N i ≠ 0)
  linarith

lemma wt_apply (v : ℝ) (M : Mat n) (i j : Fin n) :
    weighted N v M i j = wt N v i * M i j * wt N v j := by
  rw [weighted, mul_diagonal, diagonal_mul]

lemma core_bounds (h : binary N) {v d : ℝ} (hv : 0 ≤ v) (i j : Fin n) :
    0 ≤ core N v d i j ∧ core N v d i j ≤ N i j := by
  rw [core, of_apply, wt_apply]
  have hi := weight_ok N h hv i
  have hj := weight_ok N h hv j
  split
  · refine ⟨mul_nonneg (mul_nonneg hi.1 (nn N h i j)) hj.1, ?_⟩
    exact (mul_le_of_le_one_right (mul_nonneg hi.1 (nn N h i j)) hj.2.1).trans
      (mul_le_of_le_one_left (nn N h i j) hi.2.1)
  · exact ⟨le_rfl, nn N h i j⟩

set_option maxHeartbeats 1000000 in
lemma subcore (h : binary N) {v d : ℝ} (hv : 0 ≤ v) (hd : 0 ≤ d)
    (M : Mat n) (hm : ∀ i j, 0 ≤ M i j ∧ M i j ≤ core N v d i j) :
    capped M d ∧ energy M ≤ size N := by
  have hh (i j) := (hm i j).2.trans (core_bounds N h hv i j).2
  have hz (i j) (hg : d < level N i j) : M i j = 0 := by
    apply le_antisymm _ (hm i j).1
    exact (hm i j).2.trans (by simp [core, hg.not_ge])
  refine ⟨⟨fun i j => (hm i j).1, ?_, ?_⟩, ?_⟩
  · intro i
    by_cases hi : total N i ≤ d
    · exact (sum_le_sum (fun j _ => hh i j)).trans ((total_ge N h i).1.trans hi)
    rw [sum_eq_zero (fun j _ => hz i j ((lt_of_not_ge hi).trans_le (le_max_left _ _)))]
    exact hd
  · intro j
    by_cases hj : total N j ≤ d
    · exact (sum_le_sum (fun i _ => hh i j)).trans ((total_ge N h j).2.trans hj)
    rw [sum_eq_zero (fun i _ => hz i j ((lt_of_not_ge hj).trans_le (le_max_right _ _)))]
    exact hd
  · unfold energy size deg
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    exact (pow_le_pow_left₀ (hm i j).1 (hh i j) 2).trans (by
      rcases h i j with g|g <;> simp [g])


set_option maxHeartbeats 1000000 in
lemma core_det (h : binary N) (hdiag : ∀ i, N i i = 0)
    {s d w : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hw : 0 < w) (hw' : w ≤ 1)
    (hsd : s*d ≤ w) {E : Mat n}
    (he : energy E ≤ 100*w^2*s^2*size N) (htr : E.trace ≤ w*s^2*size N) :
    |(1-s • core N (w^2*s^2) d+E).det| ≤ exp (4000*w*s^2*size N) := by
  let v := w^2*s^2
  let A := core N v d
  let T : Mat n := Matrix.of fun i j => if i < j then A i j else 0
  let U : Mat n := Matrix.of fun i j => if j < i then A i j else 0
  have hv : 0 ≤ v := by unfold v; positivity
  have ha (i j) : 0 ≤ A i j := (core_bounds N h hv i j).1
  have hz (i) : A i i = 0 :=
    le_antisymm ((core_bounds N h hv i i).2.trans (hdiag i).le) (ha _ _)
  have heq : A = T+U := by
    apply Matrix.ext
    intro i j
    rcases lt_trichotomy i j with g|g|g
    · simp [T, U, g, g.not_gt]
    · subst j; simp [T, U, hz]
    · simp [T, U, g, g.not_gt]
  have ht : (1+s • T).det = 1 := by
    rw [det_of_isUpperTriangular]
    · simp [T]
    intro i j hij
    change j < i at hij
    simp [T, hij.ne', hij.not_gt]
  have hu : (1+s • U).det = 1 := by
    rw [det_of_isLowerTriangular]
    · simp [U]
    intro i j hij
    change i < j at hij
    simp [U, hij.ne, hij.not_gt]
  have hb (M : Mat n) (hm : ∀ i j, M i j = 0 ∨ M i j = A i j) :
      capped M d ∧ energy M ≤ size N := by
    apply subcore N h hv hd
    intro i j
    change 0 ≤ M i j ∧ M i j ≤ A i j
    rcases hm i j with e|e <;> simp [e, ha]
  obtain ⟨ht1,ht2⟩ := hb T (by intro i j; simp only [T, of_apply]; split <;> simp)
  obtain ⟨hu1,hu2⟩ := hb U (by intro i j; simp only [U, of_apply]; split <;> simp)
  have ha' := (hb A (by simp)).2
  change |(1-s • A+E).det| ≤ _
  rw [heq] at ha' ⊢
  exact peel_two hs hd hw hw' (sum_nonneg fun _ _ => deg_nn N h _) hsd
    ht1 hu1 ht2 hu2 ha' ht hu he htr

set_option maxHeartbeats 1000000 in
lemma tail_energy (h : binary N) {s d w : ℝ} (hs : 0 < s) (hd : 1 ≤ d)
    (hw : 0 < w) (hds : w ≤ 4*d*s)
    (hc : low N (cut w d) - low N d ≤ w^2*size N) :
    energy (weighted N (w^2*s^2) N - core N (w^2*s^2) d) ≤ 2*w^2*size N := by
  let v := w^2*s^2
  have hv : 0 < v := by unfold v; positivity
  have hh (i) := weight_ok N h hv.le i
  have hd' : 0 < d := by linarith
  have hdw : d ≤ cut w d := le_add_of_nonneg_right (by positivity)
  have hu (i) (hi : cut w d < total N i) : wt N v i ≤ w := by
    have hg : 1 ≤ w*v*total N i := by
      have h1 : 16*d^2/w^5 ≤ total N i := by unfold cut at hi; linarith
      have h2 := (div_le_iff₀ (by positivity : 0 < w^5)).mp h1
      have h3 := pow_le_pow_left₀ hw.le hds 2
      apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hw)).mp
      unfold v
      linarith only [h3, mul_le_mul_of_nonneg_right h2 (sq_nonneg s)]
    linarith only [mul_le_mul_of_nonneg_left hg (hh i).1,
      congrArg (fun r => w*r) (hh i).2.2, mul_nonneg hw.le (hh i).1]
  have hp (i j) :
      (weighted N v N i j - core N v d i j)^2 ≤
        w^2*N i j + ((if level N i j ≤ cut w d then N i j else 0) -
          (if level N i j ≤ d then N i j else 0)) := by
    have hn := nn N h i j
    have h01 : N i j ^ 2 = N i j := by rcases h i j with g|g <;> simp [g]
    rw [core, of_apply]
    by_cases hg : level N i j ≤ d
    · rw [if_pos hg, if_pos hg, if_pos (hg.trans hdw), sub_self, sub_self, add_zero]
      simpa using mul_nonneg (sq_nonneg w) hn
    rw [if_neg hg, if_neg hg, sub_zero, sub_zero, wt_apply]
    have hp := mul_nonneg (mul_nonneg (hh i).1 hn) (hh j).1
    split
    · have hle := (mul_le_of_le_one_right (mul_nonneg (hh i).1 hn) (hh j).2.1).trans
        (mul_le_of_le_one_left hn (hh i).2.1)
      linarith only [pow_le_pow_left₀ hp hle 2, h01, mul_nonneg (sq_nonneg w) hn]
    · next hl =>
      rw [add_zero]
      have hle : wt N v i * N i j * wt N v j ≤ w*N i j := by
        rcases lt_max_iff.mp (lt_of_not_ge hl) with hi|hj
        · exact (mul_le_of_le_one_right (mul_nonneg (hh i).1 hn) (hh j).2.1).trans
            (mul_le_mul_of_nonneg_right (hu i hi) hn)
        · rw [mul_comm w]
          exact mul_le_mul (mul_le_of_le_one_left hn (hh i).2.1) (hu j hj) (hh j).1 hn
      simpa [mul_pow, h01] using pow_le_pow_left₀ hp hle 2
  have hi := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => hp i j))
  simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum] at hi
  unfold energy
  simp only [Matrix.sub_apply]
  unfold low size deg at hc
  unfold size deg
  unfold v at hi
  linarith only [hi, hc]


def rows : Mat n := Matrix.of fun i _ => deg N i
def J (n : ℕ) : Mat n := Matrix.of fun _ _ => 1

set_option maxHeartbeats 1000000 in
lemma diag_en (h : binary N) {v : ℝ} (hv : 0 ≤ v) :
    energy (weighted N v 1 - 1) ≤ 8*v*size N ∧ (weighted N v 1 - 1).trace ≤ 0 := by
  have hi (i : Fin n) : (wt N v i ^ 2 - 1)^2 ≤ 4*v*total N i ∧ wt N v i^2 ≤ 1 := by
    obtain ⟨hp, hu, he⟩ := weight_ok N h hv i
    have hd := (deg_nn N h i).trans (total_ge N h i).1
    have hl := mul_le_of_le_one_left (mul_nonneg hv hd) hu
    have hg : (1-wt N v i)^2 ≤ v*total N i := by nlinarith
    constructor
    · have g : 0 ≤ 1 - wt N v i^2 := by nlinarith
      have h' : 1 - wt N v i^2 ≤ 2*(1-wt N v i) := by nlinarith
      nlinarith only [pow_le_pow_left₀ g h' 2, hg]
    · nlinarith
  have hh (i j : Fin n) : (weighted N v 1 - 1) i j = if i=j then wt N v i^2 - 1 else 0 := by
    rw [Matrix.sub_apply, wt_apply, Matrix.one_apply]
    split
    · next h => subst j; simp [sq]
    · simp
  constructor
  · have h1 := sum_le_sum (s := univ) fun i _ => (hi i).1
    rw [← Finset.mul_sum, total_sum] at h1
    simp only [energy, hh, ite_pow, zero_pow (by decide : 2 ≠ 0), sum_ite_eq, mem_univ, if_true]
    linarith
  · simp only [Matrix.trace, diag_apply, hh, if_true]
    exact sum_nonpos fun i _ => sub_nonpos.mpr (hi i).2

set_option maxHeartbeats 1000000 in
lemma rows_en (h : binary N) {v y w : ℝ} (hv : 0 < v) (hn : 0 < (n:ℝ))
    (hy : |y| * n ≤ 4) (hg : 16 ≤ w^2 * v * n) :
    energy (y • weighted N v (rows N)) ≤ w^2 * size N ∧
      |(weighted N v (rows N)).trace| ≤ size N := by
  have hw (i j) : 0 ≤ weighted N v (rows N) i j ∧
      weighted N v (rows N) i j ≤ deg N i ∧ v * weighted N v (rows N) i j ≤ 1 := by
    obtain ⟨hi, hi', he⟩ := weight_ok N h hv.le i
    obtain ⟨hj, hj', -⟩ := weight_ok N h hv.le j
    have hd := deg_nn N h i
    rw [wt_apply, rows, of_apply]
    have ht := mul_le_of_le_one_right (mul_nonneg hi hd) hj'
    refine ⟨mul_nonneg (mul_nonneg hi hd) hj, ht.trans (mul_le_of_le_one_left hd hi'), ?_⟩
    linarith only [mul_le_mul_of_nonneg_left ht hv.le, he, hi,
      mul_le_mul_of_nonneg_left (total_ge N h i).1 (mul_nonneg hi hv.le)]
  constructor
  · have hb : y^2*n ≤ w^2*v := by
      have he := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hn.le) hy 2
      rw [mul_pow, sq_abs] at he
      apply (mul_le_mul_iff_left₀ hn).mp
      linarith
    rw [en_scale, energy, size, Finset.mul_sum, Finset.mul_sum (a := w^2)]
    apply sum_le_sum
    intro i _
    apply (mul_le_mul_iff_right₀ hv).mp
    have hu : v * (∑ j, weighted N v (rows N) i j ^ 2) ≤ n * deg N i := by
      rw [Finset.mul_sum, ← show (∑ _j : Fin n, deg N i) = n * deg N i by simp]
      apply sum_le_sum
      intro j _
      rw [sq, ← mul_assoc]
      exact (mul_le_of_le_one_left (hw i j).1 (hw i j).2.2).trans (hw i j).2.1
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg y),
      mul_le_mul_of_nonneg_right hb (deg_nn N h i)]
  · simp only [Matrix.trace, diag_apply, abs_of_nonneg
      (sum_nonneg (s := univ) fun i _ => (hw i i).1)]
    exact sum_le_sum fun i _ => (hw i i).2.1


set_option maxHeartbeats 1000000 in
lemma sparse_det (h : binary N) (hdiag : ∀ i, N i i = 0) {w d s y : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1) (hd : 1 ≤ d) (hs : 0 < s)
    (hsd : s*d ≤ w) (hds : w ≤ 4*d*s) (hn : 0 < (n:ℝ))
    (hc : low N (cut w d) - low N d ≤ w^2*size N)
    (hy : |y| * n ≤ 4) (hy' : |y| ≤ w*s) (hg : 16 ≤ w^2 * (w^2*s^2) * n) :
    |(1-s • (N+y • rows N)).det| ≤ exp (4010*w*s^2*size N) := by
  let v := w^2*s^2
  have hv : 0 < v := by unfold v; positivity
  have hL : 0 ≤ size N := sum_nonneg fun _ _ => deg_nn N h _
  let B := weighted N v N - core N v d
  let R := weighted N v (rows N)
  let E := (weighted N v 1 - 1) - s • (B + y • R)
  have hB : energy B ≤ 2*w^2*size N := tail_energy N h hs hd hw hds hc
  have hB0 : B.trace = 0 := by
    simp [B, Matrix.trace, core, wt_apply, hdiag]
  have hR := rows_en N h hv hn hy hg
  have hW := diag_en N h hv.le
  have he : energy E ≤ 100*w^2*s^2*size N := by
    have gu := en_sub (weighted N v 1 - 1) (s • (B + y • R))
    rw [en_scale] at gu
    have hW' : energy (weighted N v 1 - 1) ≤ 8*(w^2*s^2)*size N := hW.1
    change energy ((weighted N v 1 - 1) - s • (B + y • R)) ≤ _
    linarith only [gu, mul_le_mul_of_nonneg_left (en_add B (y • R)) (sq_nonneg s),
      hW', mul_le_mul_of_nonneg_left hB (sq_nonneg s),
      mul_le_mul_of_nonneg_left hR.1 (sq_nonneg s), mul_nonneg (mul_nonneg (sq_nonneg w)
        (sq_nonneg s)) hL]
  have htr : E.trace ≤ w*s^2*size N := by
    have g : |y*R.trace| ≤ w*s*size N := by
      rw [abs_mul]
      exact mul_le_mul hy' hR.2 (abs_nonneg _) (by positivity)
    simp only [E, trace_sub, trace_add, trace_smul, smul_eq_mul, hB0]
    linarith only [show (weighted N v 1).trace - (1 : Mat n).trace ≤ 0 by rw [← trace_sub]; exact hW.2,
      mul_le_mul_of_nonneg_left (abs_le.mp g).1 hs.le]
  let M : Mat n := 1-s • (N+y • rows N)
  let W := diagonal (wt N v)
  have hprod : (1-s • core N v d + E).det = W.det * M.det * W.det := by
    rw [← det_mul, ← det_mul]
    congr 1
    unfold E R B M W weighted
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub, smul_add]
    abel
  have hmain := core_det N h hdiag hs.le (by linarith) hw hw' hsd he htr
  rw [hprod, abs_mul, abs_mul, mul_right_comm, ← sq, sq_abs] at hmain
  let p := ∏ i, (1 + v*total N i)
  have hpp : 0 < p := prod_pos (fun i _ => add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hv.le ((deg_nn N h i).trans (total_ge N h i).1)))
  have hdet : W.det = p⁻¹ := by simp [W, det_diagonal, p, wt, prod_inv_distrib]
  have hp : p ≤ exp (v*(2*size N)) := by
    rw [← total_sum, Finset.mul_sum]
    exact Real.prod_one_add_le_exp_sum _ (fun i => mul_nonneg hv.le
      ((deg_nn N h i).trans (total_ge N h i).1))
  rw [hdet, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hpp)] at hmain
  refine hmain.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpp.le hp 2)
    (exp_pos _).le).trans ?_)
  rw [← Real.exp_nat_mul, ← exp_add]
  apply exp_le_exp.mpr
  unfold v
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (show w^2 ≤ w by nlinarith)
    (mul_nonneg (sq_nonneg s) hL), mul_nonneg (mul_nonneg hw.le (sq_nonneg s)) hL]


def net (a : ℝ) : Mat n := N + Matrix.of (fun _ _ => a)

set_option maxHeartbeats 1000000 in
lemma pull_out (a s y : ℝ) (hy : y*(1-s*(a*n)) = s*a) :
    (1-s • net N a).det = (1-s • (N + y • rows N)).det * (1-s*(a*n)) := by
  have h1 : (1 - (s*a) • J n).det = 1-s*(a*n) := by
    have hh : 1 - (s*a) • J n = 1 +
        replicateCol Unit (fun _ : Fin n => -(s*a)) * replicateRow Unit (fun _ : Fin n => (1:ℝ)) := by
      apply Matrix.ext
      intro i j
      simp [J, Matrix.mul_apply, sub_eq_add_neg]
    rw [hh, det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct]
    ring
  have hN : N * J n = rows N := by
    apply Matrix.ext
    intro i j
    simp [Matrix.mul_apply, J, rows, deg]
  have hR : rows N * J n = (n:ℝ) • rows N := by
    apply Matrix.ext
    intro i j
    simp [Matrix.mul_apply, J, rows]
  rw [← h1, ← det_mul]
  congr 1
  have hn : net N a = N + a • J n := by
    apply Matrix.ext
    intro i j
    simp [net, J]
  rw [hn, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, hN, hR]
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination s * rows N i j * hy

lemma select_s {d w C : ℝ} (hd : 1 ≤ d) (hw : 0 < w) (_hc : 0 < C) :
    ∃ s, 0 < s ∧ s*d ≤ w ∧ w ≤ 4*d*s ∧ 1 + s*C ≤ 4*|1-s*C| := by
  have hd' : 0 < d := by linarith
  let t := w/d
  have ht : 0 < t := by unfold t; positivity
  have he : t*d = w := div_mul_cancel₀ _ hd'.ne'
  by_cases h : 2 ≤ t*C
  · refine ⟨t, ht, he.le, by linarith, ?_⟩
    linarith [neg_le_abs (1-t*C)]
  · refine ⟨t/4, by positivity, by linarith, by linarith, ?_⟩
    linarith [le_abs_self (1-t/4*C)]

set_option maxHeartbeats 1000000 in
lemma net_det (h : binary N) (hdiag : ∀ i, N i i = 0) {w d s a : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1) (hd : 1 ≤ d) (hs : 0 < s)
    (hsd : s*d ≤ w) (hds : w ≤ 4*d*s) (hn : 0 < (n:ℝ)) (ha : 0 < a)
    (hc : low N (cut w d) - low N d ≤ w^2*size N)
    (hsep : 1 + s*(a*n) ≤ 4*|1-s*(a*n)|)
    (hg : 16 ≤ w^2 * (w^2*s^2) * n) :
    |(1-s • net N a).det| ≤ exp (4010*w*s^2*size N) * |1-s*(a*n)| := by
  let y := s*a/(1-s*(a*n))
  have hv : 0 < s*(a*n) := by positivity
  have hh : 0 < |1-s*(a*n)| := by linarith
  have he : y*(1-s*(a*n)) = s*a := div_mul_cancel₀ _ (abs_pos.mp hh)
  have hy : |y| * n ≤ 4 := by
    unfold y
    rw [abs_div, abs_of_pos (mul_pos hs ha), div_mul_eq_mul_div]
    exact (div_le_iff₀ hh).mpr (by linarith)
  have hy' : |y| ≤ w*s := by
    have hsw : w*s ≤ 1 := by nlinarith
    have hh' : w^2*(w^2*s^2) ≤ w*s := by
      calc
        _ = w^2 * (w*s)^2 := by ring
        _ ≤ 1 * (w*s) := mul_le_mul (by nlinarith) (by nlinarith [mul_pos hw hs])
          (sq_nonneg _) zero_le_one
        _ = _ := one_mul _
    apply (mul_le_mul_iff_left₀ hn).mp
    linarith [mul_le_mul_of_nonneg_right hh' hn.le]
  rw [pull_out N a s y he, abs_mul]
  exact mul_le_mul_of_nonneg_right (sparse_det N h hdiag hw hw' hd hs hsd hds hn hc hy hy' hg)
    (abs_nonneg _)


-- 除去一个实部最大的根，其余根的实部绝对值之和受稳定性和二阶迹控制。
set_option maxHeartbeats 1000000 in
lemma large_index [DecidableEq ι] (hS : S.Nonempty) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (h1 : ∑ i ∈ S, (u i).re = c)
    (h2 : c^2 ≤ ∑ i ∈ S, (u i).re^2)
    (hu : ∀ i ∈ S, -t ≤ (u i).re) :
    ∃ j ∈ S, |c - (u j).re| ≤ 2*(S.card*t) ∧
      (∑ i ∈ S.erase j, |(u i).re|) ≤ 4*(S.card*t) := by
  obtain ⟨j,hj,hm⟩ := exists_max_image S (fun i => (u i).re) hS
  have he : ∑ i ∈ S, |(u i).re| ≤ c + 2*(S.card*t) := by
    have h := sum_le_sum (s:=S) (f := fun i => |(u i).re|)
      (g := fun i => (u i).re+2*t) fun i hi => abs_le.mpr
        ⟨by linarith [hu i hi], by linarith⟩
    rw [sum_add_distrib, h1, sum_const, nsmul_eq_mul] at h
    linarith
  have hx : (u j).re + 2*(S.card*t) ≥ c := by
    have hp : c^2 ≤ ((u j).re-t)*c + S.card*((u j).re*t) := by
      have z := sum_le_sum (s:=S) (f:=fun i => (u i).re^2)
        (g:=fun i => ((u j).re-t)*(u i).re + (u j).re*t) fun i hi => by
          nlinarith only [mul_nonneg (sub_nonneg.mpr (hm i hi))
            (show 0 ≤ (u i).re+t by linarith [hu i hi])]
      rw [sum_add_distrib, ← Finset.mul_sum, h1, sum_const, nsmul_eq_mul] at z
      exact h2.trans z
    by_contra! hn
    linarith only [hp, mul_lt_mul_of_pos_right hn hc,
      mul_nonneg ht hc.le, (show 0 ≤ S.card*t*c by positivity), mul_nonneg (show 0 ≤ S.card*t by positivity)
        (show 0 ≤ c - (u j).re by linarith [show 0 ≤ S.card*t by positivity])]
  have he' := sum_erase_add _ (fun i => |(u i).re|) hj
  have hp : 0 ≤ ∑ i ∈ S.erase j, |(u i).re| := sum_nonneg fun _ _ => abs_nonneg _
  exact ⟨j,hj,abs_le.mpr ⟨by linarith [le_abs_self (u j).re], by linarith⟩,
    by linarith [le_abs_self (u j).re]⟩

lemma exp_absorb {x y z : ℝ} (hx : 1/4 ≤ x) (hz : 0 ≤ z)
    (hz' : z ≤ 1/8) (h : x ≤ y+z) : x ≤ exp (8*z)*y := by
  have hy : 1/8 ≤ y := by linarith
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (8*z)) (by linarith : 0 ≤ y)]

set_option maxHeartbeats 1000000 in
lemma spectrum_mass [DecidableEq ι] (j : ι) (hj : j ∈ S) {w s c L t : ℝ} (hs : 0 < s)
    (hw : 0 < w) (hL : 0 < L) (ht : 0 ≤ t) (hm : (S.card:ℝ) ≤ 2*L)
    (hsz : s*(S.card*t) ≤ 1/100) (hst : t ≤ w*s)
    (hsep : 1 + s*c ≤ 4*|1-s*c|) (hc : 0 ≤ c)
    (hbig : |c - (u j).re| ≤ 2*(S.card*t))
    (hsmall : (∑ i ∈ S.erase j, |(u i).re|) ≤ 4*(S.card*t))
    (hdet : ‖(poly S u).eval (s:ℂ)‖ ≤ exp (4010*w*s^2*L)*|1-s*c|) :
    ∏ i ∈ S.erase j, (1+(s*‖u i‖)^2) ≤ exp (9000*w*s^2*L) := by
  have hx : 1/4 ≤ |1-s*c| := by nlinarith
  have h0 : |1-s*c| ≤ exp (16*s*(S.card*t)) * ‖1 - u j * (s:ℂ)‖ := by
    rw [show 16*s*(S.card*t) = 8*(2*(s*(S.card*t))) by ring]
    refine exp_absorb hx (by positivity) (by linarith) ?_
    have ht' := (Complex.abs_re_le_norm (1 - u j * (s:ℂ)))
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] at ht'
    rw [abs_le] at hbig ht' ⊢
    constructor <;> linarith [mul_le_mul_of_nonneg_left hbig.1 hs.le,
      mul_le_mul_of_nonneg_left hbig.2 hs.le]
  have h0p : 0 < ‖1 - u j * (s:ℂ)‖ :=
    pos_of_mul_pos_right (by linarith : 0 < exp (16*s*(S.card*t)) * ‖1 - u j * (s:ℂ)‖)
      (exp_pos _).le
  rw [poly_eval, norm_prod, ← mul_prod_erase _ _ hj] at hdet
  have hprod : ∏ i ∈ S.erase j, ‖1-u i * (s:ℂ)‖ ≤ exp (4010*w*s^2*L+16*s*(S.card*t)) := by
    apply (mul_le_mul_iff_left₀ h0p).mp
    rw [mul_comm (∏ _i ∈ _, _), exp_add, mul_assoc]
    exact hdet.trans (mul_le_mul_of_nonneg_left h0 (exp_pos _).le)
  have hf (i) (hi : i ∈ S.erase j) :
      1+(s*‖u i‖)^2 ≤ exp (16*s*|(u i).re|) * ‖1-u i*(s:ℂ)‖^2 := by
    have hu : |(u i).re| ≤ 4*(S.card*t) :=
      (single_le_sum (f := fun k => |(u k).re|) (fun _ _ => abs_nonneg _) hi).trans hsmall
    rw [show 16*s*|(u i).re| = 8*(2*s*|(u i).re|) by ring, mod_sq]
    refine exp_absorb (by nlinarith [sq_nonneg (s*‖u i‖)]) (by positivity) ?_ ?_
    · linarith [mul_le_mul_of_nonneg_left hu hs.le]
    · linarith [mul_le_mul_of_nonneg_left (le_abs_self (u i).re) hs.le]
  refine (prod_le_prod (fun _ _ => by positivity) hf).trans ?_
  rw [prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, Finset.prod_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hprod 2)
    (exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← exp_add, exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hsmall hs.le, mul_le_mul_of_nonneg_right hm
    (mul_nonneg hs.le ht), mul_le_mul_of_nonneg_left hst (mul_pos hs hL).le,
    mul_pos (mul_pos hw (sq_pos_of_pos hs)) hL]


set_option maxHeartbeats 1000000 in
lemma amplify {H η L s w : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hη : 0 < η) (hL : 0 < L) (hw : 0 < w)
    (hw' : 9000*w*(H^2/η+1) ≤ η)
    (hm : (S.card : ℝ) ≤ 2*L)
    (he : ∏ i ∈ S, (1+(s*‖u i‖)^2) ≤ exp (9000*w*s^2*L)) :
    ∏ i ∈ S, (1+H*‖u i‖) ≤ exp (2*η*L) := by
  let k := ⌈H^2/η / s^2⌉₊
  have hk : H^2/η ≤ k*s^2 :=
    (div_le_iff₀ (sq_pos_of_pos hs)).mp (Nat.le_ceil _)
  have hk' : (k:ℝ)*s^2 ≤ H^2/η+1 := by
    have h := (lt_div_iff₀ (sq_pos_of_pos hs)).mp
      (show (k:ℝ) - 1 < H^2/η/s^2 by
        unfold k
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ H^2/η/s^2)])
    nlinarith
  have haux (x : ℝ) : (1+H*x)^2 ≤ exp η * (1+(s*x)^2)^k := by
    have hb := one_add_mul_le_pow (show -2 ≤ (s*x)^2 by nlinarith [sq_nonneg (s*x)]) k
    refine le_trans ?_ (mul_le_mul (Real.add_one_le_exp η) hb (by positivity) (exp_pos _).le)
    have g := (div_le_iff₀ hη).mp hk
    apply (mul_le_mul_iff_right₀ hη).mp
    linarith only [sq_nonneg (η - H*x), mul_le_mul_of_nonneg_right g
      (show 0 ≤ (1+η)*x^2 by positivity)]
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [← Finset.prod_pow]
  refine (prod_le_prod (fun _ _ => sq_nonneg _) (fun i _ => haux ‖u i‖)).trans ?_
  rw [prod_mul_distrib, prod_const, Finset.prod_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he k)
    (by positivity)).trans ?_
  simp only [← Real.exp_nat_mul, ← exp_add, exp_le_exp, Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hm hη.le, mul_le_mul_of_nonneg_right hw' hL.le,
    mul_le_mul_of_nonneg_right hk' (mul_pos hw hL).le, mul_pos hη hL]

set_option maxHeartbeats 1000000 in
lemma abs_max_bound {c t : ℝ} (ht : 0 ≤ t)
    (h1 : ∑ i ∈ S, (u i).re = c)
    (h2 : 0 ≤ ∑ i ∈ S, (u i^2).re)
    (hu : ∀ i ∈ S, -t ≤ (u i).re) (i : ι) (hi : i ∈ S) :
    ‖u i‖ ≤ 2 * (c + 2*(S.card*t)) := by
  have hv : (∑ j ∈ S, |(u j).re|) ≤ c + 2*(S.card*t) := by
    have h := sum_le_sum (s:=S) (f := fun j => |(u j).re|)
      (g := fun j => (u j).re+2*t) fun j hj => abs_le.mpr
        ⟨by linarith [hu j hj], by linarith⟩
    rw [sum_add_distrib, h1, sum_const, nsmul_eq_mul] at h
    linarith
  have hh : 0 ≤ ∑ j ∈ S, |(u j).re| := sum_nonneg fun _ _ => abs_nonneg _
  have he : ∑ j ∈ S, (u j^2).re = 2*(∑ j ∈ S, (u j).re^2) - ∑ j ∈ S, ‖u j‖^2 := by
    rw [Finset.mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [sq, Complex.mul_re]
    linarith [Complex.sq_norm_sub_sq_re (u j)]
  have hg : (∑ j ∈ S, (u j).re^2) ≤ (∑ j ∈ S, |(u j).re|)^2 := by
    rw [sq, Finset.sum_mul]
    apply sum_le_sum
    intro j hj
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun k => |(u k).re|)
      (fun _ _ => abs_nonneg _) hj) (abs_nonneg _)
  have hl := single_le_sum (f := fun j => ‖u j‖^2) (fun _ _ => sq_nonneg _) hi
  apply le_of_sq_le_sq _ (by linarith)
  linarith only [hl, he, h2, hg, pow_le_pow_left₀ hh hv 2, sq_nonneg (c+2*(S.card*t))]


-- 用 Cramer 法则和介值定理检测缺边圈。只需要实区间 [0,1] 内有一个行列式零点。
def closedRows (M : Mat n) : Prop :=
  ∃ s : Finset (Fin n), s.Nonempty ∧ ∀ i ∈ s, ∃ j ∈ s, 1 ≤ M i j

set_option maxHeartbeats 1000000 in
lemma real_zero (M : Mat n) (hm : ∀ i j, 0 ≤ M i j) (hc : closedRows M) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ (1-x • M).det = 0 := by
  obtain ⟨s,hs,hc⟩ := hc
  have hn : (univ : Finset (Fin n)).Nonempty := hs.mono (subset_univ _)
  let A := fun x : ℝ => (1-x • M)
  let D := fun x => (A x).det
  let v := fun x => (A x).cramer (fun _ => 1)
  have ha : Continuous A := by unfold A; fun_prop
  have hd : Continuous D := by unfold D; fun_prop
  have hv (i : Fin n) : Continuous (fun x => v x i) := by
    simp only [v, cramer_apply]
    apply Continuous.matrix_det
    apply continuous_matrix
    intro j k
    simp only [updateCol_apply]
    split
    · exact continuous_const
    · unfold A; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
  have hz : D 0 = 1 := by simp [D, A]
  by_contra! h
  have hp (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 < D x := by
    by_contra! hw
    obtain ⟨t,⟨ht,ht'⟩,hh⟩ := intermediate_value_Icc' hx hd.continuousOn
      (show (0:ℝ) ∈ Set.Icc (D x) (D 0) from ⟨hw, by linarith⟩)
    rcases ht.eq_or_lt with ht|ht
    · rw [← ht] at hh; linarith
    exact h _ ht (ht'.trans hx') hh
  have he (x : ℝ) (i) : v x i = D x + x * ∑ j, M i j * v x j := by
    have hh := congrFun (Matrix.mulVec_cramer (A x) (fun _ => (1:ℝ))) i
    change ((1-x • M) *ᵥ v x) i = (D x • (fun _ : Fin n => (1:ℝ))) i at hh
    rw [sub_mulVec, smul_mulVec, one_mulVec] at hh
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, mulVec, dotProduct] at hh
    exact sub_eq_iff_eq_add.mp hh
  let g := fun x => univ.inf' hn (v x)
  have hg : Continuous g := Continuous.finset_inf'_apply (f:=fun i x => v x i) hn (fun i _ => hv i)
  have hg0 : 0 < g 0 := by
    apply (lt_inf'_iff hn).mpr
    intro i _
    rw [he 0 i, hz]; simp
  have hpos : 0 < g 1 := by
    by_contra! hneg
    obtain ⟨x,⟨hx,hx'⟩,hh⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn
      (show (0:ℝ) ∈ Set.Icc (g 1) (g 0) from ⟨hneg,hg0.le⟩)
    have hnn (j) : 0 ≤ v x j := hh.ge.trans (inf'_le _ (mem_univ j))
    apply (show 0 < g x from ?_).ne hh.symm
    apply (lt_inf'_iff hn).mpr
    intro i _
    rw [he x i]
    exact add_pos_of_pos_of_nonneg (hp _ hx hx')
      (mul_nonneg hx (sum_nonneg fun j _ => mul_nonneg (hm i j) (hnn j)))
  obtain ⟨i,hi,hi'⟩ := exists_min_image s (v 1) hs
  obtain ⟨j,hj,hij⟩ := hc i hi
  have hnn (k) : 0 ≤ v 1 k := hpos.le.trans (inf'_le _ (mem_univ k))
  have hl := single_le_sum (f:=fun k => M i k * v 1 k)
    (fun k _ => mul_nonneg (hm i k) (hnn k)) (mem_univ j)
  linarith [he 1 i, hp 1 zero_le_one le_rfl, hi' _ hj, le_mul_of_one_le_left (hnn j) hij]

lemma pen_eval (z : ℂ) :
    (pen N).det.eval z = (1 - z • (N.map Complex.ofRealHom)).det := by
  change (evalRingHom z) (pen N).det = _
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  simp [pen, Matrix.one_apply, apply_ite]
  ring

lemma pen_real (s : ℝ) : (pen N).det.eval (s:ℂ) = ((1-s • N).det : ℂ) := by
  rw [pen_eval]
  change _ = Complex.ofRealHom (1-s • N).det
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  simp [Matrix.one_apply, apply_ite]

lemma deg_pos (h : binary N) (hc : closedRows N) : 0 < (pen N).det.natDegree := by
  obtain ⟨x,-,-,hx⟩ := real_zero N (nn N h) hc
  by_contra! h0
  have hh := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)
  have he := pen_real N x
  have hz := pen_eval N 0
  rw [hh, hx] at he
  rw [hh] at hz
  simp at he hz
  exact zero_ne_one (he.symm.trans hz)

private lemma sq_prod (s : Multiset ℂ) (x : ℂ) :
    (s.map (fun z => x^2 - z^2)).prod =
      (s.map (x - ·)).prod * ((-1)^s.card * (s.map (-x - ·)).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih]
    rw [pow_succ]
    ring

set_option maxHeartbeats 1000000 in
private lemma sq_trace (A : Matrix (Fin n) (Fin n) ℂ) :
    (A * A).trace = (A.charpoly.roots.map (fun z => z^2)).sum := by
  let s := A.charpoly.roots
  have hs : s.card = Fintype.card (Fin n) := by
    unfold s
    rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots]
    simp
  have he (x : ℂ) : (s.map (x - ·)).prod = (scalar (Fin n) x - A).det := by
    rw [← eval_charpoly, (IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic
      A.charpoly_monic]
  have hpoly : (A * A).charpoly = ((s.map (fun z => z^2)).map (X - C ·)).prod := by
    apply Polynomial.funext
    intro t
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0 < 2)
    rw [eval_charpoly, eval_multiset_prod]
    simp only [Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]
    rw [sq_prod, hs, he, he, ← det_neg, ← det_mul]
    congr 1
    rw [map_neg, neg_sub, sub_neg_eq_add, map_pow, sq, add_comm A]
    have hc : Commute (scalar (Fin n) x) A := by
      change Commute (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) x) A
      exact Algebra.commutes x A
    rw [sub_mul, mul_add, mul_add, hc.eq]
    abel
  rw [trace_eq_sum_roots_charpoly, hpoly, roots_multiset_prod_X_sub_C]

private lemma rank_sum_le (D E : Matrix (Fin n) (Fin n) ℂ) :
    (D + E).rank ≤ D.rank + E.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le D.mulVecLin E.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)


def cm (M : Mat n) := M.map Complex.ofRealHom

set_option maxHeartbeats 1000000 in
lemma rank_net (h : binary N) (a : ℝ) : ((cm (net N a)).rank : ℝ) ≤ size N + 1 := by
  classical
  let I := univ.filter fun i => ∃ j, N i j = 1
  have hr : (cm N).rank ≤ I.card := by
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    funext j
    have hz := (h i j).resolve_right (fun he => hi (mem_filter.mpr ⟨mem_univ _,j,he⟩))
    simp [cm, Matrix.row, hz]
  have hI : (I.card:ℝ) ≤ size N := by
    rw [show (I.card : ℝ) = ∑ i, if i ∈ I then (1:ℝ) else 0 by simp]
    apply sum_le_sum
    intro i _
    split
    · next hi =>
      obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
      exact hj ▸ entry_le N h i j
    · exact deg_nn N h i
  let u := fun _ : Fin n => (a:ℂ)
  let v := fun _ : Fin n => (1:ℂ)
  have he : cm (net N a) = cm N + vecMulVec u v := by
    apply Matrix.ext
    intro i j
    simp [cm, net, u, v, vecMulVec_apply]
  rw [he]
  have hu := (rank_sum_le (cm N) (vecMulVec u v)).trans
    (Nat.add_le_add hr (Matrix.rank_vecMulVec_le u v))
  exact le_trans (by exact_mod_cast hu : ((cm N + vecMulVec u v).rank:ℝ) ≤ (I.card:ℝ)+1)
    (by linarith)

lemma as_fin (s : Multiset ℂ) (h : s.card = n) :
    ∃ f : Fin n → ℂ, s = univ.val.map f := by
  subst n
  have hu : s.toList.length = s.card := by simp
  rw [← hu]
  exact ⟨s.toList.get, by rw [Fin.univ_val_map, List.ofFn_get]; simp⟩

set_option maxHeartbeats 1000000 in
lemma count_rank (M : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → ℂ)
    (hf : M.charpoly.roots = univ.val.map f) :
    (univ.filter fun i => f i ≠ 0).card ≤ M.rank := by
  classical
  have hd := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hd
  change M.rank + _ = n at hd
  have hh := LinearMap.finrank_eigenspace_le M.mulVecLin (0:ℂ)
  rw [Module.End.eigenspace_def, zero_smul, sub_zero, Matrix.charpoly_mulVecLin,
    ← count_roots, hf, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map] at hh
  have he : Module.finrank ℂ (LinearMap.ker M.mulVecLin) ≤
      (univ.filter fun i => f i = 0).card := by
    rw [Finset.card_def, filter_val]
    simpa only [Function.comp_def, eq_comm (a:=(0:ℂ))] using hh
  have hc := card_filter_add_card_filter_not (s:=univ) (p:=fun i => f i = 0)
  rw [card_univ, Fintype.card_fin] at hc
  change (univ.filter fun i => f i = 0).card + (univ.filter fun i => f i ≠ 0).card = n at hc
  omega

set_option maxHeartbeats 1000000 in
lemma pen_factor (f : Fin n → ℂ) (hf : (cm N).charpoly.roots = univ.val.map f) :
    (pen N).det = poly (univ.filter fun i => f i ≠ 0) f := by
  classical
  have hs : poly (univ.filter fun i => f i ≠ 0) f = poly univ f := by
    apply prod_subset (filter_subset _ _)
    intro i _ hi
    have h : f i = 0 := by simpa using hi
    simp [lin, h]
  rw [hs]
  apply Polynomial.funext
  intro z
  rw [pen_eval, poly_eval]
  by_cases hz : z = 0
  · simp [hz]
  have he : (1 - z • N.map Complex.ofRealHom) =
      z • (Matrix.scalar (Fin n) z⁻¹ - cm N) := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;> simp [cm, h, hz, mul_sub, scalar_apply]
  rw [he, Matrix.det_smul, ← eval_charpoly,
    (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (cm N).charpoly_monic, hf,
    Multiset.map_map]
  change z^Fintype.card (Fin n) * ∏ i, (z⁻¹ - f i) = _
  rw [← card_univ, ← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [mul_sub, mul_inv_cancel₀ hz, mul_comm z]

set_option maxHeartbeats 1000000 in
lemma spectral_data (M : Mat n) :
    ∃ (S : Finset (Fin n)) (u : Fin n → ℂ),
      (∀ i ∈ S, u i ≠ 0) ∧ (∀ i ∈ S, (cm M).charpoly.IsRoot (u i)) ∧
      S.card ≤ (cm M).rank ∧ (pen M).det = poly S u ∧
      (∑ i ∈ S, (u i).re) = M.trace ∧
      (∑ i ∈ S, (u i ^ 2).re) = (M*M).trace := by
  classical
  obtain ⟨u,hu⟩ := as_fin (n:=n) (cm M).charpoly.roots (by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots]; simp)
  let S := univ.filter fun i => u i ≠ 0
  refine ⟨S, u, fun i hi => (mem_filter.mp hi).2, ?_, count_rank _ _ hu, pen_factor M u hu, ?_, ?_⟩
  · intro i _
    apply (Polynomial.mem_roots (cm M).charpoly_monic.ne_zero).mp
    rw [hu]
    exact Multiset.mem_map.mpr ⟨i, mem_univ_val _, rfl⟩
  · have hh := (cm M).trace_eq_sum_roots_charpoly
    rw [hu] at hh
    change (M.map Complex.ofRealHom).trace = ∑ i, u i at hh
    rw [← AddMonoidHom.map_trace] at hh
    have h' : (∑ i ∈ S, (u i).re) = ∑ i, (u i).re :=
      sum_subset (filter_subset _ _) fun i _ hi => by simp [show u i = 0 by simpa [S] using hi]
    rw [h']
    simpa [Complex.re_sum] using (congrArg Complex.re hh).symm
  · have hh := sq_trace (cm M)
    rw [hu, Multiset.map_map] at hh
    change (M.map Complex.ofRealHom * M.map Complex.ofRealHom).trace = ∑ i, u i^2 at hh
    rw [← Matrix.map_mul, ← AddMonoidHom.map_trace] at hh
    have h' : (∑ i ∈ S, (u i^2).re) = ∑ i, (u i^2).re :=
      sum_subset (filter_subset _ _) fun i _ hi => by simp [show u i = 0 by simpa [S] using hi]
    rw [h']
    simpa [Complex.re_sum] using (congrArg Complex.re hh).symm


set_option maxHeartbeats 1000000 in
lemma net_trace (h : binary N) (hz : ∀ i, N i i = 0) (a : ℝ) :
    (net N a).trace = a*n ∧
    (a*n)^2 + 2*a*size N ≤ (net N a * net N a).trace := by
  have he : net N a = N + a • J n := by
    apply Matrix.ext
    intro i j
    simp [net, J]
  have h1 : (N * J n).trace = size N := by
    simp [Matrix.trace, Matrix.mul_apply, J, size, deg]
  have h2 : (J n * J n).trace = (n:ℝ)^2 := by
    simp [Matrix.trace, Matrix.mul_apply, J, sq]
  have h3 := (Matrix.trace_mul_comm (J n) N).trans h1
  constructor
  · simp [net, Matrix.trace, hz, mul_comm]
  · rw [he]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add,
      trace_smul, smul_eq_mul, h1, h2, h3]
    linarith only [trace_nn_mul (nn N h) (nn N h)]

lemma real_mode (h : binary N) (hc : closedRows N) {a : ℝ} (ha : 0 < a)
    (he : (pen (net N a)).det = poly S u) :
    ∃ i ∈ S, 1 ≤ ‖u i‖ := by
  have hn (i j) : N i j ≤ net N a i j := by simp [net, ha.le]
  obtain ⟨x,hx,hx',hx0⟩ := real_zero (net N a) (fun i j => (nn N h i j).trans (hn i j))
    (by
      obtain ⟨s,hs,hh⟩ := hc
      refine ⟨s,hs,fun i hi => ?_⟩
      obtain ⟨j,hj,hij⟩ := hh i hi
      exact ⟨j,hj,hij.trans (hn i j)⟩)
  have g := pen_real (net N a) x
  rw [he, poly_eval, hx0, Complex.ofReal_zero] at g
  obtain ⟨i,hi,hi'⟩ := prod_eq_zero_iff.mp g
  have hu := congrArg norm (sub_eq_zero.mp hi')
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] at hu
  exact ⟨i,hi,hu.le.trans (mul_le_of_le_one_right (norm_nonneg _) hx')⟩

-- 从原问题取得归一化后的矩阵、参数与谱数据。
structure Sample (k : ℝ) (n : ℕ) where
  M : Mat n
  a : ℝ
  t : ℝ
  S : Finset (Fin n)
  u : Fin n → ℂ
  hn : 0 < (n:ℝ)
  ha : 0 < a
  ht : 0 < t
  hbin : binary M
  hz : ∀ i, M i i = 0
  hc : closedRows M
  hL : 1 ≤ size M
  hnt : (n:ℝ)*t ≤ k
  ht2 : ((n:ℝ)*t)^2 ≤ k*(a*n)
  hS : S.Nonempty
  hm : (S.card:ℝ) ≤ 2*size M
  hu : ∀ i ∈ S, u i ≠ 0
  he : (pen (net M a)).det = poly S u
  hst : ∀ i ∈ S, -t ≤ (u i).re
  h1 : (∑ i ∈ S, (u i).re) = a*n
  h2 : (a*n)^2 + 2*a*size M ≤ ∑ i ∈ S, (u i^2).re

set_option maxHeartbeats 1000000 in
lemma stable_shift (M : Mat n) {e b : ℝ} (hb : 0 < b)
    (h : ∀ z ∈ spectrum ℂ ((e • (1:Mat n) + b • M).map (algebraMap ℝ ℂ)), 0 < z.re)
    (z : ℂ) (hz : (cm M).charpoly.IsRoot z) :
    -(e/b) ≤ z.re := by
  have hh : (e:ℂ)+b*z ∈ spectrum ℂ ((e • (1:Mat n) + b • M).map (algebraMap ℝ ℂ)) := by
    apply Matrix.mem_spectrum_of_isRoot_charpoly
    rw [Polynomial.IsRoot, eval_charpoly]
    rw [Polynomial.IsRoot, eval_charpoly] at hz
    have he : Matrix.scalar (Fin n) ((e:ℂ)+b*z) -
        (e • (1:Mat n) + b • M).map (algebraMap ℝ ℂ) =
        (b:ℂ) • (Matrix.scalar (Fin n) z - cm M) := by
      apply Matrix.ext
      intro i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, cm, hij]
      ring
    rw [he, Matrix.det_smul, hz, mul_zero]
  have ht := h _ hh
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero] at ht
  rw [← neg_div, div_le_iff₀ hb]
  linarith

lemma normalized (h : binary N) (hz : ∀ i, N i i = 0)
    (hc : closedRows N) (hL : 1 ≤ size N) {a e b k : ℝ}
    (hn : 0 < (n:ℝ)) (ha : 0 < a) (he : 0 < e) (hb : 0 < b)
    (hnt : (n:ℝ)*(e/b) ≤ k) (ht2 : ((n:ℝ)*(e/b))^2 ≤ k*(a*n))
    (hs : ∀ z ∈ spectrum ℂ ((e • (1:Mat n) + b • net N a).map (algebraMap ℝ ℂ)), 0 < z.re) :
    Nonempty (Sample k n) := by
  obtain ⟨S,u,hu,hr,hm,hP,h1,h2⟩ := spectral_data (net N a)
  obtain ⟨i,hi,-⟩ := real_mode S u N h hc ha hP
  have hcard : (S.card : ℝ) ≤ (cm (net N a)).rank := by exact_mod_cast hm
  obtain ⟨htr,htr2⟩ := net_trace N h hz a
  exact ⟨⟨N,a,e/b,S,u,hn,ha,div_pos he hb,h,hz,hc,hL,hnt,ht2,⟨i,hi⟩,
    by linarith [rank_net N h a],hu,hP,fun j hj => stable_shift _ hb hs _ (hr j hj),
    h1.trans htr,htr2.trans h2.ge⟩⟩


set_option maxHeartbeats 1000000 in
lemma extract_sample {c q : ℝ} (hc : 0 < c) (hn : 0 < (n:ℝ)) (hq : c*n ≤ q)
    (hx : Exception n q) : Nonempty (Sample (1+1/c) n) := by
  classical
  obtain ⟨G,e,d,he,hd,hl,hqe,⟨i,j,hij,hg⟩,-,⟨x,hx,hfix⟩,hs⟩ := hx
  let M : Mat n := Matrix.of fun i j => if i = j ∨ G j i then 0 else 1
  let a := (1-e)/(d+e)
  have hb := add_pos hd he
  have he' : e < 1 := hl.trans ((div_lt_one (by positivity : 0 < d+1)).mpr (by linarith))
  have ha : 0 < a := div_pos (by linarith) hb
  have hbin : binary M := by
    intro i j
    simp only [M, of_apply]
    split <;> simp
  have hz (i) : M i i = 0 := by simp [M]
  have ha' : (d+e)*a = 1-e := mul_div_cancel₀ _ hb.ne'
  have hA : A G e d = e • (1:Mat n) + (d+e) • net M a := by
    apply Matrix.ext
    intro k l
    by_cases h : k = l
    · subst l
      simp [A, net, hz]
      linarith
    by_cases g : G l k <;> simp [A, net, M, g, h] <;> linarith
  rw [hA] at hfix hs
  have hji : M j i = 1 := by simp [M, hij.symm, hg]
  have hL : 1 ≤ size M := hji.ge.trans ((entry_le M hbin j i).trans
    (single_le_sum (f:=deg M) (fun _ _ => deg_nn M hbin _) (mem_univ j)))
  have hk : c*n*e ≤ d*(1-e) := (le_div_iff₀ he).mp (hq.trans_eq hqe)
  have hnt : n*(e/(d+e)) ≤ (1-e)/c := by
    rw [← mul_div_assoc, div_le_div_iff₀ hb hc]
    linarith [mul_pos he (show 0 < 1-e by linarith)]
  have hbound : n*(e/(d+e)) ≤ 1+1/c := by
    refine hnt.trans ?_
    linarith [div_le_div_of_nonneg_right (show 1-e ≤ 1 by linarith) hc.le]
  have ht2 : ((n:ℝ)*(e/(d+e)))^2 ≤ (1+1/c)*(a*n) := by
    have hmul : (1-e)*(n*(e/(d+e))) ≤ a*n := by
      unfold a
      field_simp
      nlinarith [mul_lt_mul_of_pos_right he' (mul_pos (show 0 < 1-e by linarith) hn)]
    have ht := mul_le_mul_of_nonneg_right hnt (by positivity : 0 ≤ (n:ℝ)*(e/(d+e)))
    rw [div_mul_eq_mul_div] at ht
    linarith only [ht, div_le_div_of_nonneg_right hmul hc.le, mul_pos ha hn,
      show 1/c*(a*n) = a*n/c by ring]
  refine normalized M hbin hz ?_ hL hn ha he hb hbound ht2 hs
  let R := univ.filter fun k => ∃ l, M k l = 1
  have hr (k) : k ∈ R ↔ ∃ l, M k l = 1 := by simp [R]
  refine ⟨R, ⟨j,(hr j).mpr ⟨i,hji⟩⟩, ?_⟩
  intro k hk'
  obtain ⟨l, hkl⟩ := (hr k).mp hk'
  refine ⟨l, ?_, hkl.ge⟩
  by_contra h
  have hzero (m) : M l m = 0 :=
    (hbin l m).resolve_right (fun h' => h ((hr l).mpr ⟨m,h'⟩))
  have heq (b) : e*x b+(d+e)*((∑ m, M b m*x m)+a*(∑ m, x m)) = 1 := by
    have g := congrFun hfix b
    rw [add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec] at g
    simpa only [net, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Matrix.add_apply, of_apply, add_mul, sum_add_distrib, Finset.mul_sum] using g
  have hl' := heq l
  simp only [hzero, zero_mul, sum_const_zero, zero_add] at hl'
  have hle : x l ≤ ∑ m, M k m*x m := by
    simpa only [hkl,one_mul] using single_le_sum (f:=fun m => M k m*x m)
      (fun m _ => mul_nonneg (nn M hbin k m) (hx m).le) (mem_univ l)
  linarith only [heq k, hl', mul_le_mul_of_nonneg_left hle hb.le, mul_pos he (hx k), mul_pos hd (hx l)]


namespace Sample

variable {k : ℝ} (X : Sample k n)

lemma Lpos : 0 < size X.M := lt_of_lt_of_le zero_lt_one X.hL
lemma Cpos : 0 < X.a*n := mul_pos X.ha X.hn

lemma mnt : X.S.card * X.t ≤ k := by
  have h : X.S.card ≤ n := by simpa using card_le_univ X.S
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h : (X.S.card:ℝ) ≤ n) X.ht.le).trans X.hnt

lemma sq_real : (X.a*n)^2 + 2*X.a*size X.M ≤ ∑ i ∈ X.S, (X.u i).re^2 := by
  refine X.h2.trans (sum_le_sum fun i _ => ?_)
  rw [sq, Complex.mul_re]
  nlinarith [sq_nonneg (X.u i).im]

lemma max_le (i : Fin n) (hi : i ∈ X.S) : ‖X.u i‖ ≤ 2*(X.a*n + 2*(n*X.t)) := by
  have hc : (X.S.card:ℝ) ≤ n := by exact_mod_cast (show X.S.card ≤ n by simpa using card_le_univ X.S)
  have h2 := (show 0 ≤ (X.a*n)^2+2*X.a*size X.M from
    add_nonneg (sq_nonneg _) (mul_nonneg (by have := X.ha; positivity) X.Lpos.le)).trans X.h2
  exact (abs_max_bound _ _ X.ht.le X.h1 h2 X.hst i hi).trans
    (by linarith [mul_le_mul_of_nonneg_right hc X.ht.le])

lemma C_bound (hk : 1 ≤ k) : 1 ≤ 100*k*(X.a*n) := by
  obtain ⟨i,hi,hh⟩ := real_mode X.S X.u X.M X.hbin X.hc X.ha X.he
  by_contra! h
  have hl := le_mul_of_one_le_left X.Cpos.le hk
  have ht : (n:ℝ)*X.t < 1/10 := by nlinarith [X.ht2]
  linarith [X.max_le i hi]

set_option maxHeartbeats 1000000 in
lemma L_bound : size X.M ≤ 4*k*n := by
  have hg : (∑ i ∈ X.S, (X.u i).re^2) ≤
      ((∑ i ∈ X.S, |(X.u i).re|))^2 := by
    rw [sq, Finset.sum_mul]
    apply sum_le_sum
    intro i hi
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f:=fun j => |(X.u j).re|)
      (fun _ _ => abs_nonneg _) hi) (abs_nonneg _)
  have hc : (X.S.card:ℝ) ≤ n := by exact_mod_cast (show X.S.card ≤ n by simpa using card_le_univ X.S)
  have hh : ∑ i ∈ X.S, |(X.u i).re| ≤ X.a*n + 2*(n*X.t) := by
    have h := sum_le_sum (s:=X.S) (f:=fun i => |(X.u i).re|)
      (g:=fun i => (X.u i).re+2*X.t) fun i hi => abs_le.mpr
        ⟨by linarith [X.hst i hi], by linarith [X.ht]⟩
    rw [sum_add_distrib, X.h1, sum_const, nsmul_eq_mul] at h
    linarith [mul_le_mul_of_nonneg_right hc X.ht.le]
  have h := X.sq_real.trans (hg.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hh 2))
  apply (mul_le_mul_iff_right₀ X.ha).mp
  linarith only [h, mul_le_mul_of_nonneg_right X.hnt X.Cpos.le, X.ht2]

end Sample


namespace Sample
variable {k : ℝ}

set_option maxHeartbeats 1000000 in
lemma fixed_radius {H η : ℝ} (hk : 1 ≤ k) (hH : 0 ≤ H) (hη : 0 < η) :
    ∃ N₀ : ℝ, ∀ {m : ℕ}, N₀ ≤ (m:ℝ) → ∀ Y : Sample k m,
      mass (poly Y.S Y.u) (exp H) ≤
        (Y.a*m) * exp (H + 1000*k^2 + 2*η*size Y.M) := by
  classical
  have hk0 : 0 < k := by linarith
  let w := min 1 (min (1/(100*k)) (η/(9000*((exp H)^2/η+1))))
  have hw : 0 < w := by unfold w; positivity
  have hw1 : w ≤ 1 := min_le_left _ _
  have hw2 := (le_div_iff₀ (by positivity : 0 < 100*k)).mp
    (show w ≤ 1/(100*k) from (min_le_right _ _).trans (min_le_left _ _))
  have hw3 := (le_div_iff₀ (by positivity : 0 < 9000*((exp H)^2/η+1))).mp
    (show w ≤ η/(9000*((exp H)^2/η+1)) from (min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨D,hD,hcut⟩ := choose_cut hw
  have hD0 : 0 < D := by linarith
  let z := w/(4*D)
  have hz : 0 < z := by unfold z; positivity
  refine ⟨max (k/(w*z)) (16/(w^2*(w^2*z^2))), ?_⟩
  intro m hN Y
  obtain ⟨d,hd,hd',hg⟩ := hcut Y.M Y.hbin Y.Lpos
  obtain ⟨s,hs,hsd,hds,hsep⟩ := select_s hd hw Y.Cpos
  have hsw : s ≤ w := by nlinarith
  have hzs : z ≤ s := by
    apply (div_le_iff₀ (by positivity : 0 < 4*D)).mpr
    nlinarith
  have hn := Y.hn
  have hnt : Y.t ≤ w*s := by
    have hh := (div_le_iff₀ (mul_pos hw hz)).mp (le_trans (le_max_left _ _) hN)
    apply (mul_le_mul_iff_left₀ hn).mp
    linarith [Y.hnt, mul_le_mul_of_nonneg_left hzs (mul_pos hw hn).le]
  have hv : 16 ≤ w^2*(w^2*s^2)*m := by
    have hh := (div_le_iff₀ (by positivity : 0 < w^2*(w^2*z^2))).mp
      (le_trans (le_max_right _ _) hN)
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hzs 2)
      (show 0 ≤ w^4*m by positivity)]
  have hdet := net_det Y.M Y.hbin Y.hz hw hw1 hd hs hsd hds hn Y.ha hg hsep hv
  have hdet' : ‖(poly Y.S Y.u).eval (s:ℂ)‖ ≤
      exp (4010*w*s^2*size Y.M) * |1-s*(Y.a*m)| := by
    rw [← Y.he, pen_real, Complex.norm_real, Real.norm_eq_abs]
    exact hdet
  have h2 := le_trans (le_add_of_nonneg_right
    (show 0 ≤ 2*Y.a*size Y.M by have := Y.ha; have := Y.Lpos; positivity)) Y.sq_real
  obtain ⟨j,hj,hl,hsm⟩ := large_index Y.S Y.u Y.hS Y.Cpos Y.ht.le Y.h1 h2 Y.hst
  have he := spectrum_mass Y.S Y.u j hj hs hw Y.Lpos Y.ht.le Y.hm
    (by linarith [mul_le_mul_of_nonneg_left Y.mnt hs.le, mul_le_mul_of_nonneg_right hsw hk0.le])
    hnt hsep Y.Cpos.le hl hsm hdet'
  have ht := amplify (Y.S.erase j) Y.u hs (hsw.trans hw1) hη Y.Lpos hw
    (show 9000*w*((exp H)^2/η+1) ≤ η by linarith only [hw3])
    (le_trans (by exact_mod_cast card_le_card (erase_subset j Y.S)) Y.hm) he
  have hj' : 1 + exp H * ‖Y.u j‖ ≤ (Y.a*m) * exp (H+1000*k^2) := by
    have hh := Y.C_bound hk
    have hp := Y.Cpos
    have hg' : 1 + ‖Y.u j‖ ≤ (Y.a*m) * (1000*k^2+1) := by
      have hu := mul_le_mul_of_nonneg_left hh hk0.le
      linarith only [Y.max_le j hj, Y.hnt, hu, hh, hp, hk,
        mul_le_mul_of_nonneg_right (show 1 ≤ k^2 by nlinarith) hp.le,
        mul_le_mul_of_nonneg_right (show k ≤ k^2 by nlinarith) hp.le]
    rw [exp_add, mul_left_comm]
    exact le_trans (by nlinarith only [one_le_exp hH] :
      1 + exp H * ‖Y.u j‖ ≤ exp H * (1 + ‖Y.u j‖))
      (mul_le_mul_of_nonneg_left (hg'.trans (mul_le_mul_of_nonneg_left (add_one_le_exp _) hp.le))
        (exp_pos _).le)
  refine (mass_upper Y.S Y.u (exp_pos H).le).trans ?_
  rw [← mul_prod_erase _ _ hj, exp_add (H+1000*k^2), ← mul_assoc (Y.a*m)]
  exact mul_le_mul hj' ht (by positivity) (mul_nonneg Y.Cpos.le (exp_pos _).le)

end Sample


lemma poly_first : (poly S u).coeff 1 = - ∑ i ∈ S, u i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [poly, coeff_one]
  | @insert i S hi ih =>
    have he : poly (insert i S) u = poly S u - C (u i)*poly S u*X := by
      rw [poly, prod_insert hi, lin, poly]; ring
    rw [he, coeff_sub, ih, sum_insert hi]
    have h0 : (poly S u).coeff 0 = 1 := by simp [coeff_zero_eq_eval_zero, poly_eval]
    rw [show (1:ℕ) = 0+1 by rfl, coeff_mul_X, coeff_C_mul, h0]
    ring

lemma scale_lower {r : ℝ} (hr : 0 ≤ r) :
    (∑ i ∈ S, (u i).re) * r ≤ mass (poly S u) r := by
  have g := mass_coeff (poly S u) hr 1
  rw [poly_first, norm_neg, pow_one] at g
  exact le_trans (mul_le_mul_of_nonneg_right
    (by simpa only [Complex.re_sum] using Complex.re_le_norm (∑ i ∈ S, u i)) hr) g

-- 消去扰动参数，控制系数之比。
set_option maxHeartbeats 1000000 in
lemma arith_gap {P D E : ℂ[X]} {a T q : ℝ}
    (ha : 0 < a) (hT : 1 ≤ T) (hD : D ∈ ints) (hE : E ∈ ints)
    (hd : ∀ j, ‖D.coeff j‖ ≤ T) (he : ∀ j, ‖E.coeff j‖ ≤ T)
    (hdeg : 0 < D.natDegree)
    (hp : P = D - C (a:ℂ) * ((C (n:ℂ) * D + E * X) * X))
    (hsmall : ∀ j : ℕ, q+1 ≤ j → ‖P.coeff j‖ * (4*T^2) < a*n) :
    (n ≤ 2*T ∨ (D.natDegree:ℝ) < q) ∧
    (∀ i m : ℕ, 2 ≤ i → i ≤ m → q+1 ≤ i → P.coeff m ≠ 0 →
      ‖P.coeff i‖ ≤ ‖P.coeff m‖ * T) := by
  have ht : 0 < T := by linarith
  by_cases h : (n:ℝ) ≤ 2*T
  · have hm (j : ℕ) (hj : q+1 ≤ j) : ‖P.coeff j‖ * T < a/2 := by
      apply (mul_lt_mul_iff_left₀ (show 0 < 4*T by positivity)).mp
      linarith only [hsmall j hj, mul_le_mul_of_nonneg_left h ha.le]
    refine ⟨Or.inl h, ?_⟩
    intro i m hi him hq hn
    have hq' := hq.trans (show (i:ℝ) ≤ m by exact_mod_cast him)
    have hr := hm i hq
    have hr' := hm m hq'
    rw [coeff_repr hp hi] at hr ⊢
    rw [coeff_repr hp (hi.trans him)] at hn hr' ⊢
    exact lattice_ratio ha hT (integral_coeff hD i) (coeff_lattice hD hE i)
      (integral_coeff hD m) (coeff_lattice hD hE m) (hd i) (hd m) hr hr' hn
  · have hx : (D.natDegree:ℝ) < q := by
      by_contra! h'
      have hh := hsmall (D.natDegree+1) (by push_cast; linarith)
      have hg := top_obstruction ha (lt_of_not_ge h) hD he hdeg hp
      linarith only [hh, hg, mul_le_mul_of_nonneg_left (show 2 ≤ 4*T^2 by nlinarith)
        (norm_nonneg (P.coeff (D.natDegree+1)))]
    refine ⟨Or.inr hx, ?_⟩
    have hrepr (j : ℕ) (hj : 2 ≤ j) (hq : q+1 ≤ j) :
        P.coeff j = -((a:ℂ)*E.coeff (j-2)) := by
      have hlt : D.natDegree + 1 < j := by
        exact_mod_cast (show (D.natDegree:ℝ)+1 < j by linarith)
      rw [coeff_repr hp hj, coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < j),
        coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < j-1)]
      ring
    intro i m hi him hq hn
    rw [hrepr i hi hq, norm_neg, norm_mul]
    rw [hrepr m (hi.trans him) (hq.trans (by exact_mod_cast him))] at hn ⊢
    rw [norm_neg, norm_mul, mul_assoc]
    have hne : E.coeff (m-2) ≠ 0 := by intro he; simp [he] at hn
    exact mul_le_mul_of_nonneg_left ((he _).trans (le_mul_of_one_le_left ht.le
      (lattice_min (integral_coeff hE _) hne))) (norm_nonneg _)

set_option maxHeartbeats 1000000 in
lemma high_coeff {P : ℂ[X]} {H L k η c γ : ℝ}
    (hL : 1 ≤ L) (hη : η ≤ 1) (hc : 0 < c) (hH : 0 ≤ H)
    (hgamma : 1000*k^2 + 20 ≤ H*γ)
    (hp : mass P (exp H) ≤ c*exp (H+1000*k^2 + 2*η*L))
    (j : ℕ) (hj : γ*L+1 ≤ j) :
    ‖P.coeff j‖ * (4*exp (3*L)^2) < c := by
  have h := (mass_coeff P (exp_pos H).le j).trans hp
  rw [← exp_nat_mul] at h
  have h4 : 4 ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [add_one_le_exp 1]
  have ht : 2+2*(3*L) + (H+1000*k^2 + 2*η*L) < j*H := by
    linarith only [mul_le_mul_of_nonneg_left hj hH, mul_le_mul_of_nonneg_right hgamma
      (show 0 ≤ L by linarith), mul_le_mul_of_nonneg_right hL (sq_nonneg k),
      mul_le_mul_of_nonneg_right hη (show 0 ≤ L by linarith), hL]
  apply (mul_lt_mul_iff_left₀ (exp_pos (j*H))).mp
  rw [mul_right_comm]
  refine lt_of_le_of_lt (mul_le_mul h (mul_le_mul_of_nonneg_right h4 (sq_nonneg _))
    (by positivity) (by positivity)) ?_
  rw [← Real.exp_nat_mul, ← exp_add, mul_assoc, ← exp_add]
  apply mul_lt_mul_of_pos_left _ hc
  rw [exp_lt_exp]
  push_cast
  linarith


namespace Sample

variable {k : ℝ} (Y : Sample k n)

set_option maxHeartbeats 1000000 in
lemma arithmetic {H η γ : ℝ} (hη : η ≤ 1) (hH : 0 ≤ H)
    (hgamma : 1000*k^2 + 20 ≤ H*γ)
    (hp : mass (poly Y.S Y.u) (exp H) ≤ (Y.a*n)*exp (H+1000*k^2 + 2*η*size Y.M)) :
    ((n:ℝ) ≤ 2*exp (3*size Y.M) ∨ 1 < γ*size Y.M) ∧
    (∀ i : ℕ, 2 ≤ i → γ*size Y.M+1 ≤ i →
      ‖(poly Y.S Y.u).coeff i‖ ≤ ‖(poly Y.S Y.u).coeff Y.S.card‖ * exp (3*size Y.M)) := by
  obtain ⟨hd,he⟩ := pen_integral Y.M Y.hbin
  obtain ⟨hD,hE⟩ := pen_bound Y.M Y.hbin
  have hT : 1 ≤ exp (3 * size Y.M) := one_le_exp (by linarith [Y.hL])
  have hg := deg_pos Y.M Y.hbin Y.hc
  have hP := Y.he.symm.trans (pen_decomp Y.M Y.a)
  have hc := high_coeff Y.hL hη Y.Cpos hH hgamma hp
  obtain ⟨hlarge,hgap⟩ := arith_gap Y.ha hT hd he
    (fun j => by
      have h := (mass_coeff _ zero_le_one j).trans hD
      rw [one_pow, mul_one] at h
      exact h.trans (exp_le_exp.mpr (by linarith [Y.hL])))
    (fun j => by simpa using (mass_coeff _ zero_le_one j).trans hE) hg hP hc
  refine ⟨hlarge.imp_right (fun h => lt_of_le_of_lt
    (by exact_mod_cast (show 1 ≤ (pen Y.M).det.natDegree from hg)) h), ?_⟩
  intro i hi hgi
  have hdeg := deg_poly Y.S Y.u Y.hu
  by_cases him : i ≤ Y.S.card
  · have hn : poly Y.S Y.u ≠ 0 := by
      intro h
      have hh := mass_pos Y.S Y.u 1 zero_le_one
      simp [h, mass] at hh
    apply hgap i _ hi him hgi
    rw [← hdeg]
    exact leadingCoeff_ne_zero.mpr hn
  · rw [coeff_eq_zero_of_natDegree_lt (show (poly Y.S Y.u).natDegree < i by omega)]
    simp only [norm_zero]
    positivity

set_option maxHeartbeats 1000000 in
lemma last_scale {b H : ℝ} (hk : 1 ≤ k) (hb : 0 < b)
    (hb' : 10000000000*k^3*b ≤ 1)
    (hn : 2000000*k*(exp H+6400*k/b) ≤ n) :
    ∃ R : ℝ, exp H ≤ R ∧ 64 ≤ b*(R*(Y.a*n)) ∧ b*size Y.M ≤ R*(Y.a*n) ∧
      (∀ i ∈ Y.S, -(1/2000000) ≤ R*(Y.u i).re) ∧
      (∑ i ∈ Y.S, R*(Y.u i).re) = R*(Y.a*n) ∧
      (R*(Y.a*n))^2+20*b*(R*(Y.a*n))*size Y.M ≤ ∑ i ∈ Y.S, (R*(Y.u i).re)^2 := by
  let R := 1/(2000000*Y.t)
  have ht := Y.ht
  have hR : 0 < R := by unfold R; positivity
  have he : R*Y.t = 1/2000000 := by unfold R; field_simp
  have hk' : 0 < k := by linarith
  have hn' : (n:ℝ) ≤ 2000000*k*R := by
    linarith only [mul_le_mul_of_nonneg_right Y.hnt hR.le,
      congrArg (fun x : ℝ => n*x) he]
  have hh := (mul_le_mul_iff_right₀ (show 0 < 2000000*k by positivity)).mp (hn.trans hn')
  have hb2 : 10*b*n ≤ R := by
    have hk3 : k ≤ k^3 := by
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ k^2 by nlinarith) hk'.le]
    have hb1 : 20000000*b*k ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_right hk3 hb.le, mul_pos hb hk']
    linarith only [mul_le_mul_of_nonneg_left hn' hb.le, mul_le_mul_of_nonneg_right hb1 hR.le]
  have hh' : 6400*k ≤ R*b := (div_le_iff₀ hb).mp (by linarith [exp_pos H])
  refine ⟨R, by linarith [show 0 < 6400*k/b by positivity], ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [Y.C_bound hk, mul_le_mul_of_nonneg_right hh' Y.Cpos.le]
  · apply (mul_le_mul_iff_right₀ (by positivity : 0 < 100*k)).mp
    have hv : 100*k*(b*size Y.M) ≤ 100*k*(b*(4*k*(2000000*k*R))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Y.L_bound.trans
        (mul_le_mul_of_nonneg_left hn' (by positivity))) hb.le) (by positivity)
    linarith only [hv, mul_le_mul_of_nonneg_right hb' hR.le,
      mul_le_mul_of_nonneg_left (Y.C_bound hk) hR.le, hR]
  · intro i hi
    linarith [mul_le_mul_of_nonneg_left (Y.hst i hi) hR.le]
  · rw [← Finset.mul_sum, Y.h1]
  · simp only [mul_pow, ← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left Y.sq_real (sq_nonneg R),
      mul_le_mul_of_nonneg_right hb2 (mul_pos (mul_pos hR Y.ha) Y.Lpos).le]

end Sample


lemma exp_card {L B : ℝ} (hL : 0 < L) (hB : 0 < B) (hg : 48 ≤ B^2*L) :
    2*L + 1 < exp (B*L/2) := by
  have he := pow_le_pow_left₀ (show 0 ≤ B*L/4+1 by positivity)
    (Real.add_one_le_exp (B*L/4)) 2
  rw [← Real.exp_nat_mul] at he
  push_cast at he
  rw [show 2*(B*L/4) = B*L/2 by ring] at he
  exact lt_of_lt_of_le (by
    linarith only [mul_le_mul_of_nonneg_right hg hL.le, hL, mul_pos hB hL]) he

lemma start_compare {k B K H : ℝ} (Y : Sample k n)
    (hk : 1000*k^2+K ≤ B*size Y.M/2) (hb : 0 < B) {r : ℝ} (hr : exp (-K) ≤ r)
    (h : mass (poly Y.S Y.u) (exp H) ≤ (Y.a*n)*exp (H+1000*k^2+2*(B/8)*size Y.M)) :
    mass (poly Y.S Y.u) (exp H) ≤ exp (B*size Y.M)*mass (poly Y.S Y.u) (r*exp H) := by
  have hr' := (exp_pos _).trans_le hr
  have hh := scale_lower Y.S Y.u (mul_pos hr' (exp_pos H)).le
  rw [Y.h1] at hh
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hh (exp_pos _).le))
  rw [mul_left_comm (exp _) (Y.a*n)]
  apply mul_le_mul_of_nonneg_left _ Y.Cpos.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hr (exp_pos H).le) (exp_pos _).le)
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith [mul_pos hb Y.Lpos]

set_option maxHeartbeats 1000000 in
lemma impossible {k b K U H : ℝ} (Y : Sample k n) (hk : 1 ≤ k)
    (hb : 0 < b) (hb' : b ≤ 1) (hbk : 10000000000*k^3*b ≤ 1)
    (hK : 0 ≤ K) (hKr : exp (-K) ≤ b^2/100000000)
    (hU : 0 < U) (hU1 : 48 ≤ (b^2/100000)^2*U)
    (hU2 : 4*K ≤ b^2/100000*U) (hU3 : 1000*k^2+K ≤ b^2/100000*U/2)
    (hH : 0 ≤ H) (hHb : 8 ≤ H*b) (hHU : (1000*k^2+20)*U ≤ H)
    (hn : 2000000*k*(exp H+6400*k/b) ≤ n) (hn' : 2*exp (3*U) < n)
    (hp : mass (poly Y.S Y.u) (exp H) ≤
      (Y.a*n)*exp (H+1000*k^2 + 2*(b^2/100000/8)*size Y.M)) : False := by
  let B := b^2/100000
  let L := size Y.M
  have hL : 0 < L := Y.Lpos
  have hB : 0 < B := by unfold B; positivity
  have hB1 : B ≤ 1 := by unfold B; nlinarith
  have hu : 1000*k^2+20 ≤ H*(1/U) := by
    rw [← mul_div_assoc, mul_one]
    exact (le_div_iff₀ hU).mpr hHU
  obtain ⟨hh,hgap⟩ := Y.arithmetic (by linarith : B/8 ≤ 1) hH hu hp
  have hl : U < L := by
    rcases hh with h|h
    · have g := exp_lt_exp.mp (show exp (3*U) < exp (3*L) by unfold L; linarith)
      linarith
    · rw [one_div, inv_mul_eq_div, lt_div_iff₀ hU] at h
      exact (one_mul U).symm.trans_lt h
  obtain ⟨R,hr,hd,hD,ht,h1,h2⟩ := Y.last_scale hk hb hbk hn
  have he : 1000*k^2+K ≤ B*L/2 := by
    change 1000*k^2+K ≤ B*U/2 at hU3
    linarith [mul_le_mul_of_nonneg_left hl.le hB.le]
  have hstart := start_compare Y he hB hKr hp
  have hg : 2*L+1 < exp (B*L/2) :=
    exp_card hL hB (hU1.trans (mul_le_mul_of_nonneg_left hl.le (sq_nonneg B)))
  have ha : K*(2*(1/U)*L) ≤ B*L/2 := by
    have hu : 4*K*(1/U) ≤ B := by
      rw [← mul_div_assoc, mul_one]
      exact (div_le_iff₀ hU).mpr hU2
    linarith only [mul_le_mul_of_nonneg_right hu hL.le]
  have hA : 3*L + B*L ≤ H*(b*L)/2 := by
    linarith only [mul_le_mul_of_nonneg_right hHb hL.le, mul_le_mul_of_nonneg_right hB1 hL.le]
  obtain ⟨i,hi,hi'⟩ := bridge Y.S Y.u Y.hu hL hb hb' hd hD Y.hm ht h1 h2 hK hKr hH hr
    hA ha hg hstart
  have hj : 1 < 1/U * L := by
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hU]
    simpa using hl
  have hi2 : 2 ≤ i := by exact_mod_cast (show (2:ℝ) ≤ i by linarith)
  exact hi'.not_ge (hgap i hi2 (by change 1/U * L + 1 ≤ _; linarith))


-- 固定任意正斜率之后，选择参数的次序为 b、K、U、H，最后才选择网络规模。
set_option maxHeartbeats 1000000 in
lemma no_linear {k : ℝ} (hk : 1 ≤ k) :
    ∃ N₀ : ℝ, ∀ n : ℕ, N₀ < (n:ℝ) → ¬ Nonempty (Sample k n) := by
  have hk0 : 0 < k := by linarith
  let b := min 1 (1/(10000000000*k^3))
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := min_le_left _ _
  have hbk : 10000000000*k^3*b ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let K := (b^2/100000000)⁻¹
  have hK : 0 < K := by unfold K; positivity
  have hKr : exp (-K) ≤ b^2/100000000 := by
    rw [exp_neg]
    have hh : K ≤ exp K := by linarith [Real.add_one_le_exp K]
    simpa only [one_div, K, inv_inv] using one_div_le_one_div_of_le hK hh
  let B := b^2/100000
  have hB : 0 < B := by unfold B; positivity
  let U := max (48/B^2) (max (4*K/B) (2*(1000*k^2+K)/B))
  have hU : 0 < U := by unfold U; positivity
  have hu1 : 48 ≤ B^2*U := by
    rw [mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos hB)).mp (le_max_left _ _)
  have hu2 : 4*K ≤ B*U := by
    rw [mul_comm B]
    exact (div_le_iff₀ hB).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hu3 : 1000*k^2+K ≤ B*U/2 := by
    have h : 2*(1000*k^2+K)/B ≤ U := (le_max_right _ _).trans (le_max_right _ _)
    linarith [(div_le_iff₀ hB).mp h]
  let H := max (8/b) ((1000*k^2+20)*U)
  have hH : 0 < H := by unfold H; positivity
  have hHb : 8 ≤ H*b := (div_le_iff₀ hb).mp (le_max_left _ _)
  have hHU : (1000*k^2+20)*U ≤ H := le_max_right _ _
  obtain ⟨N₁,hN₁⟩ := Sample.fixed_radius hk hH.le (by positivity : 0 < B/8)
  refine ⟨max N₁ (max (2000000*k*(exp H+6400*k/b)) (2*exp (3*U))), ?_⟩
  rintro n hn ⟨Y⟩
  obtain ⟨hN,hn'⟩ := max_lt_iff.mp hn
  obtain ⟨hn1,hn2⟩ := max_lt_iff.mp hn'
  exact impossible Y hk hb hb' hbk hK.le hKr hU hu1 hu2 hu3 hH.le hHb hHU hn1.le hn2
    (hN₁ hN.le Y)

end Clique

theorem OMA.disproof : ¬ (type_of% @OMA.S_ctln_clique_rule_threshold_linear.main) := by
  rintro ⟨c,hc,N,h⟩
  have hk : 1 ≤ (1:ℝ)+1/c := le_add_of_nonneg_right (by positivity)
  obtain ⟨R,hR⟩ := Clique.no_linear hk
  obtain ⟨n,hn⟩ := exists_nat_gt (max R (N:ℝ))
  obtain ⟨hr,hn'⟩ := max_lt_iff.mp hn
  obtain ⟨q,hq,hx⟩ := h n (by exact_mod_cast hn'.le)
  exact hR n hr (Clique.extract_sample hc (lt_of_le_of_lt (Nat.cast_nonneg N) hn') hq hx)

