import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1 of step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
## From a uniform lattice to arbitrarily narrow sign brackets

The reference count in Platt and Trudgian (Theorem 1 and §2 of
https://arxiv.org/abs/2004.09765) motivates looking for strict signs at
many points. The specific sufficient conditions below are separate from
their computation. For the contour identity behind the quadrature input,
see the Riemann–Siegel argument in
https://github.com/lefttosolve2/open-math-agents/pull/385820.

Here we only need expensive evaluations on a fixed grid of spacing 1/160.
The numerical input contains no zeta or gamma values, infinite sums or
integrals. Node values are finite sums of elementary functions. The same
table of values serves both ordinary and extremely close brackets.

We interpolate the unrotated complex function, applying the rotation
only at the requested ordinate. The 160 nearest nodes have offsets of
norm at most 1/2. Cauchy's formula bounds the tail above degree 159 by
2^(-89). Each Lagrange weight has norm at most 80 by comparing two
factorial products, including when the query is a node. A phase error
of 2^(-114) times at most 2^20 and a quadrature error of 2^(-94)
give at most 2^(-93) total error per node. Thus the error after rotation
is at most 12800 · (2^(-89) + 2^(-93)) + 2^(-89) < 2^(-75).

The three analytic estimates and the large numerical verification
remain open. No separation or simplicity of zeros is assumed.
-/

open Complex Metric Finset
open scoped Real Topology Classical ComplexConjugate

/-- A coarse growth bound on the circles used in Cauchy's formula. -/
def H1 : Prop :=
  ∀ t : ℝ, 12 ≤ t → t ≤ 3000175332800 →
    ∀ z ∈ sphere (1/2 + (t:ℂ)*I) 1, ‖riemannZeta z‖ ≤ 2^70

/-- Phase only. Use the gamma recurrence 256 times before the
twelve Bernoulli corrections. The real constant cancels. -/
def H2 : Prop :=
  let s := fun t : ℝ => (1/2:ℂ) + t*I
  let C := fun t : ℝ =>
    let z := s t / 2
    let w := z + 256
    let L := (w-1/2)*log w-w-(Real.log π:ℂ)*z -
      (∑ j ∈ range 256, log (z+j)) +
      ∑ k ∈ Icc 1 12, (bernoulli (2*k) : ℂ) /
        (2*(k:ℂ)*(2*(k:ℂ)-1)*w^(2*k-1))
    exp ((-2:ℂ)*L.im*I)
  ∀ t : ℝ, 11 ≤ t → t ≤ 3000175332801 →
    ‖C t - Gammaℝ (1-s t) / Gammaℝ (s t)‖ ≤ 1/2^114

/-- The critical-line Riemann–Siegel formula with the exact reflection
factor. The slant integral is sampled along a line through a half integer
at intervals of 1/128 in the real direction. -/
def H3 : Prop :=
  let s := fun t : ℝ => (1/2:ℂ) + t*I
  let F := fun t : ℝ =>
    let m := ⌊Real.sqrt (t/(2*π))⌋₊
    let K := fun j : ℕ =>
      let x : ℂ := (m:ℂ) + 1/2 + (1+I)*((j:ℂ)/128-12)
      x ^ (-s t) * exp (π*I*x^2) / (2*I*sin (π*x))
    (∑ n ∈ Icc 1 m, (n:ℂ)^(-s t)) - (1+I)/128 * ∑ j ∈ range 3073, K j
  ∀ t : ℝ, 11 ≤ t → t ≤ 3000175332801 →
    ‖F t + Gammaℝ (1-s t) / Gammaℝ (s t) * conj (F t) - riemannZeta (s t)‖ ≤ 1/2^94

/-- Finite numerical input. Check disjoint ordered rational brackets
using only elementary functions. Each lattice node can be reused by
every nearby endpoint, regardless of the widths of the brackets. -/
def H4 : Prop :=
  let s := fun t : ℝ => (1/2:ℂ) + t*I
  let F := fun t : ℝ =>
    let m := ⌊Real.sqrt (t/(2*π))⌋₊
    let K := fun j : ℕ =>
      let x : ℂ := (m:ℂ) + 1/2 + (1+I)*((j:ℂ)/128-12)
      x ^ (-s t) * exp (π*I*x^2) / (2*I*sin (π*x))
    (∑ n ∈ Icc 1 m, (n:ℂ)^(-s t)) - (1+I)/128 * ∑ j ∈ range 3073, K j
  let C := fun t : ℝ =>
    let z := s t / 2
    let w := z + 256
    let L := (w-1/2)*log w-w-(Real.log π:ℂ)*z -
      (∑ j ∈ range 256, log (z+j)) +
      ∑ k ∈ Icc 1 12, (bernoulli (2*k) : ℂ) /
        (2*(k:ℂ)*(2*(k:ℂ)-1)*w^(2*k-1))
    exp ((-2:ℂ)*L.im*I)
  let Test := fun (t r : ℝ) =>
    let z := s t/2
    let v := z*log z-z-log z/2-(Real.log π:ℂ)*z
    let n := ⌊160*t-79⌋₊
    let h := fun j : ℕ => ((n:ℝ)+j)/160
    let u := fun j : ℕ => (↑((j:ℝ)-(160*t-n)) * I : ℂ)/160
    let a := fun j : ℕ => ∏ k ∈ (range 160).erase j, -u k / (u j-u k)
    (∀ j ∈ range 160, ‖F (h j)‖ ≤ 2^20) ∧
    1/2^75 < r * (exp (v.im * I) *
      ∑ j ∈ range 160, a j * (F (h j) + C (h j)*conj (F (h j)))).re
  ∃ l b : ℕ → ℚ, ∀ i < 12363153437138,
    12 ≤ l i ∧ l i < b i ∧ b i ≤ 3000175332800 ∧
    (i+1 < 12363153437138 → b i ≤ l (i+1)) ∧
    ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ Test (l i) r ∧ Test (b i) (-r)

lemma leftProd (g : ℕ → ℕ) (n : ℕ) (hg : ∀ k < n, g k = n-k) :
    ∏ k ∈ range n, g k = n.factorial := by
  rw [← prod_range_reflect, ← prod_range_add_one_eq_factorial]
  refine prod_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [hg _ (by omega)]
  omega

lemma numProd (j : ℕ) (hj : j ∈ range 160) :
    ∏ k ∈ (range 160).erase j, ((80-k)+(k+1-80)) ≤
      Nat.factorial 80 * Nat.factorial 80 := by
  let g := fun k : ℕ => (80-k)+(k+1-80)
  have hl : ∏ k ∈ range 80, g k = Nat.factorial 80 :=
    leftProd g 80 (by intro k hk; dsimp [g];omega)
  have hr : ∏ k ∈ range 80, g (80+k) = Nat.factorial 80 := by
    rw [← prod_range_add_one_eq_factorial]
    exact prod_congr rfl (by intro k hk; dsimp [g];omega)
  have ht := prod_range_add g 80 80
  rw [hl,hr] at ht
  have h1 : 1 ≤ g j := by dsimp [g]; omega
  exact (Nat.le_mul_of_pos_right _ h1).trans (le_of_eq (((range 160).prod_erase_mul g hj).trans ht))

lemma denProd (j : ℕ) (hj : j ∈ range 160) :
    Nat.factorial 79 * Nat.factorial 80 ≤
      ∏ k ∈ (range 160).erase j, ((j-k)+(k-j)) := by
  let g := fun k : ℕ => if k = j then 1 else (j-k)+(k-j)
  have hj' : j ≤ 159 := by rw [mem_range] at hj;omega
  have hl := leftProd g j (by intro k hk; dsimp [g]; split <;> omega)
  have hr : ∏ k ∈ range ((159-j)+1), g (j+k) = (159-j).factorial := by
    rw [prod_range_succ',show g (j+0) = 1 by simp [g],mul_one, ← prod_range_add_one_eq_factorial]
    refine prod_congr rfl fun k hk => ?_
    dsimp [g]
    split <;> omega
  have ht := prod_range_add g j ((159-j)+1)
  rw [hl,hr,show j+(159-j+1)=160 by omega, ← prod_erase_mul _ _ hj,
      show g j = 1 by simp [g],mul_one] at ht
  have he : ∏ k ∈ (range 160).erase j, ((j-k)+(k-j)) =
      ∏ k ∈ (range 160).erase j, g k :=
    prod_congr rfl fun k hk => (if_neg (mem_erase.mp hk).1).symm
  rw [he,ht]
  have hc := Nat.choose_le_middle j 159
  have hle := Nat.mul_le_mul_right (j.factorial * (159-j).factorial) hc
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (by decide : 79 ≤ 159))
  rw [← mul_assoc,show Nat.factorial 80 = (159-79).factorial by rfl,
    Nat.choose_mul_factorial_mul_factorial (by decide : 79 ≤ 159)]
  rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hj'] at hle
  exact hle

open Polynomial in
lemma moments {u : ℕ → ℂ} (hu : Function.Injective u)
    (k : ℕ) (hk : k ∈ range 160) :
    (∑ j ∈ range 160, (∏ l ∈ (range 160).erase j, -u l / (u j-u l)) * u j ^ k) =
      (0:ℂ)^k := by
  have hdeg : (X^k : Polynomial ℂ).degree < (↑(range 160).card : WithBot ℕ) := by
    simpa only [degree_X_pow, card_range, Nat.cast_lt, mem_range] using hk
  have h := congrArg (eval (0:ℂ)) (Lagrange.eq_interpolate (hu.injOn) hdeg)
  rw [Lagrange.interpolate_apply,eval_finsetSum,eval_pow,eval_X] at h
  rw [h]
  refine sum_congr rfl fun j hj => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X,mul_comm,Lagrange.basis,eval_prod]
  congr 1
  apply prod_congr rfl
  intro l hl
  rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_C,eval_X,zero_sub,div_eq_mul_inv,mul_comm]

lemma weightBound {x : ℝ} (h₀ : 79 ≤ x) (h₁ : x ≤ 80)
    {u : ℕ → ℂ} (hu : ∀ j : ℕ, u j = (↑((j:ℝ)-x) * I) / 160)
    {j : ℕ} (hj : j ∈ range 160) :
    ‖∏ k ∈ (range 160).erase j, -u k / (u j-u k)‖ ≤ 80 := by
  let S := (range 160).erase j
  have hn : ∏ k ∈ S, |(k:ℝ)-x| ≤ (↑(Nat.factorial 80) : ℝ) * ↑(Nat.factorial 80) := by
    refine le_trans (b := ∏ k ∈ S, (↑((80-k)+(k+1-80)) : ℝ)) ?_ ?_
    · refine prod_le_prod (fun k hk => abs_nonneg _) fun k hk => ?_
      rcases le_or_gt 80 k with h | h
      · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub (by omega)]
        push_cast
        apply abs_le.mpr
        have hk' : 80 ≤ (k:ℝ) := by exact_mod_cast h
        constructor <;> linarith
      · rw [Nat.sub_eq_zero_of_le (show k+1 ≤ 80 by omega),add_zero,Nat.cast_sub h.le]
        push_cast
        have hk' : (k:ℝ) ≤ 79 := by exact_mod_cast (show k ≤ 79 by omega)
        exact abs_le.mpr (by constructor <;> linarith)
    · exact_mod_cast numProd j hj
  have hd : (↑(Nat.factorial 79) : ℝ) * ↑(Nat.factorial 80) ≤ ∏ k ∈ S, |(j:ℝ)-k| := by
    refine le_trans (b := ∏ k ∈ S, (↑((j-k)+(k-j)) : ℝ)) ?_ ?_
    · exact_mod_cast denProd j hj
    · refine le_of_eq (prod_congr rfl fun k _ => ?_)
      rcases le_total j k with h|h
      · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,abs_of_nonneg]
        exact sub_nonneg.mpr (by exact_mod_cast h)
      · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg]
        exact sub_nonneg.mpr (by exact_mod_cast h)
  have hr (k : ℕ) : ‖-u k / (u j-u k)‖ = |(k:ℝ)-x| / |(j:ℝ)-k| := by
    rw [norm_div,norm_neg,hu,hu, ← sub_div, ← sub_mul, ← ofReal_sub,sub_sub_sub_cancel_right,
      norm_div,norm_div,norm_mul,norm_mul,norm_I,mul_one,mul_one,norm_real,norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs, div_div_div_cancel_right₀]
    norm_num
  rw [norm_prod]
  simp_rw [hr]
  rw [prod_div_distrib]
  apply (div_le_iff₀ (lt_of_lt_of_le (by positivity) hd)).mpr
  refine hn.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 80)))
  rw [← mul_assoc, show Nat.factorial 80 = 80 * Nat.factorial 79 from Nat.factorial_succ 79]
  push_cast
  exact le_rfl

lemma geometricTail {f : ℂ → ℂ} {c : ℂ}
    (hd : DifferentiableOn ℂ f (closedBall c 1))
    (hb : ∀ z ∈ sphere c 1, ‖f z‖ ≤ 2^70)
    {w : ℂ} (hw : ‖w‖ ≤ 1/2) :
    ‖f (c+w) - ∑ k ∈ range 160, w ^ k * (cauchyPowerSeries f c 1).coeff k‖ ≤
      (1:ℝ)/2^89 := by
  have hs : HasFPowerSeriesOnBall f (cauchyPowerSeries f c 1) c 1 := by
    simpa using DifferentiableOn.hasFPowerSeriesOnBall (R := 1) hd (by norm_num)
  have hw' : w ∈ eball (0:ℂ) 1 := by
    rw [mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
  have S := hs.hasSum hw'
  have S' := (hasSum_nat_add_iff' 160).mpr S
  have geo := (hasSum_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num)).mul_right
    ((1/2:ℝ)^160 * 2^70)
  have major (n : ℕ) : ‖(cauchyPowerSeries f c 1 (n+160)) (fun _ => w)‖ ≤
      (1/2:ℝ)^n * ((1/2:ℝ)^160 * 2^70) := by
    rw [cauchyPowerSeries_apply, ← mul_assoc, ← pow_add, ← one_mul ((1/2:ℝ)^(n+160) * 2^70)]
    apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const zero_le_one
    intro z hz
    have hz' : ‖z-c‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hz
    rw [norm_smul, norm_smul,norm_pow, norm_div, norm_inv, hz', inv_one, one_mul, div_one]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hw _) (hb z hz) (by positivity) (by positivity)
  have h := S'.norm_le_of_bounded geo major
  simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul] at h
  exact h.trans (by norm_num)

lemma interpolate {f : ℂ → ℂ} {c : ℂ}
    (hd : DifferentiableOn ℂ f (closedBall c 1))
    (hb : ∀ z ∈ sphere c 1, ‖f z‖ ≤ 2^70)
    {u a q : ℕ → ℂ}
    (hu : ∀ j ∈ range 160, ‖u j‖ ≤ 1/2)
    (he : ∀ j ∈ range 160, ‖q j - f (c + u j)‖ ≤ 1/2^93)
    (hs : ∑ j ∈ range 160, ‖a j‖ ≤ 12800)
    (hm : ∀ k ∈ range 160, ∑ j ∈ range 160, a j * u j ^ k = (0:ℂ) ^ k) :
    ‖(∑ j ∈ range 160, a j * q j) - f c‖ ≤ 1/2^75 := by
  let P := fun w : ℂ => ∑ k ∈ range 160, w ^ k * (cauchyPowerSeries f c 1).coeff k
  have hp : ∑ j ∈ range 160, a j * P (u j) = P 0 := by
    dsimp only [P]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_mul, hm k hk]
  have hx (j : ℕ) (hj : j ∈ range 160) :
      ‖q j - P (u j)‖ ≤ (1:ℝ)/2^93 + 1/2^89 :=
    (norm_sub_le_norm_sub_add_norm_sub _ (f (c + u j)) _).trans
      (add_le_add (he j hj) (geometricTail hd hb (hu j hj)))
  have hz : ‖P 0 - f c‖ ≤ (1:ℝ)/2^89 := by
    rw [norm_sub_rev]
    simpa only [add_zero] using geometricTail hd hb (w := 0) (by norm_num)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P 0) _).trans ?_
  suffices h : ‖(∑ j ∈ range 160, a j * q j) - P 0‖ ≤ 12800*((1:ℝ)/2^93 + 1/2^89) by
    exact (add_le_add h hz).trans (by norm_num)
  rw [← hp, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ 1/2^93+1/2^89 by positivity))
  rw [Finset.sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (hx j hj) (norm_nonneg _)

lemma signedEstimate {p q z : ℂ} {r : ℝ}
    (hr : r = 1 ∨ r = -1) (hp : ‖p‖ = 1)
    (he : ‖q - z‖ ≤ 1/2^75) (hq : 1/2^75 < r * (p*q).re) :
    0 < r * (p*z).re := by
  have h : |(p*q).re - (p*z).re| ≤ 1/2^75 := by
    rw [← sub_re, ← mul_sub]
    refine (abs_re_le_norm _).trans ?_
    rwa [norm_mul,hp, one_mul]
  have h' := abs_le.mp h
  rcases hr with rfl|rfl <;> linarith

lemma latticeSign {t : ℝ} {n : ℕ} {q : ℕ → ℂ} {r : ℝ} {v : ℝ}
    (hr : r = 1 ∨ r = -1)
    (ht : 12 ≤ t) (hx : 79 ≤ 160*t-n) (hx' : 160*t-n ≤ 80)
    (hb : ∀ z ∈ sphere (1/2+(t:ℂ)*I) 1, ‖riemannZeta z‖ ≤ 2^70)
    (he : ∀ j ∈ range 160,
      ‖q j - riemannZeta (1/2 + (↑(((n:ℝ)+j)/160):ℂ)*I)‖ ≤ 1/2^93)
    (hv : let u := fun j : ℕ => (↑((j:ℝ)-(160*t-n)) * I : ℂ)/160
          let a := fun j : ℕ => ∏ k ∈ (range 160).erase j, -u k / (u j - u k)
          1/2^75 < r * (exp (v * I) * ∑ j ∈ range 160, a j * q j).re) :
    0 < r * (exp (v * I) * riemannZeta (1/2 + (t:ℂ)*I)).re := by
  let u := fun j : ℕ => (↑((j:ℝ)-(160*t-n)) * I : ℂ)/160
  let a := fun j : ℕ => ∏ k ∈ (range 160).erase j, -u k / (u j - u k)
  let c := 1/2 + (t:ℂ)*I
  have hinj : Function.Injective u := by
    intro i j hij
    have h := congrArg Complex.im hij
    simp [u, Complex.div_ofNat_im] at h
    exact_mod_cast h
  have hd : DifferentiableOn ℂ riemannZeta (closedBall c 1) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_riemannZeta
    rintro rfl
    have H := (Complex.abs_im_le_norm (1-c)).trans (by
      simpa only [mem_closedBall,dist_eq_norm] using hz : ‖(1:ℂ)-c‖ ≤ 1)
    simp [c] at H
    linarith [le_abs_self t]
  refine signedEstimate (q := ∑ j ∈ range 160, a j * q j) hr (by simp) ?_ hv
  refine interpolate (u := u) hd hb ?_ ?_ ?_ (moments hinj)
  · intro j hj
    have hj' : (j:ℝ) ≤ 159 := by
      exact_mod_cast (show j ≤ 159 by rw [mem_range] at hj;omega)
    simp only [u,norm_div,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
    norm_num
    rw [div_le_iff₀ (by norm_num),abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  · intro j hj
    have heq : c + u j = 1/2 + (↑(((n:ℝ)+j)/160):ℂ)*I := by
      dsimp only [c,u]
      push_cast
      ring
    rw [heq]
    exact he j hj
  · refine (sum_le_sum fun j (hj : j ∈ range 160) =>
      weightBound hx hx' (u := u) (fun k => rfl) hj).trans ?_
    norm_num

lemma combineErrors {F C X Z : ℂ} (hf : ‖F‖ ≤ 2^20)
    (hp : ‖C-X‖ ≤ 1/2^114) (hq : ‖F + X*conj F - Z‖ ≤ 1/2^94) :
    ‖F + C*conj F - Z‖ ≤ 1/2^93 := by
  rw [show F + C*conj F - Z = (C-X)*conj F + (F + X*conj F - Z) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_conj]
  refine (add_le_add (mul_le_mul hp hf (norm_nonneg _) (by positivity)) hq).trans ?_
  norm_num

lemma signsOfTests
    {F C : ℝ → ℂ}
    (hg : H1)
    (hn : ∀ t : ℝ, 11 ≤ t → t ≤ 3000175332801 → ‖F t‖ ≤ 2^20 →
      ‖F t + C t*conj (F t) - riemannZeta (1/2 + (t:ℂ)*I)‖ ≤ 1/2^93)
    {t r : ℝ} (ht : 12 ≤ t) (ht' : t ≤ 3000175332800) (hr : r = 1 ∨ r = -1) :
    let z := (1/2+(t:ℂ)*I)/2
    let v := z*log z-z-log z/2-(Real.log π:ℂ)*z
    let n := ⌊160*t-79⌋₊
    let h := fun j : ℕ => ((n:ℝ)+j)/160
    let u := fun j : ℕ => (↑((j:ℝ)-(160*t-n)) * I : ℂ)/160
    let a := fun j : ℕ => ∏ k ∈ (range 160).erase j, -u k / (u j-u k)
    ((∀ j ∈ range 160, ‖F (h j)‖ ≤ 2^20) ∧
      1/2^75 < r * (exp (v.im * I) *
        ∑ j ∈ range 160, a j * (F (h j) + C (h j)*conj (F (h j)))).re) →
    0 < r * (exp (v.im * I) * riemannZeta (1/2 + (t:ℂ)*I)).re := by
  intro z v n h u a H
  have hn₁ : (n:ℝ) ≤ 160*t-79 := Nat.floor_le (by linarith)
  have hn₂ : 160*t-79 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine latticeSign (q := fun j => F (h j) + C (h j)*conj (F (h j)))
    (n := n) hr ht (by linarith) (by linarith) (hg t ht ht') ?_ H.2
  intro j hj
  have hj' : (j:ℝ) ≤ 159 := by
    exact_mod_cast (show j ≤ 159 by rw [mem_range] at hj;omega)
  exact hn (h j) (by unfold h;linarith [Nat.cast_nonneg (α := ℝ) j])
    (by unfold h;linarith) (H.1 j hj)

lemma countBrackets {N : ℕ} (hN : 0 < N) (G : ℝ → ℝ)
    (l b : ℕ → ℚ)
    (hw : ∀ i < N, 12 ≤ l i ∧ l i < b i ∧ b i ≤ 3000175332800 ∧
      (i+1 < N → b i ≤ l (i+1)) ∧ G (l i) * G (b i) < 0) :
    ∃ (m : ℕ) (v : ℕ → ℝ) (c : ℕ → ℕ), 12 ≤ v 0 ∧ v m ≤ 3000175332800 ∧
      N ≤ ∑ i ∈ range m, c i ∧
      ∀ i, i < m → ∃ (M : ℕ) (y : ℕ → ℝ), StrictMono y ∧ v i ≤ y 0 ∧ y M ≤ v (i+1) ∧
        c i ≤ ((range M).filter (fun j => G (y j) * G (y (j+1)) < 0)).card := by
  let v := fun i => if i < N then (l i:ℝ) else 3000175332800
  refine ⟨N, v, fun _ => 1, ?_, ?_, ?_, ?_⟩
  · simp only [v, if_pos hN]
    exact_mod_cast (hw 0 hN).1
  · simp [v]
  · simp
  intro i hi
  obtain ⟨_,hlt,hb,hnext,hneg⟩ := hw i hi
  let y := fun k : ℕ => (l i:ℝ) + k*((b i:ℝ)-l i)
  have h0 : y 0 = (l i:ℝ) := by simp [y]
  have h1 : y 1 = (b i:ℝ) := by simp [y]
  refine ⟨1,y,?_,?_,?_,?_⟩
  · intro j k hjk
    exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hjk)
      (sub_pos.mpr (by exact_mod_cast hlt : (l i:ℝ) < b i))) _
  · simp [v,hi,h0]
  · rw [h1]
    dsimp only [v]
    split
    · next h => exact_mod_cast hnext h
    · exact_mod_cast hb
  · simpa only [range_one,filter_singleton,zero_add,h0,h1,if_pos hneg,card_singleton] using
      (le_refl (1:ℕ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro hg hp hq hw
  let s := fun t : ℝ => (1/2:ℂ) + t*I
  let F := fun t : ℝ =>
    let m := ⌊Real.sqrt (t/(2*π))⌋₊
    let K := fun j : ℕ =>
      let x : ℂ := (m:ℂ) + 1/2 + (1+I)*((j:ℂ)/128-12)
      x ^ (-s t) * exp (π*I*x^2) / (2*I*sin (π*x))
    (∑ n ∈ Icc 1 m, (n:ℂ)^(-s t)) - (1+I)/128 * ∑ j ∈ range 3073, K j
  let C := fun t : ℝ =>
    let z := s t / 2
    let w := z + 256
    let L := (w-1/2)*log w-w-(Real.log π:ℂ)*z -
      (∑ j ∈ range 256, log (z+j)) +
      ∑ k ∈ Icc 1 12, (bernoulli (2*k) : ℂ) /
        (2*(k:ℂ)*(2*(k:ℂ)-1)*w^(2*k-1))
    exp ((-2:ℂ)*L.im*I)
  have hn (t : ℝ) (ht : 11 ≤ t) (ht' : t ≤ 3000175332801) (hf : ‖F t‖ ≤ 2^20) :
      ‖F t + C t*conj (F t) - riemannZeta (s t)‖ ≤ 1/2^93 :=
    combineErrors hf (hp t ht ht') (hq t ht ht')
  obtain ⟨l,b,h⟩ := hw
  let G := fun t : ℝ =>
    let z := s t/2
    let v := z*log z-z-log z/2-(Real.log π:ℂ)*z
    (exp (v.im * I) * riemannZeta (s t)).re
  refine countBrackets (N := 12363153437138) (by decide) G l b ?_
  intro i hi
  obtain ⟨hl,hlb,hb,hnext,r,hr,h₁,h₂⟩ := h i hi
  refine ⟨hl,hlb,hb,hnext,?_⟩
  have ha : 0 < r * G (l i) :=
    signsOfTests (F := F) (C := C) hg hn (by exact_mod_cast hl)
      (by exact_mod_cast (le_trans hlb.le hb)) hr h₁
  have hr' : -r = 1 ∨ -r = -1 := by rcases hr with rfl|rfl <;> norm_num
  have hc : 0 < -r * G (b i) :=
    signsOfTests (F := F) (C := C) hg hn (by exact_mod_cast (le_trans hl hlb.le))
      (by exact_mod_cast hb) hr' h₂
  rcases hr with rfl | rfl
  · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)


end OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
