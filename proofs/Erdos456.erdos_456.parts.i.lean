import FormalConjectures.ErdosProblems.«456»
import Mathlib

/-!
# Erdős 456(i) 的反证

取两个依次选定的常数 D、J，令 h 趋于无穷，在 log N 与 DJh 同阶的区间里
计数 h < a ≤ 2h、n ≤ N、an+1 为素数的数对。Siegel–Walfisz 给出总数下界。
若 m n < p n 对密度一的 n 成立，二阶矩估计允许删掉例外集合。

* 小素因子的对数之和用一维筛控制。平方因子和素数幂覆盖产生的误差有界于
  一个均值有界的非负函数 noise。
* 对其余数对，写 n = P*s，其中 P 是大素因子。从最小覆盖中剥离负责 P 的
  素数幂，得到 d ∣ s、b ≤ 2h*d/m(d)，且 (s/d)*b < a*s。
  于是 P、a*s*P+1、(s/d)*b*P+1 同为素数，后两条线性式互异。
* 按 s 的权重 G 分组。权重大的部分用二维筛，权重小的部分用三维筛。
  对 a 求平均可控制两条线性式之差贡献的因子。依次选择 D、权重阈值和 J，
  三项上界之和严格小于所需下界。

部分证明改写自 lefttosolve2/open-math-agents 的
proofs/Erdos456.erdos_456.parts.ii.lean（Apache-2.0），包括素数分布、
二维筛及平方自由部分的加权估计。这里扩展了筛的维数、覆盖分解及素数幂估计。
问题和分解思路参考 David Turturean，https://github.com/davidturturean/erdos-456 。
特征标部分源于 Jonas Whidden 的 Bombieri-Vinogradov in Lean
https://github.com/kimihiro64/bombieri-vinogradov （Apache-2.0）。
-/

namespace RatioSW
/- Adapted for the present logarithmic range from the Apache-2.0 proof in
lefttosolve2/open-math-agents, ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov,
including the Siegel-Walfisz component and character reduction by Jonas Whidden. -/

/- Siegel-Walfisz theorem; adapted from Whidden, PrimeNumberTheoremAnd, Robin1984, and openai/math (Apache-2.0). -/

noncomputable section
abbrev Ā := DirichletCharacter ℂ
abbrev ā := ArithmeticFunction.vonMangoldt
abbrev Ă := Real.log
abbrev ă := @mul_le_mul_of_nonneg_left
abbrev Ą := @mul_le_mul_of_nonneg_right
abbrev ą {N M : ℕ} := @DirichletCharacter.mul ℂ _ N M
abbrev Ć (n : ℕ) := NeZero n
abbrev ć := @toArithmeticFunction ℂ _
abbrev Ĉ (n : ℕ) := ArithmeticFunction.vonMangoldt_nonneg (n := n)
abbrev ĉ {N : ℕ} [NeZero N] {χ : Ā N} (h : χ ≠ 1) := DirichletCharacter.differentiable_LFunction h
abbrev Ċ {N : ℕ} [NeZero N] (χ : Ā N) {s : ℂ} (h : 1 < s.re) := DirichletCharacter.LFunction_eq_LSeries χ h
abbrev ċ {x : ℝ} (h : 0 < x) (y : ℝ) := Real.rpow_pos_of_pos h y
abbrev Č {x y z : ℝ} (h1 : 1 ≤ x) (h2 : y ≤ z) := Real.rpow_le_rpow_of_exponent_le h1 h2
abbrev č {x y z : ℝ} (h1 : 0 < x) (h2 : x ≤ y) (h3 : z ≤ 0) := Real.rpow_le_rpow_of_nonpos h1 h2 h3
abbrev Ď {x : ℝ} (h : 0 ≤ x) (y : ℝ) := Real.rpow_nonneg h y
abbrev ď {x : ℝ} (h : 0 < x) (y z : ℝ) := Real.rpow_add h y z
abbrev Đ {x : ℝ} (h : 1 ≤ x) := Real.log_nonneg h
abbrev đ {x y : ℝ} (h1 : 0 < x) (h2 : x ≤ y) := Real.log_le_log h1 h2
abbrev Ē (x : ℝ) := Real.norm_eq_abs x
abbrev ē {E : Type*} [SeminormedRing E] [NormMulClass E] (a b : E) := norm_mul a b
abbrev Ĕ {E : Type*} [SeminormedAddCommGroup E] (a : E) := norm_nonneg a
abbrev ĕ {α : Type*} [MulZeroClass α] [PartialOrder α] [PosMulMono α] {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) := mul_nonneg ha hb
abbrev Ė (n : ℕ) [NeZero n] := NeZero.pos n
abbrev ė {G : Type*} [DivisionMonoid G] (a b : G) := div_eq_mul_inv a b
abbrev Ę {a : ℝ} (h : 0 ≤ a) := abs_of_nonneg h
abbrev ę := Finset.range
abbrev Ě := @Finset.Icc ℕ _
abbrev ě {x : ℝ} (hx : 0 < x) (y : ℂ) := Complex.norm_cpow_eq_rpow_re_of_pos hx y
abbrev Ĝ {α : Type*} {f : Filter α} {p : α → Prop} (h : ∀ x, p x) := Filter.Eventually.of_forall (f := f) h
abbrev Ğ (n : ℕ) := Complex.ofReal_natCast n
abbrev ğ : Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
abbrev Ġ {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) := mul_le_mul h1 h2 hc hb
abbrev Ĥ {a : ℝ} (h : a ≠ 0) : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
abbrev ĥ {f g : ArithmeticFunction ℂ} {s : ℂ} (hf : LSeriesSummable (f ·) s) (hg : LSeriesSummable (g ·) s) := ArithmeticFunction.LSeriesSummable_mul hf hg
abbrev Ħ {N M : ℕ} (h : N ∣ M) := DirichletCharacter.changeLevel (R := ℂ) h
abbrev Ĩ := ArithmeticFunction
abbrev ĩ {E : Type*} [SeminormedAddCommGroup E] (a b : E) := norm_add_le a b
abbrev Ī {E : Type*} [SeminormedAddCommGroup E] (a b : E) := norm_sub_le a b
abbrev ī {E : Type*} [NormedDivisionRing E] (a b : E) := norm_div a b
abbrev Ĭ (r : ℝ) := Complex.norm_real r
abbrev ĭ {a : ℝ} (h : 1 ≤ a) : 0 < a := zero_lt_one.trans_le h
abbrev Į {a : ℝ} (h : 1 ≤ a) : 0 ≤ a := zero_le_one.trans h
abbrev į {a b : ℝ} (h1 : 0 ≤ a) (h2 : b ≤ 1) := mul_le_of_le_one_left h1 h2
abbrev İ {a b : ℝ} (h1 : 0 ≤ a) (h2 : b ≤ 1) := mul_le_of_le_one_right h1 h2
abbrev ı {a b : ℝ} (h1 : 0 < a) (h2 : a ≤ b) := one_div_le_one_div_of_le h1 h2
abbrev Ĳ {a b c : ℝ} (h1 : a < b) (h2 : b ≤ c) := lt_of_lt_of_le h1 h2
abbrev ĳ (a : ℝ) := Filter.eventually_ge_atTop a
abbrev ĵ {N : ℕ} (χ : Ā N) (a : ℤ) := DirichletCharacter.apply_eq_zero_iff χ a
abbrev Ķ {a b c : ℝ} (h1 : a ≤ b) (h2 : 0 ≤ c) := div_le_div_of_nonneg_right h1 h2
abbrev ķ {a b c : ℝ} (h1 : 0 ≤ a) (h2 : a ≤ b) (h3 : 0 ≤ c) := Real.rpow_le_rpow h1 h2 h3
abbrev ĸ {a : ℝ} (h : 0 < a) := abs_of_pos h
abbrev Ĺ {a : ℝ} (h : 1 < a) := Real.log_pos h
abbrev ĺ {a b : ℝ} (h1 : a ≠ 0) (h2 : b ≠ 0) := Real.log_mul h1 h2
abbrev Ļ := @Finset.sum_le_sum


section
open Complex Filter LSeries Metric Set Topology
namespace H
variable (t : ℝ)
lemma ń0 {s : ℂ} (ϊ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : 1/4 < s.re := by
  have h := Complex.abs_re_le_norm (s-(2+I*t))
  rw [mem_ball, dist_eq_norm] at ϊ
  norm_num [sub_re, add_re, mul_re] at h
  linarith [neg_abs_le (s.re-2)]
lemma ł9 {s : ℂ} (ϊ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : ‖s‖ ≤ (4+|t|) := by
  rw [mem_ball, dist_eq_norm] at ϊ
  have h := norm_sub_norm_le s (2+I*t)
  have h' := ĩ (2:ℂ) (I*t)
  simp at h'
  linarith
def ņ {N : ℕ} [Ć N]
    (χ : Ā N) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : ZMod N, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)

lemma ï {N : ℕ} [Ć N]
    (χ : Ā N) (ϊ : χ ≠ 1) (k : ℕ) (s : ℂ) :
    ņ χ k s =
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) := by
  rw [ņ]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [χ.sum_eq_zero_of_ne_one ϊ, zero_mul, sub_zero]
lemma þ {N : ℕ} [Ć N]
    (χ : Ā N) (ϋ : χ ≠ 1) (k : ℕ) :
    DifferentiableOn ℂ (ņ χ k) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  have ώ : N ≠ 1 := by
    intro h
    subst N
    exact ϋ (Subsingleton.elim _ _)
  rw [show ņ χ k = λ s ↦
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) by
    funext s
    exact ï χ ϋ k s]
  intro s ϐ
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro j ϑ
  by_cases ϊ : j = 0
  · subst j
    rw [χ.map_zero' ώ]
    simp
  · have ύ : ((k * N + j.val : ℕ) : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by
        have Ϗ : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr ϊ
        omega)
    have ό : ((((k + 1) * N : ℕ) : ℂ)) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (NeZero.ne N))
    exact (((differentiableAt_id.neg).const_cpow (Or.inl ύ)).sub
      ((differentiableAt_id.neg).const_cpow (Or.inl ό))).const_mul (χ j)
lemma ļ3 {s : ℂ} {x y : ℝ} (ϑ : 1 ≤ x) (Ϗ : x ≤ y)
    (ń0 : (1 / 4 : ℝ) ≤ s.re) (ϓ : ‖s‖ ≤ (4+|t|)) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤
      (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by
  have ϒ : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    subst s
    norm_num at ń0
  have ύ (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivWithinAt (λ u : ℝ ↦ (u : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s - 1)) (Icc x y) t := by
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (Ĳ zero_lt_one (ϑ.trans ht.1)))
      ϒ).hasDerivWithinAt
  have ώ (u : ℝ) (ht : u ∈ Icc x y) :
      ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ (4+|t|) * x ^ (-5 / 4 : ℝ) := by
    have ό : 0 < u := Ĳ zero_lt_one (ϑ.trans ht.1)
    have ϋ : u ^ (-s.re - 1) ≤ u ^ (-5 / 4 : ℝ) := by
      apply Č
      · exact ϑ.trans ht.1
      · linarith
    have ϊ : u ^ (-5 / 4 : ℝ) ≤ x ^ (-5 / 4 : ℝ) := by
      exact č (Ĳ zero_lt_one ϑ) ht.1 (by norm_num)
    rw [ē, norm_neg, ě ό]
    exact Ġ ϓ (ϋ.trans ϊ) (Ď ό.le _) (by positivity)
  have ϐ := (convex_Icc x y : Convex ℝ (Icc x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    ύ ώ (left_mem_Icc.mpr Ϗ) (right_mem_Icc.mpr Ϗ)
  rw [norm_sub_rev, Ē, Ę (sub_nonneg.mpr Ϗ)] at ϐ
  calc
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖
        ≤ ((4+|t|) * x ^ (-5 / 4 : ℝ)) * (y - x) := ϐ
    _ = (4+|t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by ring
def ś (N k : ℕ) : ℝ :=
  (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)

lemma ż {N : ℕ} [Ć N]
    (χ : Ā N) (ϗ : χ ≠ 1) (k : ℕ) {s : ℂ}
    (Ϙ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) :
    ‖ņ χ k s‖ ≤ ś t N k := by
  have ϙ : N ≠ 1 := by
    intro h
    subst N
    exact ϗ (Subsingleton.elim _ _)
  rw [ï χ ϗ]
  calc
    ‖∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ j : ZMod N, ‖χ j *
          (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : ZMod N,
        (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
      apply Ļ
      intro j Ϝ
      by_cases ϕ : j = 0
      · subst j
        rw [χ.map_zero' ϙ]
        simp only [zero_mul, norm_zero]
        positivity
      · have Ϛ : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr ϕ
        have ϋ : 1 ≤ k * N + j.val := by omega
        have ϊ : k * N + j.val ≤ (k + 1) * N := by
          have ϒ := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have ό : (k + 1) * N - (k * N + j.val) ≤ N := by
          have ϒ := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have ύ : k + 1 ≤ k * N + j.val := by
          have ϖ := Ė N
          have ϛ : k ≤ k * N := by
            simpa using Nat.mul_le_mul_left k ϖ
          omega
        have ώ : (1 : ℝ) ≤ (k * N + j.val : ℕ) := by exact_mod_cast ϋ
        have ϓ : ((k * N + j.val : ℕ) : ℝ) ≤ ((k + 1) * N : ℕ) := by
          exact_mod_cast ϊ
        have ϑ : (((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ) ≤ N := by
          rw [← Nat.cast_sub ϊ]
          exact_mod_cast ό
        have ϔ : (((k + 1 : ℕ) : ℝ)) ≤ (k * N + j.val : ℕ) := by
          exact_mod_cast ύ
        have ϐ : ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
          exact č (by positivity) ϔ (by norm_num)
        have Ϗ := ļ3 t ώ ϓ
          (le_of_lt (ń0 t Ϙ))
          (ł9 t Ϙ)
        rw [ē]
        calc
          ‖χ j‖ * ‖((k * N + j.val : ℕ) : ℂ) ^ (-s) -
              (((k + 1) * N : ℕ) : ℂ) ^ (-s)‖
              ≤ ‖χ j‖ * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) :=
            ă Ϗ (Ĕ _)
          _ ≤ 1 * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) := by
            gcongr
            exact χ.norm_le_one j
          _ = (4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by ring
          _ ≤ (4+|t|) * (N : ℝ) *
                ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact Ą
              (ă ϑ (by positivity)) (Ď (by positivity) _)
          _ ≤ (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
            exact ă ϐ (by positivity)
    _ = ś t N k := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [ś]
      ring
def ō {N : ℕ} [Ć N]
    (χ : Ā N) (s : ℂ) : ℂ :=
  ∑' k : ℕ, ņ χ k s

lemma Ŭ (N : ℕ) :
    Summable (ś t N) := by
  have ϋ : Summable (λ n : ℕ ↦ (n : ℝ) ^ (-5 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have ϊ := (summable_nat_add_iff 1).mpr ϋ
  change Summable (λ k : ℕ ↦
    (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ))
  exact ϊ.mul_left ((4+|t|) * (N : ℝ) ^ 2)
lemma ä {N : ℕ} [Ć N]
    (χ : Ā N) (ϊ : χ ≠ 1) :
    DifferentiableOn ℂ (ō χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
  change DifferentiableOn ℂ (λ s ↦ ∑' k : ℕ, ņ χ k s)
    (ball (2+I*t : ℂ) (7/4 : ℝ))
  exact Complex.differentiableOn_tsum_of_summable_norm
    (Ŭ t N)
    (λ k ↦ þ t χ ϊ k)
    (by exact Metric.isOpen_ball)
    (λ k s hs ↦ ż t χ ϊ k hs)
lemma Ť {N : ℕ} [Ć N]
    (χ : Ā N) (ϕ : N ≠ 1) {s : ℂ} (ϓ : 1 < s.re) :
    χ.LFunction s = ō χ s ∧ Summable (λ k ↦ ņ χ k s) := by
  have ϊ : (λ n : ℕ ↦ χ n) 0 = 0 := by
    simpa using χ.map_zero' ϕ
  have ό : Summable (λ n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) := by
    rw [← funext (LSeries.term_def₀ ϊ s)]
    exact DirichletCharacter.LSeriesSummable_of_one_lt_re χ ϓ
  have ϋ (j : ZMod N) (k : ℕ) :
      χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) =
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
    have Ϗ : ((j.val + N * k : ℕ) : ZMod N) = j := by
      simp [Nat.cast_add, Nat.cast_mul]
    rw [Ϗ]
    congr 2
    simp only [Nat.add_comm, Nat.mul_comm]
  have ύ (j : ZMod N) :
      Summable (λ k : ℕ ↦ χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)) := by
    have ϐ : Function.Injective (λ k : ℕ ↦ j.val + N * k) := by
      intro a b ϑ
      exact Nat.mul_left_cancel (Ė N) (Nat.add_left_cancel ϑ)
    have h := ό.comp_injective ϐ
    exact h.congr (ϋ j)
  have ώ := Summable.tsum_finsetSum (s := Finset.univ)
    (λ j _hj ↦ ύ j)
  refine ⟨?_, ?_⟩
  · exact calc
    χ.LFunction s = LSeries (χ ·) s := Ċ χ ϓ
    _ = ∑' n : ℕ, χ n * (n : ℂ) ^ (-s) := by
      rw [LSeries_def₀ ϊ]
      congr 1
      funext n
      rw [Complex.cpow_neg, ė]
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) :=
      Nat.sumByResidueClasses ό N
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      apply Finset.sum_congr rfl
      intro j ϔ
      exact tsum_congr (ϋ j)
    _ = ∑' k : ℕ, ∑ j : ZMod N,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      simpa only [Finset.mem_univ, ↓reduceIte] using ώ.symm
    _ = ō χ s := rfl

  · classical
    have ϒ (S : Finset (ZMod N)) : Summable (λ k : ℕ ↦ ∑ j ∈ S, χ j * ((k*N+j.val:ℕ):ℂ)^(-s)) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S ϔ ih => simpa [Finset.sum_insert ϔ] using (ύ j).add ih
    exact ϒ _
lemma Ç {N : ℕ} [Ć N]
    (χ : Ā N) (ϊ : χ ≠ 1) {s : ℂ}
    (ό : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) : χ.LFunction s = ō χ s := by
  have ώ : AnalyticOnNhd ℂ (χ.LFunction) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (ĉ ϊ).differentiableOn.analyticOnNhd
      Metric.isOpen_ball
  have Ϗ : AnalyticOnNhd ℂ (ō χ) (ball (2+I*t : ℂ) (7/4 : ℝ)) :=
    (ä t χ ϊ).analyticOnNhd Metric.isOpen_ball
  have ϐ : (2+I*t : ℂ) ∈ (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
    rw [mem_ball]
    norm_num
  have heq : χ.LFunction =ᶠ[𝓝 (2+I*t : ℂ)] ō χ := by
    have ύ : {z : ℂ | 1 < z.re} ∈ 𝓝 (2+I*t : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num [mul_re])
    filter_upwards [ύ] with z ϋ
    exact (Ť χ (by rintro rfl; exact ϊ (Subsingleton.elim _ _)) ϋ).1
  exact ώ.eqOn_of_preconnected_of_eventuallyEq Ϗ
    (convex_ball (2+I*t : ℂ) (7 / 4 : ℝ)).isPreconnected ϐ heq ό
lemma ô (N : ℕ) [Ć N] :
    ∑ j : ZMod N, ((j.val : ℝ)⁻¹) ≤ 2 * (harmonic N : ℝ) := by
  calc
    ∑ j : ZMod N, ((j.val : ℝ)⁻¹) = ∑ i : Fin N, ((i.val : ℝ)⁻¹) := by
      symm
      apply Fintype.sum_equiv (ZMod.finEquiv N).toEquiv
      intro i
      change ((i.val : ℝ)⁻¹) = ((((ZMod.finEquiv N) i).val : ℝ)⁻¹)
      congr 2
      obtain _ | n := N
      · exact (NeZero.ne 0 rfl).elim
      · rfl
    _ ≤ ∑ i : Fin N, 2 * ((((i.val + 1 : ℕ) : ℝ))⁻¹) := by
      apply Ļ
      intro i Ϗ
      by_cases ύ : i.val = 0
      · simp [ύ]
      · have ϋ : (0 : ℝ) < i.val := by exact_mod_cast Nat.pos_of_ne_zero ύ
        have ϊ : (0 : ℝ) < i.val + 1 := by positivity
        rw [← one_div, ← ė]
        norm_num only [Nat.cast_add, Nat.cast_one]
        rw [div_le_div_iff₀ ϋ ϊ]
        norm_num
        have ό : i.val + 1 ≤ 2 * i.val := by omega
        exact_mod_cast ό
    _ = 2 * (harmonic N : ℝ) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_fin_eq_sum_range, harmonic, Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro x ώ
      simp [Finset.mem_range.mp ώ]
lemma ł3 {s : ℂ} {x U : ℝ} (ύ : 1 ≤ x) (ϋ : x ≤ U)
    (h : (1-s.re)*Ă U ≤ 1) : ‖(x:ℂ)^(-s)‖ ≤ Real.exp 1 / x := by
  have ϊ : 0 < x := by linarith
  rw [ě ϊ, neg_re, le_div_iff₀ ϊ]
  nth_rw 2 [← Real.rpow_one x]
  rw [← ď ϊ]
  rw [Real.rpow_def_of_pos ϊ, Real.exp_le_exp]
  by_cases ό : 0 ≤ 1-s.re
  · nlinarith [ă (đ ϊ ϋ) ό]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ό) (Đ ύ)]
lemma first {N : ℕ} [Ć N] (χ : Ā N) (ϊ : N ≠ 1)
    {s : ℂ} {U : ℝ} (ύ : (N:ℝ) ≤ U) (h : (1-s.re)*Ă U ≤ 1) :
    ‖ņ χ 0 s‖ ≤ Real.exp 1 * (2*(1+Ă N)) := by
  simp only [ņ, zero_mul, zero_add]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j : ZMod N, Real.exp 1 * (j.val : ℝ)⁻¹ := by
      apply Ļ; intro j _
      by_cases ό : j = 0
      · subst j; simp [χ.map_zero' ϊ]
      have ϋ : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero j).mpr ό)
      rw [ē]
      apply (į (Ĕ _) (χ.norm_le_one j)).trans
      simpa only [ofReal_natCast, ė] using ł3 (s:=s) (x:=(j.val:ℝ)) (by exact_mod_cast ϋ)
        ((show (j.val:ℝ) ≤ N by exact_mod_cast j.val_lt.le).trans ύ) h
    _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact (ô N).trans (by gcongr; exact harmonic_le_one_add_log N)
lemma ł4 {N : ℕ} [Ć N] (χ : Ā N)
    (k : ℕ) {s : ℂ} {U : ℝ} (ύ : ((k+2:ℕ):ℝ)*N ≤ U) (h : (1-s.re)*Ă U ≤ 1) :
    ‖ņ χ (k+1) s‖ ≤ Real.exp 1 / (k+1) := by
  have ϋ : 0 < ((k+1)*N) := Nat.mul_pos (by omega) (Ė N)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : ZMod N, Real.exp 1 / (((k+1)*N:ℕ):ℝ) := by
      apply Ļ; intro j _
      let n := (k+1)*N+j.val
      have ό : 1 ≤ n := by dsimp [n]; omega
      have ϊ : n ≤ (k+2)*N := by
        dsimp [n]
        have ώ := j.val_lt
        nlinarith
      rw [ē]; apply (į (Ĕ _) (χ.norm_le_one j)).trans
      change ‖(n:ℂ)^(-s)‖ ≤ _
      rw [← Ğ n]
      apply (ł3 (s:=s) (x:=(n:ℝ)) (by exact_mod_cast ό) ((show (n:ℝ) ≤ ((k+2:ℕ):ℝ)*N by exact_mod_cast ϊ).trans ύ) h).trans
      gcongr; first | exact_mod_cast ϋ | exact_mod_cast Nat.le_add_right ((k+1)*N) j.val
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [NeZero.ne N]
def Ľ9 : ℝ := ∑' i : ℕ, ((i+1:ℕ):ℝ)^(-9/8:ℝ)
lemma Ł3 : Summable (λ i : ℕ ↦ ((i+1:ℕ):ℝ)^(-9/8:ℝ)) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))

lemma Ł4 {N : ℕ} [Ć N] (χ : Ā N) (ϋ : χ ≠ 1)
    {s : ℂ} (ό : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (K : ℕ) {U : ℝ} (Ϗ : ((K+2:ℕ):ℝ)*N ≤ U)
    (h : (1-s.re)*Ă U ≤ 1) (ϕ : ((4+|t|)*(N:ℝ)^2)^8 ≤ K) :
    ‖χ.LFunction s‖ ≤ Real.exp 1 * (2*(1+Ă N) + (1+Ă K)) + Ľ9 := by
  let f := λ i ↦ ‖ņ χ i s‖
  have ύ : Summable f := (Ŭ t N).of_nonneg_of_le
    (λ _ ↦ Ĕ _) (λ i ↦ ż t χ ϋ i ό)
  rw [Ç t χ ϋ ό, ō]
  apply (norm_tsum_le_tsum_norm ύ).trans
  change ∑' i, f i ≤ _
  rw [← ύ.sum_add_tsum_nat_add (K+1), Finset.sum_range_succ' f K]
  have ϊ := first χ (by rintro rfl; exact ϋ (Subsingleton.elim _ _)) (show (N:ℝ) ≤ U by apply le_trans _ Ϗ; push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) K, Nat.cast_nonneg (α:=ℝ) N, ĕ (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) N)]) h
  have ϐ : ∑ i ∈ ę K, f (i+1) ≤ Real.exp 1 * (1+Ă K) := by
    calc
      _ ≤ ∑ i ∈ ę K, Real.exp 1 * (((i+1:ℕ):ℝ)⁻¹) := by
        apply Ļ; intro i ϓ
        simpa only [ė, Nat.cast_add, Nat.cast_one] using ł4 χ i (s:=s) (U:=U) (by apply le_trans _ Ϗ; gcongr; exact (Finset.mem_range.mp ϓ).le) h
      _ = Real.exp 1 * (harmonic K : ℝ) := by simp [harmonic, Finset.mul_sum]
      _ ≤ _ := by gcongr; exact harmonic_le_one_add_log K
  have ώ : (∑' i : ℕ, f (i+(K+1))) ≤ Ľ9 := by
    apply Summable.tsum_le_tsum _ ((summable_nat_add_iff _).mpr ύ) Ł3
    intro i
    let y : ℝ := ((i+(K+1)+1:ℕ):ℝ)
    have ϑ : 0 < y := by dsimp [y]; positivity
    have ϒ : (K:ℝ) ≤ y := by dsimp [y]; exact_mod_cast (by omega : K ≤ i+(K+1)+1)
    have ϖ : (4+|t|)*(N:ℝ)^2 ≤ y^(1/8:ℝ) := by
      have ϔ := ķ (show 0 ≤ ((4+|t|)*(N:ℝ)^2)^8 by positivity) (ϕ.trans ϒ) (by norm_num : 0 ≤ (1/8:ℝ))
      rwa [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity), show (↑(8:ℕ):ℝ)*(1/8)=1 by norm_num, Real.rpow_one] at ϔ
    apply (ż t χ ϋ _ ό).trans
    change (4+|t|)*(N:ℝ)^2*y^(-5/4:ℝ) ≤ _
    calc
      _ ≤ y^(1/8:ℝ)*y^(-5/4:ℝ) := by gcongr
      _ = y^(-9/8:ℝ) := by rw [← ď ϑ]; norm_num
      _ ≤ _ := č (by positivity) (by dsimp [y]; exact_mod_cast (by omega : i+1 ≤ i+(K+1)+1)) (by norm_num)
  change f 0 ≤ _ at ϊ
  linarith
def Q (N : ℕ) (t : ℝ) := 2+(N:ℝ)*(2+|t|)
def C := 30*Real.exp 1 + |Ľ9|
lemma Ł2 {N : ℕ} [Ć N] : 4+|t| ≤ Q N t := by
  have ϊ : (1:ℝ) ≤ N := by exact_mod_cast Ė N
  unfold Q; nlinarith [Ą ϊ (show 0 ≤ 2+|t| by positivity)]
lemma ŀ0 {N : ℕ} [Ć N] : 1 ≤ Ă (Q N t) := by
  rw [← Real.exp_le_exp, Real.exp_log (by linarith [Ł2 (N:=N) t, abs_nonneg t])]
  linarith [Real.exp_one_lt_d9, Ł2 (N:=N) t, abs_nonneg t]

lemma ŀ1 {N : ℕ} [Ć N] (χ : Ā N) (ϓ : χ ≠ 1)
    {s : ℂ} (ϐ : dist s (1+I*t) ≤ 1/(26*Ă (Q N t))) :
    ‖χ.LFunction s‖ ≤ C*Ă (Q N t) := by
  let A := Q N t
  have Ϙ : 4 ≤ A := by linarith [Ł2 (N:=N) t, abs_nonneg t]
  have ό : 1 ≤ Ă A := ŀ0 t
  have ϕ : (N:ℝ) ≤ A := by dsimp [A,Q]; nlinarith [ĕ (Nat.cast_nonneg (α:=ℝ) N) (abs_nonneg t)]
  let K := ⌈A^24⌉₊
  have ϑ : A^24 ≤ (K:ℝ) := Nat.le_ceil _
  have hk' : (K:ℝ) < A^24 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ϗ : (K:ℝ)+2 ≤ A^25 := by
    rw [pow_succ]; nlinarith [show (1:ℝ) ≤ A^24 by exact one_le_pow₀ (by linarith) ]
  have ώ : (0:ℝ) < K := Ĳ (by positivity) ϑ
  have ϊ := đ ώ (show (K:ℝ) ≤ A^25 by linarith)
  rw [Real.log_pow] at ϊ
  have ύ := đ (show (0:ℝ) < N by exact_mod_cast Ė N) ϕ
  change dist s _ ≤ 1/(26*Ă A) at ϐ
  have Ϗ := (le_div_iff₀ (by positivity : 0 < 26*Ă A)).mp ϐ
  have ϔ : dist s (1+I*t) ≤ 1/26 := by nlinarith [ă ό (dist_nonneg (x:=s) (y:=1+I*t))]
  have ϖ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ)) := by
    have H := dist_triangle s (1+I*t) (2+I*t)
    rw [dist_add_right] at H; norm_num [dist_eq_norm] at H ϔ ⊢; linarith
  apply (Ł4 t χ ϓ ϖ K (U:=A^26) (by
    push_cast; rw [pow_succ A 25]; gcongr) (by
    dsimp [Ă]; rw [Real.log_pow]; have ϒ := abs_re_le_norm (s-(1+I*t))
    norm_num [sub_re, add_re, mul_re] at ϒ
    rw [dist_eq_norm] at Ϗ
    norm_num only [Nat.cast_ofNat]
    apply le_trans _ Ϗ
    apply Ą _ (by positivity)
    linarith [neg_le_abs (s.re-1)]) (by
    apply le_trans _ ϑ
    calc
      _ ≤ (A*A^2)^8 := by gcongr; exact Ł2 t
      _ = _ := by ring)).trans
  change _ ≤ C*Ă A
  norm_num only [Nat.cast_ofNat] at ϊ
  unfold C; have ϋ := Real.exp_pos 1
  nlinarith [ă ύ ϋ.le, ă ϊ ϋ.le,
    ă ό (abs_nonneg Ľ9), le_abs_self Ľ9,
    ă ό ϋ.le]
lemma Ł6 {N : ℕ} [Ć N] (χ : Ā N) (ϋ : χ ≠ 1)
    {s : ℂ} (ώ : dist s (1+I*t) ≤ 1/(52*Ă (Q N t))) :
    ‖deriv χ.LFunction s‖ ≤ 52*C*(Ă (Q N t))^2 := by
  have h := ŀ0 (N:=N) t
  let R := 1/(52*Ă (Q N t))
  have ό : 0 < R := by dsimp [R]; positivity
  have H := norm_deriv_le_of_forall_mem_sphere_norm_le (f:=χ.LFunction) (c:=s) ό
    (ĉ ϋ).diffContOnCl (C:=C*Ă (Q N t)) (by
      intro z ϊ; apply ŀ1 t χ ϋ
      apply (dist_triangle z s _).trans
      rw [mem_sphere_iff_norm] at ϊ
      rw [dist_eq_norm z s, ϊ]; change R+_ ≤ _
      have ύ : R+R = 1/(26*Ă (Q N t)) := by dsimp [R]; ring
      rw [← ύ]; gcongr)
  apply H.trans_eq; dsimp [R]; rw [div_div_eq_mul_div, div_one]; ring
def ŀ3 {N : ℕ} (χ : Ā N) [Ć N] : ℂ :=
  (∑ j : ZMod N, χ j) / N
lemma Ł9 {N : ℕ} [Ć N] (χ : Ā N) : ‖ŀ3 χ‖ ≤ 1 := by
  have ϊ : (0:ℝ) < N := by exact_mod_cast Ė N
  rw [ŀ3, ī, Complex.norm_natCast, div_le_iff₀ ϊ, one_mul]
  apply (norm_sum_le _ _).trans
  simpa using Ļ (s:=Finset.univ) (λ (j : ZMod N) _ ↦ χ.norm_le_one j)
def Ŀ6 (N k : ℕ) (s : ℂ) : ℂ :=
  (((k*N:ℕ):ℂ)^(-s+1))/(-s+1)
lemma Ń3 {N k : ℕ} (ϊ : 0 < k*N) {s : ℂ} (ϋ : 1 < s.re) :
    ‖Ŀ6 N k s‖ ≤ 1/‖-s+1‖ := by
  rw [Ŀ6,ī]; gcongr
  rw [← ofReal_natCast, ě (by exact_mod_cast ϊ)]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ϊ); simp; linarith
lemma ł6 {N : ℕ} [Ć N] (χ : Ā N)
    {s : ℂ} (Ϗ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (ϔ : 1 < s.re) {k : ℕ} (ϒ : 1 ≤ k) :
    ‖ņ χ k s - ŀ3 χ * (Ŀ6 N (k+1) s - Ŀ6 N k s)‖ ≤
    2*(4+|t|)*(N:ℝ)^2*(k:ℝ)^(-5/4:ℝ) := by
  let a : ℝ := (k*N:ℕ)
  let b : ℝ := ((k+1)*N:ℕ)
  let F := λ x : ℝ ↦ (x:ℂ)^(-s)
  have ϋ : (k:ℝ) ≤ a := by dsimp [a]; exact_mod_cast (Nat.le_mul_of_pos_right k (Ė N))
  have ύ : (1:ℝ) ≤ k := by exact_mod_cast ϒ
  have ώ : b-a=N := by dsimp [a,b]; push_cast; ring
  have ϐ : (0:ℝ) < N := by exact_mod_cast Ė N
  have hab' : a ≤ b := by linarith
  have var (x : ℝ) (ϊ : x ∈ Icc a b) : ‖F x - F b‖ ≤ (4+|t|)*N*(k:ℝ)^(-5/4:ℝ) := by
    apply (ļ3 t (ύ.trans (ϋ.trans ϊ.1)) ϊ.2 (ń0 t Ϗ).le (ł9 t Ϗ)).trans
    apply Ġ (ă (by linarith [ϊ.1]) (by positivity))
      (č (by positivity) (ϋ.trans ϊ.1) (by norm_num)) (Ď (by linarith [ϊ.1]) _) (by positivity)
  let S := ∑ j : ZMod N, χ j
  have H1 : ‖ņ χ k s-S*F b‖ ≤ N*((4+|t|)*N*(k:ℝ)^(-5/4:ℝ)) := by
    unfold ņ; dsimp only [S]; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j : ZMod N, (4+|t|)*N*(k:ℝ)^(-5/4:ℝ) := by
        apply Ļ; intro j _; rw [← mul_sub,ē]
        apply (į (Ĕ _) (χ.norm_le_one j)).trans
        simpa only [F,ofReal_natCast] using var ((k*N+j.val:ℕ):ℝ) (by
          change _ ≤ _ ∧ _ ≤ _; dsimp [a,b]; exact_mod_cast (show k*N ≤ k*N+j.val ∧ k*N+j.val ≤ (k+1)*N by have := j.val_lt; constructor <;> nlinarith))
      _ = _ := by simp
  have intF : IntervalIntegrable F MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro x ϊ; apply (hasDerivAt_ofReal_cpow_const (x:=x) _ _).continuousAt.continuousWithinAt
    · rw [uIcc_of_le hab'] at ϊ; linarith [ϊ.1]
    · intro H; have H' := congrArg Complex.re H; simp at H'; linarith
  have H2 := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (f:=λ x ↦ F b - F x) (C:=(4+|t|)*N*(k:ℝ)^(-5/4:ℝ)) (by
    intro x ϊ; rw [uIoc_of_le hab'] at ϊ; rw [norm_sub_rev]; exact var _ ⟨ϊ.1.le,ϊ.2⟩)
  rw [intervalIntegral.integral_sub intervalIntegrable_const intF, intervalIntegral.integral_const, ώ,ĸ ϐ] at H2
  have ϓ : (∫ x in a..b, F x) = Ŀ6 N (k+1) s - Ŀ6 N k s := by
    dsimp only [F]; rw [integral_cpow (Or.inr ⟨by intro H; have ό := congrArg Complex.re H; simp at ό; linarith, by rw [uIcc_of_le hab']; intro ό; linarith [ό.1]⟩),sub_div]; simp [Ŀ6,a,b]
  rw [ϓ, Complex.real_smul] at H2
  have he' : ŀ3 χ*(N:ℂ)=S := by dsimp [ŀ3,S]; field_simp [NeZero.ne N]
  calc
    _ = ‖(ņ χ k s-S*F b)+ŀ3 χ*((N:ℂ)*F b-(Ŀ6 N (k+1) s-Ŀ6 N k s))‖ := by congr 1; rw [← he']; ring
    _ ≤ _ := by apply (ĩ _ _).trans; rw [ē]; have ϑ := Ł9 χ; push_cast at H2; nlinarith [į (Ĕ ((N:ℂ)*F b-(Ŀ6 N (k+1) s-Ŀ6 N k s))) ϑ]
lemma Ł1 {N : ℕ} [Ć N] (χ : Ā N)
    {s : ℂ} (ώ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (ϊ : 1 < s.re) (K m : ℕ) (ϑ : ((4+|t|)*(N:ℝ)^2)^8 ≤ K) :
    ‖∑ i ∈ ę m, ņ χ (K+1+i) s‖ ≤ 2*Ľ9+2/‖-s+1‖ := by
  let p := λ i ↦ Ŀ6 N (K+1+i) s
  let f := λ i ↦ ņ χ (K+1+i) s
  let e := λ i ↦ f i-ŀ3 χ*(p (i+1)-p i)
  have err (i : ℕ) : ‖e i‖ ≤ 2*((i+1:ℕ):ℝ)^(-9/8:ℝ) := by
    let y : ℝ := ((K+1+i:ℕ):ℝ)
    have ό : 0 < y := by dsimp [y]; positivity
    have ύ : (K:ℝ) ≤ y := by dsimp [y]; exact_mod_cast (by omega : K ≤ K+1+i)
    have ϒ : (4+|t|)*(N:ℝ)^2 ≤ y^(1/8:ℝ) := by
      have Ϗ := ķ (show 0 ≤ ((4+|t|)*(N:ℝ)^2)^8 by positivity) (ϑ.trans ύ) (by norm_num : 0 ≤ (1/8:ℝ))
      rwa [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity), show (↑(8:ℕ):ℝ)*(1/8)=1 by norm_num, Real.rpow_one] at Ϗ
    apply (ł6 t χ ώ ϊ (k:=K+1+i) (by omega)).trans
    change 2*(4+|t|)*(N:ℝ)^2*y^(-5/4:ℝ) ≤ _
    calc
      _ = 2*(((4+|t|)*(N:ℝ)^2)*y^(-5/4:ℝ)) := by ring
      _ ≤ 2*(y^(1/8:ℝ)*y^(-5/4:ℝ)) := by gcongr
      _ = 2*y^(-9/8:ℝ) := by rw [← ď ό]; norm_num
      _ ≤ _ := ă (č (by positivity) (by dsimp [y]; exact_mod_cast (by omega : i+1 ≤ K+1+i)) (by norm_num)) (by norm_num)
  have ϐ : ‖∑ i ∈ ę m, e i‖ ≤ 2*Ľ9 := by
    apply (norm_sum_le _ _).trans; apply (Ļ (λ i _ ↦ err i)).trans
    rw [← Finset.mul_sum]; gcongr; exact Ł3.sum_le_tsum _ (by intros; positivity)
  have ϋ (i : ℕ) : ‖p i‖ ≤ 1/‖-s+1‖ := Ń3 (Nat.mul_pos (by omega) (Ė N)) ϊ
  have H : ‖ŀ3 χ*(p m-p 0)‖ ≤ 2/‖-s+1‖ := by
    rw [ē]; apply (į (Ĕ _) (Ł9 χ)).trans
    apply (Ī _ _).trans
    apply (add_le_add (ϋ m) (ϋ 0)).trans_eq; ring
  have eqn : ∑ i ∈ ę m, e i = ∑ i ∈ ę m, f i-ŀ3 χ*(p m-p 0) := by
    dsimp only [e]; rw [Finset.sum_sub_distrib,← Finset.mul_sum, Finset.sum_range_sub]
  change ‖∑ i ∈ ę m, f i‖ ≤ _
  rw [← sub_add_cancel (∑ i ∈ ę m, f i) (ŀ3 χ*(p m-p 0)), ← eqn]
  exact (ĩ _ _).trans (add_le_add ϐ H)
lemma Ł5 {N : ℕ} [Ć N] (χ : Ā N) (ώ : N ≠ 1)
    {s : ℂ} (ϗ : s ∈ (ball (2+I*t : ℂ) (7/4 : ℝ))) (ϑ : 1 < s.re) :
    ‖χ.LFunction s‖ ≤ 2*C*Ă (Q N t) + 2/‖-s+1‖ := by
  let A := Q N t
  have ϝ : 4 ≤ A := by linarith [Ł2 (N:=N) t, abs_nonneg t]
  have ϔ : 1 ≤ Ă A := ŀ0 t
  have ϙ : (N:ℝ) ≤ A := by dsimp [A,Q]; nlinarith [ĕ (Nat.cast_nonneg (α:=ℝ) N) (abs_nonneg t)]
  let K := ⌈A^24⌉₊
  have ϒ : A^24 ≤ (K:ℝ) := Nat.le_ceil _
  have hk' : (K:ℝ) < A^24 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ϛ : (K:ℝ)+2 ≤ A^25 := by
    rw [pow_succ]; nlinarith [show (1:ℝ) ≤ A^24 by exact one_le_pow₀ (by linarith) ]
  have ϐ : (0:ℝ) < K := Ĳ (by positivity) ϒ
  have ό := đ ϐ (show (K:ℝ) ≤ A^25 by linarith)
  rw [Real.log_pow] at ό
  have Ϗ := đ (show (0:ℝ) < N by exact_mod_cast Ė N) ϙ
  let U := A^26
  have ϕ : ((K+2:ℕ):ℝ)*N ≤ U := by dsimp [U]; push_cast; rw [pow_succ A 25]; gcongr
  have h : (1-s.re)*Ă U ≤ 1 := by
    apply le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Đ (one_le_pow₀ (by linarith)))) (by norm_num)
  let f := λ k ↦ ‖ņ χ k s‖
  have ϊ := first χ ώ (show (N:ℝ) ≤ U by apply le_trans _ ϕ; push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) K, Nat.cast_nonneg (α:=ℝ) N, ĕ (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) N)]) h
  have ϖ : ∑ i ∈ ę K, f (i+1) ≤ Real.exp 1 * (1+Ă K) := by
    calc
      _ ≤ ∑ i ∈ ę K, Real.exp 1 * (((i+1:ℕ):ℝ)⁻¹) := by
        apply Ļ; intro i Ϙ
        simpa only [ė, Nat.cast_add, Nat.cast_one] using ł4 χ i (s:=s) (U:=U) (by apply le_trans _ ϕ; gcongr; exact (Finset.mem_range.mp Ϙ).le) h
      _ = Real.exp 1 * (harmonic K : ℝ) := by simp [harmonic, Finset.mul_sum]
      _ ≤ _ := by gcongr; exact harmonic_le_one_add_log K
  have Ϛ : ((4+|t|)*(N:ℝ)^2)^8 ≤ K := by
    apply le_trans _ ϒ
    calc
      _ ≤ (A*A^2)^8 := by gcongr; exact Ł2 t
      _ = _ := by ring
  obtain ⟨ύ,ϓ⟩ := Ť χ ώ ϑ
  rw [ύ,ō,← ϓ.sum_add_tsum_nat_add (K+1)]
  apply (ĩ _ _).trans
  have ϋ := norm_sum_le (ę (K+1)) (λ i ↦ ņ χ i s)
  change _ ≤ ∑ i ∈ ę (K+1), f i at ϋ
  rw [Finset.sum_range_succ' f K] at ϋ; change f 0 ≤ _ at ϊ
  have H := ((summable_nat_add_iff (K+1)).mpr ϓ).tendsto_sum_tsum_nat.norm
  have Ϝ := le_of_tendsto H (Ĝ (λ m ↦ by simpa only [Nat.add_comm _ (K+1)] using Ł1 t χ ϗ ϑ K m Ϛ))
  change _ ≤ 2*C*Ă A + _
  have HC : Real.exp 1 * (2*(1+Ă N)+(1+Ă K)) + 2*Ľ9 ≤ 2*C*Ă A := by
    norm_num only [Nat.cast_ofNat] at ό
    unfold C; have ύ := Real.exp_pos 1
    nlinarith [ă Ϗ ύ.le, ă ό ύ.le,
      ă ϔ (abs_nonneg Ľ9), le_abs_self Ľ9,
      ă ϔ ύ.le]
  linarith
lemma Ń4 {N : ℕ} [Ć N] (χ : Ā N) (ώ : χ ≠ 1)
    {x : ℝ} (ϓ : 0 < x) (ϒ : x ≤ 1) (ϋ : t ≠ 0) :
    ‖(χ^2).LFunction (1+x+2*I*t)‖ ≤ 2*C*Ă (Q N (2*t)) + 1/|t| := by
  let s : ℂ := 1+x+2*I*t
  have ϑ : N ≠ 1 := by rintro rfl; exact ώ (Subsingleton.elim _ _)
  have ύ : 1 < s.re := by dsimp [s]; norm_num [add_re,mul_re,mul_im]; linarith
  have ό : s ∈ ball (2+I*(2*t:ℝ):ℂ) (7/4:ℝ) := by
    rw [mem_ball,dist_eq_norm]; have eqn : s-(2+I*(2*t:ℝ)) = ((x-1:ℝ):ℂ) := by dsimp [s]; push_cast; ring
    rw [eqn,norm_real,Ē,abs_of_nonpos (by linarith)]; linarith
  apply (Ł5 (2*t) (χ^2) ϑ ό ύ).trans; apply add_le_add le_rfl
  have ϐ := abs_im_le_norm (-s+1)
  have Ϗ : (-s+1).im = -(2*t) := by dsimp [s]; norm_num [add_im,mul_im,mul_re]
  rw [Ϗ, abs_neg,abs_mul,ĸ (by norm_num : (0:ℝ)<2)] at ϐ
  have ϊ := abs_pos.mpr ϋ
  exact (div_le_div_iff₀ (by linarith : 0 < ‖-s+1‖) ϊ).mpr (by linarith)
lemma Ń6 {N : ℕ} [Ć N] (χ : Ā N) (ϋ : χ ≠ 1)
    (s : ℂ) (ϊ : |s.re-1| ≤ 1/(52*Ă (Q N s.im))) :
    ‖χ.LFunction s‖ ≤ C*Ă (Q N s.im) ∧
    ‖deriv χ.LFunction s‖ ≤ 52*C*(Ă (Q N s.im))^2 := by
  have e : dist s (1+I*s.im) = |s.re-1| := by
    rw [dist_eq_norm]; have ό : s-(1+I*s.im) = ((s.re-1:ℝ):ℂ) := by apply Complex.ext <;> simp [mul_re,mul_im]
    rw [ό,norm_real,Ē]
  rw [← e] at ϊ
  refine ⟨ŀ1 s.im χ ϋ (ϊ.trans ?_),Ł6 s.im χ ϋ ϊ⟩
  have := ŀ0 (N:=N) s.im
  apply ı (by positivity); linarith

end H
end

section
open Filter LSeries Metric Set Topology ArithmeticFunction
open scoped ComplexOrder
namespace S


def ľ : Ā 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

lemma Š : ľ ^ 2 = 1 :=
  (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).sq_eq_one

lemma ŗ : ľ ≠ 1 := by
  rw [ľ, MulChar.ringHomComp_ne_one_iff Int.cast_injective]
  intro ώ
  have ϊ := congrArg (λ chi : MulChar (ZMod 4) ℤ ↦ chi (3 : ℕ)) ώ
  have ό : ZMod.χ₄ (3 : ℕ) = -1 :=
    ZMod.χ₄_nat_three_mod_four (by norm_num)
  rw [ό] at ϊ
  have ύ : IsUnit (3 : ZMod 4) := by decide
  have ϋ : (1 : MulChar (ZMod 4) ℤ) ((3 : ℕ) : ZMod 4) = 1 :=
    MulChar.one_apply ύ
  rw [ϋ] at ϊ
  norm_num at ϊ
lemma î {N : ℕ} [Ć N]
    (ϋ : Ā N) (ϊ : ϋ ≠ 1) : 3 ≤ N := by
  by_contra hN
  have ό : N ≤ 2 := by omega
  interval_cases N
  · exact (NeZero.ne 0) rfl
  · exact ϊ (Subsingleton.elim _ _)
  · apply ϊ
    ext x
    have ύ : x = 1 := Subsingleton.elim _ _
    subst x
    simp
lemma Ű {N : ℕ} [Ć N]
    (ϋ : Ā N) (ό : ϋ ≠ 1) :
    ϋ.primitiveCharacter ≠ 1 := by
  intro ϊ
  apply ό
  rw [← ϋ.changeLevel_primitiveCharacter, ϊ]
  simp
lemma Ž {N : ℕ} [Ć N]
    (ϊ : Ā N) (ϋ : ϊ ^ 2 = 1) :
    ϊ.primitiveCharacter ^ 2 = 1 := by
  apply DirichletCharacter.changeLevel_injective ϊ.conductor_dvd_level
  rw [map_pow, ϊ.changeLevel_primitiveCharacter, ϋ, map_one]
lemma ļ8 {N : ℕ} [Ć N]
    (ϊ : Ā N) (ϋ : ϊ ≠ 1) :
    3 ≤ ϊ.conductor := by
  let _ : Ć ϊ.conductor := ⟨ϊ.conductor_ne_zero⟩
  exact î ϊ.primitiveCharacter
    (Ű ϊ ϋ)
lemma ŧ :
    DirichletCharacter.IsPrimitive ľ := by
  rw [DirichletCharacter.IsPrimitive]
  have ό := ļ8 ľ
    ŗ
  have ϊ := ľ.conductor_dvd_level
  have ϋ : ľ.conductor ≤ 4 :=
    Nat.le_of_dvd (by norm_num) ϊ
  interval_cases ľ.conductor
  · norm_num at ϊ
  · rfl
lemma ó {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϋ : ύ ^ 2 = 1) (ϊ : ό ^ 2 = 1) :
    ą ύ ό ^ 2 = 1 := by
  change (Ħ (Nat.dvd_lcm_left N M) ύ *
      Ħ (Nat.dvd_lcm_right N M) ό) ^ 2 = 1
  rw [mul_pow, ← map_pow, ϋ, map_one, ← map_pow, ϊ, map_one, one_mul]
lemma ŵ {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ό : Ā N) (ϋ : Ā M)
    (ϐ : DirichletCharacter.IsPrimitive ό)
    (ώ : DirichletCharacter.IsPrimitive ϋ) (ϑ : N ≠ M) :
    ą ό ϋ ≠ 1 := by
  intro ύ
  change Ħ (Nat.dvd_lcm_left N M) ό *
      Ħ (Nat.dvd_lcm_right N M) ϋ = 1 at ύ
  have Ϗ : Ħ (Nat.dvd_lcm_left N M) ό =
      (Ħ (Nat.dvd_lcm_right N M) ϋ)⁻¹ :=
    eq_inv_of_mul_eq_one_left ύ
  have ϊ := congrArg DirichletCharacter.conductor Ϗ
  rw [DirichletCharacter.conductor_changeLevel,
    DirichletCharacter.conductor_inv,
    DirichletCharacter.conductor_changeLevel,
    ϐ, ώ] at ϊ
  exact ϑ ϊ
lemma ŝ {N : ℕ} (χ : Ā N)
    (ϊ : χ ^ 2 = 1) (n : ℕ) :
    χ n = 0 ∨ χ n = 1 ∨ χ n = -1 :=
  MulChar.isQuadratic_iff_sq_eq_one.mpr ϊ n
def Ì {N : ℕ} [Ć N]
    (ϊ : Ā N) (s : ℝ) : ℂ :=
  ∏ p ∈ N.primeFactors,
    (1 - ϊ.primitiveCharacter p * (p : ℂ) ^ (-(s : ℂ)))
lemma Ľ3 {N : ℕ} [Ć N]
    (ώ : Ā N) (ϋ : ώ ^ 2 = 1)
    {s : ℝ} (ϑ : 0 < s) : 0 < Ì ώ s := by
  rw [Ì]
  apply Finset.prod_pos
  intro p ϒ
  have ύ : p.Prime := Nat.prime_of_mem_primeFactors ϒ
  have ϐ : (1 : ℝ) < p := by exact_mod_cast ύ.one_lt
  have ϊ : (0 : ℝ) ≤ p := by positivity
  have Ϗ : 0 < (p : ℝ) ^ (-s) := ċ (by positivity) _
  have ό : (p : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg ϐ (neg_neg_of_pos ϑ)
  rcases ŝ ώ.primitiveCharacter
      (Ž ώ ϋ) p with hzero | hone | hneg
  · simp [hzero]
  · rw [hone, one_mul, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Ğ p, ← Complex.ofReal_cpow ϊ (-s),
      ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.zero_lt_real.mpr (sub_pos.mpr ό)
  · rw [hneg, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Ğ p, ← Complex.ofReal_cpow ϊ (-s)]
    convert Complex.zero_lt_real.mpr (show 0 < 1 + (p : ℝ) ^ (-s) by positivity) using 1
    norm_num [Complex.ofReal_add]
lemma ë {N : ℕ} [Ć N]
    (ϊ : Ā N) [Ć ϊ.conductor]
    (ύ : ϊ ≠ 1) {s : ℝ} :
    ϊ.LFunction s =
      ϊ.primitiveCharacter.LFunction s * Ì ϊ s := by
  have ό := Ű ϊ ύ
  have ϋ := DirichletCharacter.LFunction_changeLevel ϊ.conductor_dvd_level
    ϊ.primitiveCharacter (s := (s : ℂ)) (.inl ό)
  rw [ϊ.changeLevel_primitiveCharacter] at ϋ
  exact ϋ
lemma Ũ {N : ℕ} [Ć N]
    (ϊ : Ā N) (ώ : ϊ ^ 2 = 1)
    {x : ℝ} (Ϗ : 1 < x) : (ϊ.LFunction x).im = 0 := by
  rw [Ċ ϊ (by simpa using Ϗ)]
  rw [LSeries, Complex.im_tsum (ϊ.LSeriesSummable_of_one_lt_re (by simpa using Ϗ))]
  convert tsum_zero with n
  rcases eq_or_ne n 0 with rfl | ϐ
  · simp
  · rw [LSeries.term_of_ne_zero ϐ]
    rcases ŝ ϊ ώ n with ϋ | ό | ύ
    · simp [ϋ]
    · rw [ό, ← Ğ, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp
    · rw [ύ, ← Ğ, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp
lemma Ů {N : ℕ} [Ć N]
    (ϊ : Ā N) (ϑ : ϊ ^ 2 = 1) (ϋ : ϊ ≠ 1) :
    (ϊ.LFunction 1).im = 0 := by
  let f : ℝ → ℝ := λ x ↦ (ϊ.LFunction x).im
  have Ϗ : ContinuousAt ϊ.LFunction (1 : ℂ) :=
    (ϊ.differentiableAt_LFunction 1 (.inr ϋ)).continuousAt
  have ώ : ContinuousAt (λ x : ℝ ↦ ϊ.LFunction x) 1 :=
    Ϗ.comp_of_eq Complex.continuous_ofReal.continuousAt (by simp)
  have ύ : ContinuousAt f 1 :=
    Complex.continuous_im.continuousAt.comp' ώ
  have ό : Tendsto f (nhdsWithin 1 (Ioi 1)) (nhds (f 1)) :=
    ύ.mono_left inf_le_left
  have ϐ : Tendsto f (nhdsWithin 1 (Ioi 1)) (nhds 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x ϒ
    exact (Ũ ϊ ϑ ϒ).symm
  exact tendsto_nhds_unique ό ϐ
lemma Ţ {N : ℕ} [Ć N]
    (ϊ : Ā N) (ϖ : ϊ ^ 2 = 1) (ϋ : ϊ ≠ 1) :
    0 < (ϊ.LFunction 1).re := by
  have ϛ : LSeries.abscissaOfAbsConv (ϊ ·) < ⊤ := by
    rw [DirichletCharacter.absicssaOfAbsConv_eq_one (NeZero.ne N) ϊ]
    exact EReal.coe_lt_top 1
  have ϑ : Tendsto (λ x : ℝ ↦ LSeries (ϊ ·) x) atTop (nhds 1) := by
    simpa using LSeries.tendsto_atTop ϛ
  have ϡ : Tendsto (λ x : ℝ ↦ ϊ.LFunction x) atTop (nhds 1) := by
    apply ϑ.congr'
    filter_upwards [eventually_gt_atTop 1] with x Ϡ
    exact (Ċ ϊ (by simpa using Ϡ)).symm
  have Ϝ : Tendsto (λ x : ℝ ↦ (ϊ.LFunction x).re) atTop (nhds 1) := by
    convert Complex.continuous_re.continuousAt.tendsto.comp ϡ using 1 <;>
      simp [Function.comp_def]
  have ό : ∀ᶠ x : ℝ in atTop, 0 < (ϊ.LFunction x).re :=
    Ϝ (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨X, ϗ, Ϙ⟩ :=
    (ό.and (eventually_gt_atTop (a := (1 : ℝ)))).exists
  by_contra hnot
  have Ϗ := Ů ϊ ϖ ϋ
  have ώ : (ϊ.LFunction 1).re ≠ 0 := by
    intro ϒ
    apply ϊ.LFunction_apply_one_ne_zero ϋ
    apply Complex.ext
    · simpa using ϒ
    · simpa using Ϗ
  have ύ : (ϊ.LFunction 1).re < 0 :=
    lt_of_le_of_ne (le_of_not_gt hnot) ώ
  let f : ℝ → ℝ := λ x ↦ (ϊ.LFunction x).re
  have ϓ : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have ϕ : ContinuousAt ϊ.LFunction (x : ℂ) :=
      (ϊ.differentiable_LFunction ϋ).continuous.continuousAt
    have ϔ : ContinuousAt (λ y : ℝ ↦ ϊ.LFunction y) x :=
      ϕ.comp_of_eq Complex.continuous_ofReal.continuousAt rfl
    exact Complex.continuous_re.continuousAt.comp' ϔ
  have ϐ : 0 ∈ Icc (f 1) (f X) := ⟨ύ.le, ϗ.le⟩
  obtain ⟨y, ϟ, ϝ⟩ := intermediate_value_Icc Ϙ.le ϓ.continuousOn ϐ
  have Ϛ : (ϊ.LFunction y).im = 0 := by
    rcases ϟ.1.eq_or_lt with rfl | ϙ
    · exact Ϗ
    · exact Ũ ϊ ϖ ϙ
  have Ϟ : ϊ.LFunction y = 0 := by
    apply Complex.ext
    · simpa [f] using ϝ
    · simpa using Ϛ
  exact ϊ.LFunction_ne_zero_of_one_le_re (.inl ϋ) (by simpa using ϟ.1) Ϟ
lemma ù {N : ℕ} [Ć N]
    (ϋ : Ā N) (ό : ϋ ^ 2 = 1) (ϊ : ϋ ≠ 1) :
    ‖ϋ.LFunction 1‖ = (ϋ.LFunction 1).re := by
  have ώ := Ů ϋ ό ϊ
  have ύ := Ţ ϋ ό ϊ
  rw [Complex.norm_def, Complex.normSq_apply, ώ]
  norm_num [← pow_two, Real.sqrt_sq_eq_abs, ĸ ύ]
abbrev ű (N : ℕ) :=
  Σ M : Fin (N + 1), Ā M.val

def ů (ϊ : ℝ) {N : ℕ}
    (entry : ű N) : ℝ := by
  classical
  exact if hlevel : 0 < entry.1.val then
      let _ : Ć entry.1.val := ⟨hlevel.ne'⟩
      if hquadratic : entry.2 ^ 2 = 1 ∧ Ne entry.2 1 then
        (entry.2.LFunction 1).re * (entry.1.val : ℝ) ^ ϊ
      else
        1
    else
      1
lemma Ŀ8 (ϊ : ℝ) {N : ℕ}
    (entry : ű N) :
    0 < ů ϊ entry := by
  classical
  rw [ů]
  split
  · next hlevel =>
      let _ : Ć entry.1.val := ⟨hlevel.ne'⟩
      split
      · next hquadratic =>
          have ϋ : (0 : ℝ) < (entry.1.val : ℕ) := by
            exact_mod_cast hlevel
          exact mul_pos
            (Ţ entry.2 hquadratic.1 hquadratic.2)
            (ċ ϋ ϊ)
      · norm_num
  · norm_num
def Ş (ϊ : ℝ) (N : ℕ) : Finset ℝ := by
  classical
  exact (Finset.univ : Finset (ű N)).image
    (ů ϊ)
lemma ß (ϊ : ℝ) (N : ℕ) :
    (Ş ϊ N).Nonempty := by
  classical
  unfold Ş
  exact Finset.image_nonempty.mpr Finset.univ_nonempty
def ş (ϊ : ℝ) (N : ℕ) : ℝ :=
  (Ş ϊ N).min' (ß ϊ N)
lemma ľ6 (ϊ : ℝ) (N : ℕ) :
    0 < ş ϊ N := by
  classical
  have ό := Finset.min'_mem (Ş ϊ N)
    (ß ϊ N)
  unfold Ş at ό
  obtain ⟨entry, _, ϋ⟩ := Finset.mem_image.mp ό
  unfold ş
  unfold Ş
  rw [← ϋ]
  exact Ŀ8 ϊ entry
lemma Ľ1 {ϊ : ℝ} {N M : ℕ}
    [Ć M] (ϖ : M ≤ N) (ϗ : 3 ≤ M)
    (Ϗ : Ā M) (ώ : Ϗ ^ 2 = 1)
    (ϕ : Ne Ϗ 1) :
    ş ϊ N * (M : ℝ) ^ (-ϊ) ≤
      (Ϗ.LFunction 1).re := by
  classical
  let ό : Fin (N + 1) := ⟨M, Nat.lt_succ_of_le ϖ⟩
  let entry : ű N := ⟨ό, Ϗ⟩
  have ϓ : 0 < ό.val := by
    dsimp [ό]
    omega
  have ύ : ů ϊ entry =
      (Ϗ.LFunction 1).re * (M : ℝ) ^ ϊ := by
    rw [ů]
    simp [entry, ό, ϓ, ώ, ϕ]
  have ϐ : ů ϊ entry ∈ Ş ϊ N := by
    rw [Ş]
    exact Finset.mem_image.mpr ⟨entry, Finset.mem_univ _, rfl⟩
  have ϋ : ş ϊ N ≤ ů ϊ entry := by
    exact Finset.min'_le _ _ ϐ
  rw [ύ] at ϋ
  have ϑ : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have ϔ : (0 : ℝ) < M := by exact_mod_cast Ė M
  have ϒ := Ą ϋ
    (Ď ϑ (-ϊ))
  calc
    ş ϊ N * (M : ℝ) ^ (-ϊ) ≤
        ((Ϗ.LFunction 1).re * (M : ℝ) ^ ϊ) *
          (M : ℝ) ^ (-ϊ) := ϒ
    _ = (Ϗ.LFunction 1).re := by
      rw [mul_assoc, ← ď ϔ]
      norm_num
def Í (ϊ : ℝ) (D : ℕ) : ℝ :=
  max (7 / 8) (1 - ϊ / (2 * ((D : ℝ) + 1)))
lemma í (ϊ : ℝ) (D : ℕ) :
    7 / 8 ≤ Í ϊ D :=
  le_max_left _ _
lemma Ľ8 {ϊ : ℝ} (ό : 0 < ϊ)
    (D : ℕ) : Í ϊ D < 1 := by
  apply max_lt
  · norm_num
  · have ϋ : 0 < 2 * ((D : ℝ) + 1) := by positivity
    have : 0 < ϊ / (2 * ((D : ℝ) + 1)) := div_pos ό ϋ
    linarith
lemma ľ3 {ϊ s : ℝ} (ϋ : 0 < ϊ)
    (D : ℕ) (ϓ : Í ϊ D ≤ s) :
    (D : ℝ) * (1 - s) + ϊ / 2 ≤ ϊ := by
  have ό : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have ώ : 0 < (D : ℝ) + 1 := by positivity
  have ϒ : 1 - ϊ / (2 * ((D : ℝ) + 1)) ≤ s :=
    (le_max_right (7 / 8) (1 - ϊ / (2 * ((D : ℝ) + 1)))).trans ϓ
  have Ϗ : 1 - s ≤ ϊ / (2 * ((D : ℝ) + 1)) := by linarith
  have ϐ : (D : ℝ) * (1 - s) ≤
      (D : ℝ) * (ϊ / (2 * ((D : ℝ) + 1))) :=
    ă Ϗ ό
  have ύ : (D : ℝ) / ((D : ℝ) + 1) ≤ 1 :=
    (div_le_one ώ).2 (by linarith)
  have ϑ : (D : ℝ) * (ϊ / (2 * ((D : ℝ) + 1))) ≤ ϊ / 2 := by
    calc
      (D : ℝ) * (ϊ / (2 * ((D : ℝ) + 1))) =
          (ϊ / 2) * ((D : ℝ) / ((D : ℝ) + 1)) := by
        field_simp
      _ ≤ ϊ / 2 :=
        İ (div_nonneg ϋ.le zero_le_two) ύ
  linarith
def Ŝ : Set ℂ := sphere 2 (3 / 2 : ℝ)

lemma š {s : ℂ}
    (ύ : s ∈ Ŝ) : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
  have ϋ : dist s (2 : ℂ) = (3 / 2 : ℝ) := by
    simpa only [Ŝ, mem_sphere] using ύ
  have ϊ : dist s (2 : ℂ) ≤ dist s (1 : ℂ) + dist (1 : ℂ) (2 : ℂ) :=
    dist_triangle _ _ _
  rw [ϋ] at ϊ
  simp only [Complex.dist_eq] at ϊ
  norm_num at ϊ
  have ό : ‖(1 : ℂ)‖ = 1 := by
    simpa only [Nat.cast_one] using Complex.norm_natCast 1
  try rw [ό] at ϊ
  linarith
lemma å {s : ℂ} (ϋ : s ∈ Ŝ) : s ≠ 1 := by
  intro h
  subst s
  have ϊ := š ϋ
  norm_num at ϊ
def Ō : Set ℂ := ball 2 (7 / 4 : ℝ)

lemma Ü :
    ∀ {s : ℂ}, s ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ) → s ∈ Ō := by
  intro s ϊ
  rw [Metric.mem_sphere] at ϊ
  rw [Ō, mem_ball, ϊ]
  norm_num
abbrev Ö {N : ℕ} [Ć N] := @H.ņ N _
abbrev ÿ {N : ℕ} [Ć N] := @H.ō N _
abbrev Ż (N k : ℕ) : ℝ := H.ś 0 N k

lemma Ë (N : ℕ) :
    Summable (Ż N) := H.Ŭ 0 N

lemma Ñ {N : ℕ} [Ć N] (χ : Ā N) (ϊ : χ ≠ 1)
    (k : ℕ) {s : ℂ} (ϋ : s ∈ Ō) :
    ‖Ö χ k s‖ ≤ Ż N k :=
  H.ż 0 χ ϊ k (by simpa [Ō] using ϋ)
lemma Æ {N : ℕ} [Ć N] (χ : Ā N)
    (ϊ : χ ≠ 1) {s : ℂ} (ϋ : s ∈ Ō) :
    χ.LFunction s = ÿ χ s :=
  H.Ç 0 χ ϊ (by simpa [Ō] using ϋ)
def ł : ℝ := 3 * H.C

lemma ų : 0 < ł := by
  unfold ł H.C
  have := Real.exp_pos 1
  have := abs_nonneg H.Ľ9
  linarith

lemma æ {N : ℕ} [Ć N]
    (χ : Ā N) (ό : χ ≠ 1) :
    ‖χ.LFunction 1‖ ≤ ł * (1 + Ă N) := by
  have ϐ := H.ŀ1 0 χ ό (s := 1) (by
    simp only [Complex.ofReal_zero, mul_zero, add_zero, dist_self]
    have := H.ŀ0 (N := N) 0
    positivity)
  have ώ : (1 : ℝ) ≤ N := by exact_mod_cast Ė N
  have ύ : H.Q N 0 ≤ 4 * N := by unfold H.Q; simp; linarith
  have ϊ : Ă (H.Q N 0) ≤ 3 * (1 + Ă N) := by
    have ϋ := đ (by unfold H.Q; positivity) ύ
    rw [ĺ (by norm_num) (by positivity)] at ϋ
    have ϑ : Ă 4 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)).trans (by norm_num)
    linarith [Đ ώ]
  have Ϗ : 0 ≤ H.C := by unfold H.C; positivity
  calc ‖χ.LFunction 1‖ ≤ H.C * Ă (H.Q N 0) := ϐ
    _ ≤ H.C * (3 * (1 + Ă N)) := ă ϊ Ϗ
    _ = ł * (1 + Ă N) := by unfold ł; ring
def Ľ : ℝ :=
  1 + ∑' k : ℕ, (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)

lemma Â : 0 < Ľ := by
  have ϊ : 0 ≤ ∑' k : ℕ, (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) :=
    tsum_nonneg λ k ↦ by positivity
  unfold Ľ; linarith
lemma Ŏ {N : ℕ} [Ć N]
    (χ : Ā N) (ό : χ ≠ 1) {s : ℂ} (ύ : s ∈ Ō) :
    ‖χ.LFunction s‖ ≤ Ľ * (N : ℝ) ^ 2 := by
  rw [Æ χ ό ύ]
  have ϊ := Ë N
  have ϋ : Summable (λ k : ℕ ↦ ‖Ö χ k s‖) :=
    ϊ.of_nonneg_of_le (λ _ ↦ Ĕ _) (λ k ↦ Ñ χ ό k ύ)
  refine (norm_tsum_le_tsum_norm ϋ).trans ((ϋ.tsum_le_tsum (λ k ↦ Ñ χ ό k ύ) ϊ).trans ?_)
  have heq : (∑' k : ℕ, Ż N k) =
      (N : ℝ) ^ 2 * ∑' k : ℕ, (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := by
    rw [← tsum_mul_left]
    refine tsum_congr λ k ↦ ?_
    unfold Ż H.ś
    simp only [abs_zero, add_zero]; ring
  rw [heq]
  have ώ : (∑' k : ℕ, (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) ≤ Ľ := by
    unfold Ľ; linarith
  calc _ ≤ (N : ℝ) ^ 2 * Ľ := ă ώ (by positivity)
    _ = Ľ * (N : ℝ) ^ 2 := mul_comm _ _
lemma ž {N : ℕ} [Ć N]
    (χ : Ā N) (ϊ : χ ≠ 1) :
    ‖χ.LFunction 1‖ ≤ Ľ * (N : ℝ) ^ 2 :=
  Ŏ χ ϊ (by rw [Ō, mem_ball]; norm_num [Complex.dist_eq])
lemma ŕ (f g : Ĩ ℂ)
    {p r : ℕ} (ϊ : p.Prime) :
    (f * g) (p ^ r) = ∑ i ∈ ę (r + 1), f (p ^ i) * g (p ^ (r - i)) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (λ x y ↦ f x * g y),
    Nat.sum_divisors_prime_pow ϊ]
  apply Finset.sum_congr rfl
  intro i ϋ
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp ϋ)) ϊ.pos]
def ń {N M : ℕ} (χ : Ā N)
    (ψ : Ā M) : Ĩ ℂ :=
  ć λ n ↦ χ n * ψ n

lemma è (f : ℕ → ℂ) {n : ℕ} (ϊ : n ≠ 0) :
    ć f n = f n := by
  simp [toArithmeticFunction, ϊ]
lemma Ý {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    (ń χ ψ).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨?_, λ {m n} hm hn _ ↦ ?_⟩
  · simp [ń, toArithmeticFunction]
  · simp [ń, toArithmeticFunction, hm, hn, map_mul]
    ring

lemma ľ1 {p i : ℕ} (ϊ : p.Prime) :
    (ArithmeticFunction.zeta : Ĩ ℂ) (p ^ i) = 1 := by
  simp [ϊ.ne_zero]
lemma Ŵ {N : ℕ} (χ : Ā N)
    {p i : ℕ} (ϊ : p.Prime) :
    ć (χ ·) (p ^ i) = (χ p) ^ i := by
  rw [← χ.apply_eq_toArithmeticFunction_apply (pow_ne_zero i ϊ.ne_zero), Nat.cast_pow,
    map_pow]
lemma Å {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {p i : ℕ} (ϋ : p.Prime) :
    ń χ ψ (p ^ i) = (χ p * ψ p) ^ i := by
  have ϊ : p ^ i ≠ 0 := pow_ne_zero i ϋ.ne_zero
  rw [ń, è _ ϊ]
  simp only [Nat.cast_pow, map_pow, mul_pow]
def Ŀ {N M : ℕ} (χ : Ā N)
    (ψ : Ā M) : Ĩ ℂ :=
  ArithmeticFunction.zeta * ć (χ ·) * ć (ψ ·) *
    ń χ ψ

lemma ŭ {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    (Ŀ χ ψ).IsMultiplicative := by
  exact (((isMultiplicative_zeta.natCast.mul χ.isMultiplicative_toArithmeticFunction).mul
    ψ.isMultiplicative_toArithmeticFunction).mul (Ý χ ψ))

lemma ö {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    Ŀ χ ψ =
      ((ArithmeticFunction.zeta : Ĩ ℂ) * ć (χ ·)) *
        (ć (ψ ·) * ń χ ψ) := by
  rw [Ŀ, mul_assoc]

lemma Ź {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    Ŀ χ ψ =
      ((ArithmeticFunction.zeta : Ĩ ℂ) * ć (ψ ·)) *
        (ć (χ ·) * ń χ ψ) := by
  rw [Ŀ]
  ring

def Ń (a b : ℂ) (r : ℕ) : ℂ :=
  ∑ i ∈ ę (r + 1), a ^ i * b ^ (r - i)

lemma Ő
    (f g : Ĩ ℂ) (a b : ℂ) {p r : ℕ} (ϊ : p.Prime)
    (ό : ∀ i : ℕ, f (p ^ i) = a ^ i) (ϋ : ∀ i : ℕ, g (p ^ i) = b ^ i) :
    (f * g) (p ^ r) = Ń a b r := by
  rw [ŕ f g ϊ, Ń]
  apply Finset.sum_congr rfl
  intro i _
  rw [ό, ϋ]
lemma ç (a b : ℂ) (r : ℕ) :
    Ń a b r = Ń b a r := by
  simpa [Ń] using (Commute.all a b).geom_sum₂_comm (r + 1)

lemma ê (b : ℂ) (r : ℕ) :
    Ń 1 b r = ∑ i ∈ ę (r + 1), b ^ i := by
  calc
    Ń 1 b r = Ń b 1 r :=
      ç 1 b r
    _ = ∑ i ∈ ę (r + 1), b ^ i := by
      simp [Ń]

lemma Ŋ (b : ℂ)
    (ϊ : b = 0 ∨ b = 1 ∨ b = -1) (r : ℕ) :
    0 ≤ Ń 1 b r := by
  rw [ê]
  rcases ϊ with rfl | rfl | rfl
  · simp [zero_geom_sum]
  · simp only [one_geom_sum]
    exact_mod_cast Nat.zero_le (r + 1)
  · rw [neg_one_geom_sum]
    split_ifs <;> simp
lemma é (a : ℂ)
    (ϊ : a = 0 ∨ a = 1 ∨ a = -1) (r : ℕ) :
    0 ≤ Ń a 1 r := by
  rw [ç]
  exact Ŋ a ϊ r
lemma ſ (r : ℕ) :
    0 ≤ Ń 0 0 r := by
  cases r with
  | zero => simp [Ń]
  | succ r =>
      rw [Ń]
      apply Finset.sum_nonneg
      intro i ϋ
      rcases eq_or_ne i 0 with rfl | ϊ
      · simp
      · simp [zero_pow ϊ]
lemma ŷ {N : ℕ} (χ : Ā N)
    {p r : ℕ} (ϊ : p.Prime) :
    ((ArithmeticFunction.zeta : Ĩ ℂ) * ć (χ ·))
        (p ^ r) = Ń 1 (χ p) r :=
  Ő _ _ _ _ ϊ
    (λ _ ↦ by simpa using ľ1 ϊ)
    (λ _ ↦ Ŵ χ ϊ)
lemma Ù {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {p r : ℕ} (ϊ : p.Prime) :
    (ć (χ ·) * ń χ ψ) (p ^ r) =
      Ń (χ p) (χ p * ψ p) r :=
  Ő _ _ _ _ ϊ
    (λ _ ↦ Ŵ χ ϊ)
    (λ _ ↦ Å χ ψ ϊ)
lemma ò {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {p r : ℕ} (ϊ : p.Prime) :
    (ć (ψ ·) * ń χ ψ) (p ^ r) =
      Ń (ψ p) (χ p * ψ p) r :=
  Ő _ _ _ _ ϊ
    (λ _ ↦ Ŵ ψ ϊ)
    (λ _ ↦ Å χ ψ ϊ)
lemma Ú {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    (Ϗ : χ ^ 2 = 1) (ύ : ψ ^ 2 = 1) {p r : ℕ} (ό : p.Prime) :
    0 ≤ Ŀ χ ψ (p ^ r) := by
  rcases ŝ χ Ϗ p with ϊ | ϊ | ϊ
  · rw [Ź,
      ŕ _ _ ό]
    apply Finset.sum_nonneg
    intro i ώ
    apply ĕ
    · rw [ŷ ψ ό]
      exact Ŋ _ (ŝ ψ ύ p) i
    · rw [Ù χ ψ ό, ϊ, zero_mul]
      exact ſ (r - i)
  · rw [Ź,
      ŕ _ _ ό]
    apply Finset.sum_nonneg
    intro i ώ
    apply ĕ
    · rw [ŷ ψ ό]
      exact Ŋ _ (ŝ ψ ύ p) i
    · rw [Ù χ ψ ό, ϊ, one_mul]
      exact Ŋ _ (ŝ ψ ύ p) (r - i)
  · rw [ö,
      ŕ _ _ ό]
    apply Finset.sum_nonneg
    intro i ώ
    apply ĕ
    · rw [ŷ χ ό, ϊ]
      exact Ŋ (-1) (Or.inr (Or.inr rfl)) i
    · rw [ò χ ψ ό, ϊ]
      rcases ŝ ψ ύ p with ϋ | ϋ | ϋ
      · rw [ϋ]
        norm_num
        exact ſ (r - i)
      · rw [ϋ]
        norm_num
        exact Ŋ (-1) (Or.inr (Or.inr rfl)) (r - i)
      · rw [ϋ]
        norm_num
        exact é (-1) (Or.inr (Or.inr rfl)) (r - i)
lemma Ê {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    (ϋ : χ ^ 2 = 1) (ϊ : ψ ^ 2 = 1) (n : ℕ) :
    0 ≤ Ŀ χ ψ n := by
  rcases eq_or_ne n 0 with rfl | ό
  · simp only [ArithmeticFunction.map_zero, le_refl]
  · simpa only [(ŭ χ ψ).multiplicative_factorization
      _ ό] using!
      Finset.prod_nonneg λ p hp ↦
        Ú χ ψ ϋ ϊ
          (Nat.prime_of_mem_primeFactors hp)
lemma ļ4 {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    Ŀ χ ψ 1 = 1 :=
  (ŭ χ ψ).map_one

lemma ľ7 {N M : ℕ} (χ : Ā N)
    (ψ : Ā M) (n : ℕ) :
    ą χ ψ n = χ n * ψ n := by
  unfold ą DirichletCharacter.mul; rw [MulChar.mul_apply]
  by_cases ϒ : n.Coprime N
  · by_cases ϓ : n.Coprime M
    · have ό : n.Coprime (N.lcm M) :=
        Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul N M) (ϒ.mul_right ϓ)
      have ϊ : IsCoprime (n : ℤ) (N.lcm M) :=
        Nat.isCoprime_iff_coprime.mpr ό
      have Ϗ :
          Ħ (Nat.dvd_lcm_left N M) χ n = χ n := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ _ ϊ
      have ώ :
          Ħ (Nat.dvd_lcm_right N M) ψ n = ψ n := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ _ ϊ
      rw [Ϗ, ώ]
    · have ό : ¬n.Coprime (N.lcm M) := λ h ↦
        ϓ (Nat.Coprime.of_dvd_right (Nat.dvd_lcm_right N M) h)
      have ϊ : ¬IsCoprime (n : ℤ) (N.lcm M) := λ h ↦
        ό (Nat.isCoprime_iff_coprime.mp h)
      have ϑ : ¬IsCoprime (n : ℤ) M := λ h ↦
        ϓ (Nat.isCoprime_iff_coprime.mp h)
      have ϋ :
          Ħ (Nat.dvd_lcm_right N M) ψ n = 0 := by
        simpa using (ĵ _ _).mpr ϊ
      have ύ : ψ n = 0 := by
        simpa using (ĵ _ _).mpr ϑ
      rw [ϋ, ύ, mul_zero, mul_zero]
  · have ό : ¬n.Coprime (N.lcm M) := λ h ↦
      ϒ (Nat.Coprime.of_dvd_right (Nat.dvd_lcm_left N M) h)
    have ϊ : ¬IsCoprime (n : ℤ) (N.lcm M) := λ h ↦
      ό (Nat.isCoprime_iff_coprime.mp h)
    have ϐ : ¬IsCoprime (n : ℤ) N := λ h ↦
      ϒ (Nat.isCoprime_iff_coprime.mp h)
    have ϋ :
        Ħ (Nat.dvd_lcm_left N M) χ n = 0 := by
      simpa using (ĵ _ _).mpr ϊ
    have ύ : χ n = 0 := by
      simpa using (ĵ _ _).mpr ϐ
    rw [ϋ, ύ, zero_mul, zero_mul]
lemma À {N M : ℕ}
    (χ : Ā N) (ψ : Ā M) :
    ń χ ψ =
      ć (ą χ ψ ·) := by
  rw [ń]
  apply toArithmeticFunction_congr
  intro n _
  exact (ľ7 χ ψ n).symm

lemma ŏ {N : ℕ}
    (χ : Ā N) {s : ℂ} (ϊ : 1 < s.re) :
    LSeriesSummable (ć (χ ·)) s := by
  exact (LSeriesSummable_congr s λ hn ↦
    (χ.apply_eq_toArithmeticFunction_apply hn).symm).mpr
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ ϊ)
lemma Ŷ {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϊ : 1 < s.re) :
    LSeriesSummable (ń χ ψ) s := by
  rw [À]
  exact ŏ (ą χ ψ) ϊ
lemma Ų {N M : ℕ}
    (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϊ : 1 < s.re) :
    LSeriesSummable (Ŀ χ ψ) s := by
  rw [Ŀ]
  exact ĥ
    (ĥ
      (ĥ
        (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr ϊ)
        (ŏ χ ϊ))
      (ŏ ψ ϊ))
    (Ŷ χ ψ ϊ)
lemma ř {N : ℕ} [Ć N]
    (χ : Ā N) {s : ℂ} (ϊ : 1 < s.re) :
    LSeries (ć (χ ·)) s = χ.LFunction s := by
  rw [LSeries_congr (λ hn ↦ (χ.apply_eq_toArithmeticFunction_apply hn).symm) s]
  exact (Ċ χ ϊ).symm
lemma Õ {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϊ : 1 < s.re) :
    LSeries (ń χ ψ) s =
      (ą χ ψ).LFunction s := by
  rw [À]
  exact ř (ą χ ψ) ϊ
lemma ľ2 {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϋ : 1 < s.re) :
    LSeries (Ŀ χ ψ) s =
      riemannZeta s * χ.LFunction s * ψ.LFunction s *
        (ą χ ψ).LFunction s := by
  have ϊ : LSeriesSummable (ArithmeticFunction.zeta : Ĩ ℂ) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr ϋ
  have ύ := ŏ χ ϋ
  have ώ := ŏ ψ ϋ
  have ό := Ŷ χ ψ ϋ
  rw [Ŀ,
    ArithmeticFunction.LSeries_mul'
      (ĥ
        (ĥ ϊ ύ) ώ) ό,
    ArithmeticFunction.LSeries_mul'
      (ĥ ϊ ύ) ώ,
    ArithmeticFunction.LSeries_mul' ϊ ύ,
    ř χ ϋ,
    ř ψ ϋ,
    Õ χ ψ ϋ]
  simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta ϋ,
    ← ArithmeticFunction.natCoe_apply]
def Ŕ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M) (s : ℂ) : ℂ :=
  χ.LFunction s * ψ.LFunction s * (ą χ ψ).LFunction s

def ļ {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M) : ℂ :=
  χ.LFunction 1 * ψ.LFunction 1 * (ą χ ψ).LFunction 1

lemma Ø {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (ό : χ ≠ 1) (ϋ : ψ ≠ 1) (ϊ : ą χ ψ ≠ 1) :
    Differentiable ℂ (Ŕ χ ψ) := by
  exact ((ĉ ό).mul
    (ĉ ϋ)).mul
      (ĉ ϊ)
lemma ŀ2 {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M) :
    Ŕ χ ψ 1 = ļ χ ψ :=
  rfl

def Ņ : ℝ := Ľ ^ 3

lemma Ô : 0 < Ņ := by
  rw [Ņ]
  exact pow_pos Â 3

lemma Ľ0 {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (ϕ : χ ≠ 1) (ϔ : ψ ≠ 1) (ώ : ą χ ψ ≠ 1) :
    ‖ļ χ ψ‖ ≤
      Ņ * ((N : ℝ) * (M : ℝ)) ^ 4 := by
  have ϒ := ž χ ϕ
  have ϐ := ž ψ ϔ
  have ύ := ž (ą χ ψ) ώ
  have Ϗ : 0 ≤ Ľ := Â.le
  have ό : 0 < N * M := Nat.mul_pos (Ė N) (Ė M)
  have ϊ : N.lcm M ≤ N * M := Nat.le_of_dvd ό (Nat.lcm_dvd_mul N M)
  have ϓ : ((N.lcm M : ℕ) : ℝ) ≤ (N : ℝ) * (M : ℝ) := by
    exact_mod_cast ϊ
  have ϋ : ((N.lcm M : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) * (M : ℝ)) ^ 2 := by
    gcongr
  rw [ļ, ē, ē]
  calc
    ‖χ.LFunction 1‖ * ‖ψ.LFunction 1‖ * ‖(ą χ ψ).LFunction 1‖
        ≤ (Ľ * (N : ℝ) ^ 2) *
            (Ľ * (M : ℝ) ^ 2) *
              (Ľ * ((N.lcm M : ℕ) : ℝ) ^ 2) := by
      have ϑ : ‖χ.LFunction 1‖ * ‖ψ.LFunction 1‖ ≤
          (Ľ * (N : ℝ) ^ 2) *
            (Ľ * (M : ℝ) ^ 2) := by
        exact Ġ ϒ ϐ (Ĕ _) (ĕ Ϗ (sq_nonneg _))
      exact Ġ ϑ ύ (Ĕ _) (ĕ
        (ĕ Ϗ (sq_nonneg _)) (ĕ Ϗ (sq_nonneg _)))
    _ = Ľ ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N.lcm M : ℕ) : ℝ) ^ 2 := by ring
    _ ≤ Ľ ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N : ℝ) * (M : ℝ)) ^ 2 := by
      exact ă ϋ
        (ĕ (pow_nonneg Ϗ _) (sq_nonneg _))
    _ = Ņ * ((N : ℝ) * (M : ℝ)) ^ 4 := by
      rw [Ņ]
      ring
lemma Ŀ1 {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (ϖ : χ ≠ 1) (ϕ : ψ ≠ 1) (Ϗ : ą χ ψ ≠ 1)
    {s : ℂ} (ϗ : s ∈ Ŝ) :
    ‖Ŕ χ ψ s‖ ≤
      Ņ * ((N : ℝ) * (M : ℝ)) ^ 4 := by
  have ϊ := Ü ϗ
  have ϓ := Ŏ χ ϖ ϊ
  have ϑ := Ŏ ψ ϕ ϊ
  have ώ := Ŏ
    (ą χ ψ) Ϗ ϊ
  have ϐ : 0 ≤ Ľ := Â.le
  have ύ : 0 < N * M := Nat.mul_pos (Ė N) (Ė M)
  have ϋ : N.lcm M ≤ N * M := Nat.le_of_dvd ύ (Nat.lcm_dvd_mul N M)
  have ϔ : ((N.lcm M : ℕ) : ℝ) ≤ (N : ℝ) * (M : ℝ) := by
    exact_mod_cast ϋ
  have ό : ((N.lcm M : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) * (M : ℝ)) ^ 2 := by
    gcongr
  rw [Ŕ, ē, ē]
  calc
    ‖χ.LFunction s‖ * ‖ψ.LFunction s‖ * ‖(ą χ ψ).LFunction s‖
        ≤ (Ľ * (N : ℝ) ^ 2) *
            (Ľ * (M : ℝ) ^ 2) *
              (Ľ * ((N.lcm M : ℕ) : ℝ) ^ 2) := by
      have ϒ : ‖χ.LFunction s‖ * ‖ψ.LFunction s‖ ≤
          (Ľ * (N : ℝ) ^ 2) *
            (Ľ * (M : ℝ) ^ 2) := by
        exact Ġ ϓ ϑ (Ĕ _) (ĕ ϐ (sq_nonneg _))
      exact Ġ ϒ ώ (Ĕ _) (ĕ
        (ĕ ϐ (sq_nonneg _)) (ĕ ϐ (sq_nonneg _)))
    _ = Ľ ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N.lcm M : ℕ) : ℝ) ^ 2 := by ring
    _ ≤ Ľ ^ 3 * ((N : ℝ) * (M : ℝ)) ^ 2 *
          ((N : ℝ) * (M : ℝ)) ^ 2 := by
      exact ă ό
        (ĕ (pow_nonneg ϐ _) (sq_nonneg _))
    _ = Ņ * ((N : ℝ) * (M : ℝ)) ^ 4 := by
      rw [Ņ]
      ring
lemma Ò : Differentiable ℂ riemannZeta₀ :=
  differentiable_riemannZeta₀

lemma Ã {s : ℂ} (ϊ : s ≠ 1) :
    riemannZeta s = (s - 1)⁻¹ + riemannZeta₀ s :=
  riemannZeta_eq_inv_sub_add ϊ
lemma ñ :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ŝ, ‖riemannZeta₀ s‖ ≤ C := by
  obtain ⟨M, ϋ⟩ := (isCompact_sphere (2 : ℂ) (3 / 2 : ℝ)).bddAbove_image
    Ò.continuous.norm.continuousOn
  refine ⟨max 1 M, Ĳ zero_lt_one (le_max_left _ _), ?_⟩
  intro s ϊ
  exact (ϋ (mem_image_of_mem _ ϊ)).trans (le_max_right _ _)
lemma ļ1 :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Ŝ, ‖riemannZeta s‖ ≤ C := by
  obtain ⟨C, Ϗ, ϊ⟩ := ñ
  refine ⟨2 + C, by linarith, ?_⟩
  intro s ώ
  have ό := š ώ
  have ϋ : 0 < ‖s - 1‖ := Ĳ (by norm_num) ό
  have ύ : ‖(s - 1)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have : 1 * ‖s - 1‖⁻¹ ≤ 2 := by
      rw [mul_inv_le_iff₀ ϋ]
      linarith
    simpa using this
  rw [Ã (å ώ)]
  exact (ĩ _ _).trans ((add_le_add ύ (ϊ s ώ)).trans_eq (by ring))
def Ś (f : ℂ → ℂ) (c : ℂ) : ℂ → ℂ :=
  Function.update (λ z ↦ (f z - f c) / (z - c)) c (deriv f c)

lemma Ä (f : ℂ → ℂ) {c z : ℂ} (ϊ : z ≠ c) :
    Ś f c z = (f z - f c) / (z - c) := by
  rw [Ś, Function.update_of_ne ϊ]
lemma Ŧ (f : ℂ → ℂ) {c z : ℂ}
    (ώ : Differentiable ℂ f) (ό : z ≠ c) :
    DifferentiableAt ℂ (Ś f c) z := by
  apply DifferentiableAt.congr_of_eventuallyEq
  · have ϊ : DifferentiableAt ℂ (λ _ : ℂ ↦ f c) z := by fun_prop
    have ϋ : DifferentiableAt ℂ (λ w : ℂ ↦ w - c) z := by fun_prop
    exact ((ώ z).sub ϊ).div ϋ (sub_ne_zero.mpr ό)
  · filter_upwards [eventually_ne_nhds ό] with w ύ
    exact Ä f ύ
lemma ã (f : ℂ → ℂ) (c : ℂ)
    (ϊ : Differentiable ℂ f) :
    Differentiable ℂ (Ś f c) := by
  intro z
  rcases eq_or_ne z c with rfl | ϋ
  · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with w ό
      exact Ŧ f ϊ (by simpa using ό)
    · simpa [Ś] using (ϊ z).hasDerivAt.continuousAt_div
  · exact Ŧ f ϊ ϋ
def Ł {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M) :
    ℂ → ℂ := λ s ↦
  riemannZeta₀ s * Ŕ χ ψ s +
    Ś (Ŕ χ ψ) 1 s

lemma Ÿ {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (ό : χ ≠ 1) (ϋ : ψ ≠ 1) (ϊ : ą χ ψ ≠ 1) :
    Differentiable ℂ (Ł χ ψ) := by
  exact Ò.mul (Ø χ ψ ό ϋ ϊ) |>.add
    (ã _ _
      (Ø χ ψ ό ϋ ϊ))
lemma ū {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    {s : ℂ} (ϊ : s ≠ 1) :
    Ł χ ψ s =
      riemannZeta s * Ŕ χ ψ s - ļ χ ψ / (s - 1) := by
  rw [Ł, Ä _ ϊ,
    ŀ2, Ã ϊ]
  field_simp [sub_ne_zero.mpr ϊ]
  ring
lemma ø :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
        (χ : Ā N) (ψ : Ā M),
        χ ≠ 1 → ψ ≠ 1 → ą χ ψ ≠ 1 →
          ∀ {s : ℂ}, s ∈ Ŝ →
            ‖Ł χ ψ s‖ ≤ C * ((N : ℝ) * (M : ℝ)) ^ K := by
  obtain ⟨ϊ, ϋ, ώ⟩ := ļ1
  refine ⟨(ϊ + 2) * Ņ,
    mul_pos (by linarith) Ô, 4, ?_⟩
  intro N M ϔ ϕ ϒ χ ψ ϗ ϖ ύ s ϓ
  have Ϙ := Ŀ1 χ ψ ϗ ϖ ύ ϓ
  have ϐ := Ľ0 χ ψ ϗ ϖ ύ
  have Ϗ := š ϓ
  have ό : 0 < ‖s - 1‖ := Ĳ (by norm_num) Ϗ
  have ϑ : ‖s - 1‖⁻¹ ≤ 2 := by
    have : 1 * ‖s - 1‖⁻¹ ≤ 2 := by
      rw [mul_inv_le_iff₀ ό]
      linarith
    simpa using this
  rw [ū χ ψ (å ϓ)]
  calc
    ‖riemannZeta s * Ŕ χ ψ s - ļ χ ψ / (s - 1)‖
        ≤ ‖riemannZeta s * Ŕ χ ψ s‖ +
          ‖ļ χ ψ / (s - 1)‖ := Ī _ _
    _ = ‖riemannZeta s‖ * ‖Ŕ χ ψ s‖ +
          ‖ļ χ ψ‖ * ‖s - 1‖⁻¹ := by
      rw [ē, ī, ė]
    _ ≤ ϊ * (Ņ * ((N : ℝ) * (M : ℝ)) ^ 4) +
          (Ņ * ((N : ℝ) * (M : ℝ)) ^ 4) * 2 := by
      apply add_le_add
      · exact Ġ (ώ s ϓ) Ϙ (Ĕ _) ϋ.le
      · exact Ġ ϐ ϑ (inv_nonneg.mpr (Ĕ _))
          (ĕ Ô.le (pow_nonneg (by positivity) _))
    _ = ((ϊ + 2) * Ņ) * ((N : ℝ) * (M : ℝ)) ^ 4 := by
      ring
def ŋ (f : ℂ → ℂ) (c : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f c / (n.factorial : ℂ)

lemma ľ0 {f : ℂ → ℂ} {c : ℂ} {R C : ℝ}
    (n : ℕ) (ύ : 0 < R) (ό : Differentiable ℂ f)
    (ώ : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ C) :
    ‖ŋ f c n‖ ≤ C / R ^ n := by
  have ϊ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    n ύ ό.diffContOnCl ώ
  have ϋ : 0 < (n.factorial : ℝ) := by positivity
  rw [ŋ, ī]
  simp only [norm_natCast]
  calc
    ‖iteratedDeriv n f c‖ / n.factorial ≤
        (n.factorial * C / R ^ n) / n.factorial :=
      (div_le_div_iff_of_pos_right ϋ).2 ϊ
    _ = C / R ^ n := by
      field_simp [Nat.factorial_ne_zero]
def ŀ {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * ŋ
    (Ł χ ψ) 2 m

lemma ļ6 {N M : ℕ} [Ć N] [Ć M]
    [Ć (N.lcm M)] (χ : Ā N) (ψ : Ā M)
    (m : ℕ) :
    ‖ŀ χ ψ m‖ =
      ‖ŋ
        (Ł χ ψ) 2 m‖ := by
  rw [ŀ, ē, norm_pow, norm_neg]
  have ϊ : ‖(1 : ℂ)‖ = 1 := by
    simpa only [Nat.cast_one] using Complex.norm_natCast 1
  rw [ϊ, one_pow, one_mul]
lemma É
    {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (χ : Ā N) (ψ : Ā M)
    (ώ : χ ≠ 1) (ύ : ψ ≠ 1) (ό : ą χ ψ ≠ 1)
    {C : ℝ} {K : ℕ}
    (ϊ : ∀ {s : ℂ}, s ∈ Ŝ →
      ‖Ł χ ψ s‖ ≤ C * ((N : ℝ) * (M : ℝ)) ^ K)
    (m : ℕ) :
    ‖ŀ χ ψ m‖ ≤
      C * ((N : ℝ) * (M : ℝ)) ^ K * (2 / 3 : ℝ) ^ m := by
  rw [ļ6]
  have ϋ := ľ0
    m (by norm_num : (0 : ℝ) < 3 / 2)
    (Ÿ χ ψ ώ ύ ό)
    (λ z hz ↦ ϊ hz)
  calc
    ‖ŋ
        (Ł χ ψ) 2 m‖
        ≤ (C * ((N : ℝ) * (M : ℝ)) ^ K) / (3 / 2 : ℝ) ^ m := ϋ
    _ = C * ((N : ℝ) * (M : ℝ)) ^ K * (2 / 3 : ℝ) ^ m := by
      rw [ė, ← inv_pow]
      norm_num
lemma Î :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ,
      ∀ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
        (χ : Ā N) (ψ : Ā M),
        χ ≠ 1 → ψ ≠ 1 → ą χ ψ ≠ 1 →
          ∀ m : ℕ, ‖ŀ χ ψ m‖ ≤
            C * ((N : ℝ) * (M : ℝ)) ^ K * (2 / 3 : ℝ) ^ m := by
  obtain ⟨C, ϑ, K, ϊ⟩ := ø
  refine ⟨C, ϑ, K, ?_⟩
  intro N M ύ ώ ό χ ψ ϐ Ϗ ϋ m
  exact É χ ψ ϐ Ϗ ϋ
    (ϊ χ ψ ϐ Ϗ ϋ) m
lemma ļ0 {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M)
    (Ϗ : ϋ ≠ 1) (ό : ϊ ≠ 1)
    (ώ : ą ϋ ϊ ≠ 1) (s : ℂ) :
    HasSum (λ m : ℕ ↦ ŀ ϋ ϊ m * (2 - s) ^ m)
      (Ł ϋ ϊ s) := by
  have h := Complex.hasSum_taylorSeries_of_entire
    (Ÿ ϋ ϊ Ϗ ό ώ) 2 s
  refine HasSum.congr_fun h (λ m ↦ ?_)
  unfold ŀ ŋ
  simp only [smul_eq_mul]
  have ύ : (s - 2) ^ m = (-1 : ℂ) ^ m * (2 - s) ^ m := by
    rw [show s - 2 = -(2 - s) by ring, neg_pow]
  rw [ύ]
  field_simp [Nat.factorial_ne_zero]
def ň {N M : ℕ}
    (ϋ : Ā N) (ϊ : Ā M) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * ŋ
    (LSeries (Ŀ ϋ ϊ)) 2 m
lemma Ó {N M : ℕ}
    (ό : Ā N) (ϋ : Ā M)
    (ϐ : ό ^ 2 = 1) (Ϗ : ϋ ^ 2 = 1) (m : ℕ) :
    0 ≤ ň ό ϋ m := by
  have ώ : LSeriesSummable (Ŀ ό ϋ) (3 / 2 : ℂ) :=
    Ų ό ϋ (by norm_num)
  have ϑ : LSeries.abscissaOfAbsConv (Ŀ ό ϋ) < (2 : ℝ) :=
    ώ.abscissaOfAbsConv_le.trans_lt (by norm_num)
  have ύ := LSeries.iteratedDeriv_alternating
    (Ê ό ϋ ϐ Ϗ) ϑ m
  have ϊ : (0 : ℂ) ≤ m.factorial := by positivity
  simpa [ň,
    ŋ, mul_div_assoc] using
      div_nonneg ύ ϊ
lemma ð {N M : ℕ}
    (ϋ : Ā N) (ϊ : Ā M)
    (ώ : ϋ ^ 2 = 1) (ύ : ϊ ^ 2 = 1) :
    (1 : ℂ) ≤ ň ϋ ϊ 0 := by
  rw [ň,
    ŋ]
  simp only [pow_zero, one_mul, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [LSeries]
  have ό : Summable (LSeries.term (Ŀ ϋ ϊ) 2) :=
    Ų ϋ ϊ (by norm_num)
  calc
    (1 : ℂ) = ∑ n ∈ {1}, LSeries.term (Ŀ ϋ ϊ) 2 n := by
      simp [LSeries.term_def, ļ4]
    _ ≤ ∑' n, LSeries.term (Ŀ ϋ ϊ) 2 n :=
      ό.sum_le_tsum {1} λ n _ ↦
        LSeries.term_nonneg (Ê ϋ ϊ ώ ύ n) 2
lemma ľ4 (ϊ : ℂ) (m : ℕ) :
    (-1 : ℂ) ^ m * ŋ
      (λ s : ℂ ↦ ϊ / (s - 1)) 2 m = ϊ := by
  rw [ŋ,
    show (λ s : ℂ ↦ ϊ / (s - 1)) = λ s : ℂ ↦ ϊ * (s - 1)⁻¹ by
      funext s
      rw [ė],
    iteratedDeriv_const_mul_field]
  simp only [iteratedDeriv_eq_iterate]
  have ό : deriv^[m] (λ s : ℂ ↦ (s - 1)⁻¹) 2 =
      (-1 : ℂ) ^ m * m.factorial := by
    have h := congrFun (iter_deriv_inv_linear_sub m (1 : ℂ) 1) 2
    norm_num at h
    simpa using h
  rw [ό]
  field_simp [Nat.factorial_ne_zero]
  have ϋ : (((-1 : ℂ) ^ m) ^ 2) = 1 := by
    rw [← pow_mul]
    simp
  rw [ϋ, one_mul]
lemma ť {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M)
    (ϖ : ϋ ≠ 1) (ϔ : ϊ ≠ 1)
    (ϕ : ą ϋ ϊ ≠ 1) (m : ℕ) :
    ň ϋ ϊ m =
      ŀ ϋ ϊ m + ļ ϋ ϊ := by
  let ό : Set ℂ := {s | 1 < s.re}
  have ϒ : IsOpen ό := isOpen_lt continuous_const Complex.continuous_re
  have ϓ : (2 : ℂ) ∈ ό := by norm_num [ό]
  have heq : ό.EqOn (LSeries (Ŀ ϋ ϊ))
      (λ s ↦ Ł ϋ ϊ s + ļ ϋ ϊ / (s - 1)) := by
    intro s ϗ
    have ϐ : s ≠ 1 := by
      intro h
      subst s
      norm_num [ό] at ϗ
    rw [ľ2 ϋ ϊ ϗ]
    change _ = Ł ϋ ϊ s + ļ ϋ ϊ / (s - 1)
    rw [ū ϋ ϊ ϐ]
    rw [Ŕ]
    ring
  have ώ := heq.iteratedDeriv_of_isOpen ϒ m ϓ
  have Ϗ : ContDiffAt ℂ m (Ł ϋ ϊ) 2 :=
    (Ÿ ϋ ϊ ϖ ϔ ϕ).contDiff.contDiffAt
  have ϑ : ContDiffAt ℂ m
      (λ s : ℂ ↦ ļ ϋ ϊ / (s - 1)) 2 := by
    fun_prop (disch := norm_num)
  change iteratedDeriv m (LSeries (Ŀ ϋ ϊ)) 2 =
    iteratedDeriv m
      (Ł ϋ ϊ +
        λ s : ℂ ↦ ļ ϋ ϊ / (s - 1)) 2 at ώ
  rw [iteratedDeriv_add Ϗ ϑ] at ώ
  rw [ň, ŀ,
    ŋ,
    ŋ, ώ]
  calc
    (-1 : ℂ) ^ m *
          ((iteratedDeriv m (Ł ϋ ϊ) 2 +
            iteratedDeriv m (λ s : ℂ ↦ ļ ϋ ϊ / (s - 1)) 2) /
            (m.factorial : ℂ)) =
        (-1 : ℂ) ^ m *
            (iteratedDeriv m (Ł ϋ ϊ) 2 / (m.factorial : ℂ)) +
          (-1 : ℂ) ^ m *
            (iteratedDeriv m (λ s : ℂ ↦ ļ ϋ ϊ / (s - 1)) 2 /
              (m.factorial : ℂ)) := by ring
    _ = (-1 : ℂ) ^ m *
          (iteratedDeriv m (Ł ϋ ϊ) 2 / (m.factorial : ℂ)) +
        ļ ϋ ϊ := by
      have ύ := ľ4 (ļ ϋ ϊ) m
      rw [ŋ] at ύ
      rw [ύ]
def ũ {N M : ℕ}
    (ό : Ā N) (ϋ : Ā M)
    (ϊ : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ ę ϊ, ň ό ϋ m * (t : ℂ) ^ m
lemma ļ5 {N M : ℕ}
    (ώ : Ā N) (ύ : Ā M)
    (ϋ : ώ ^ 2 = 1) (ϊ : ύ ^ 2 = 1)
    {ό : ℕ} (Ϗ : 0 < ό) {t : ℝ} (ϐ : 0 ≤ t) :
    (1 : ℂ) ≤ ũ ώ ύ ό t := by
  calc
    (1 : ℂ) ≤ ň ώ ύ 0 :=
      ð ώ ύ ϋ ϊ
    _ = ň ώ ύ 0 * (t : ℂ) ^ 0 := by simp
    _ ≤ ∑ m ∈ ę ό,
        ň ώ ύ m * (t : ℂ) ^ m := by
      exact Finset.single_le_sum
        (λ m _ ↦ ĕ
          (Ó ώ ύ ϋ ϊ m)
          (pow_nonneg (by exact_mod_cast ϐ) m))
        (Finset.mem_range.mpr Ϗ)
lemma Þ {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ό : Ā N) (ϋ : Ā M)
    (Ϗ : ό ≠ 1) (ύ : ϋ ≠ 1)
    (ώ : ą ό ϋ ≠ 1)
    (ϊ : ℕ) (t : ℝ) :
    (∑ m ∈ ę ϊ,
        ŀ ό ϋ m * (t : ℂ) ^ m) =
      ũ ό ϋ ϊ t -
        ļ ό ϋ * ∑ m ∈ ę ϊ, (t : ℂ) ^ m := by
  rw [ũ]
  simp_rw [ť ό ϋ Ϗ ύ ώ]
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  ring
def Ū
    (a : ℕ → ℂ) (ϊ : ℕ) (t : ℝ) : ℂ :=
  ∑' k : ℕ, a (ϊ + k) * (t : ℂ) ^ (ϊ + k)
lemma ļ2
    (a : ℕ → ℂ) {A t : ℝ} (ϊ : ℕ)
    (ϑ : 0 ≤ A) (ώ : 0 ≤ t) (ϐ : t ≤ 9 / 8)
    (Ϗ : ∀ m, ‖a m‖ ≤ A * (2 / 3 : ℝ) ^ m) :
    ‖Ū a ϊ t‖ ≤
      4 * A * (3 / 4 : ℝ) ^ ϊ := by
  have ό (k : ℕ) :
      ‖a (ϊ + k) * (t : ℂ) ^ (ϊ + k)‖ ≤
        A * (3 / 4 : ℝ) ^ (ϊ + k) := by
    rw [ē, norm_pow, Ĭ, Ē, Ę ώ]
    calc
      ‖a (ϊ + k)‖ * t ^ (ϊ + k) ≤
          (A * (2 / 3 : ℝ) ^ (ϊ + k)) * t ^ (ϊ + k) :=
        Ą (Ϗ _) (pow_nonneg ώ _)
      _ = A * ((2 / 3 : ℝ) * t) ^ (ϊ + k) := by
        rw [mul_assoc, mul_pow]
      _ ≤ A * (3 / 4 : ℝ) ^ (ϊ + k) := by
        gcongr
        nlinarith
  have ύ : HasSum (λ k : ℕ ↦ (3 / 4 : ℝ) ^ k) 4 := by
    have h := hasSum_geometric_of_norm_lt_one (ξ := (3 / 4 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  have ϋ : HasSum (λ k : ℕ ↦ A * (3 / 4 : ℝ) ^ (ϊ + k))
      (4 * A * (3 / 4 : ℝ) ^ ϊ) := by
    have h := ύ.mul_left (A * (3 / 4 : ℝ) ^ ϊ)
    simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using h
  exact tsum_of_norm_bounded ϋ ό
def Ň {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M) (s : ℂ) : ℂ :=
  riemannZeta s * Ŕ ϋ ϊ s
lemma â {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M)
    {s : ℂ} (ό : s ≠ 1) :
    Ň ϋ ϊ s =
      Ł ϋ ϊ s + ļ ϋ ϊ / (s - 1) := by
  rw [ū ϋ ϊ ό]
  unfold Ň
  ring
lemma û {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ώ : Ā N) (ύ : Ā M)
    (ϕ : ώ ≠ 1) (ϓ : ύ ≠ 1)
    (ϔ : ą ώ ύ ≠ 1)
    (ϋ : ℕ) {ϊ : ℝ} (ϒ : 0 < ϊ) :
    Ň ώ ύ (1 - ϊ) =
      ũ ώ ύ ϋ (1 + ϊ) +
        Ū (ŀ ώ ύ) ϋ (1 + ϊ) -
          ļ ώ ύ * ((1 + ϊ : ℝ) : ℂ) ^ ϋ / ϊ := by
  let s : ℂ := (1 - ϊ : ℝ)
  let t : ℝ := 1 + ϊ
  have Ϛ : s ≠ 1 := by
    intro h
    have Ϗ := congrArg Complex.re h
    dsimp [s] at Ϗ
    norm_num at Ϗ
    linarith
  have ό := ļ0 ώ ύ ϕ ϓ ϔ s
  have ϑ : Ł ώ ύ s =
      (∑ m ∈ ę ϋ, ŀ ώ ύ m * (t : ℂ) ^ m) +
        Ū (ŀ ώ ύ) ϋ t := by
    have ϐ := ό.summable.sum_add_tsum_nat_add ϋ
    rw [ό.tsum_eq] at ϐ
    have Ϙ : (2 - s : ℂ) = t := by
      dsimp [s, t]
      push_cast
      ring
    rw [Ϙ] at ϐ
    simpa only [Ū, Nat.add_comm] using ϐ.symm
  have ϗ : (1 : ℂ) - ϊ = s := by
    dsimp [s]
    push_cast
    rfl
  have ϖ : 1 + ϊ = t := rfl
  rw [ϗ, ϖ]
  rw [â ώ ύ Ϛ, ϑ]
  rw [Þ ώ ύ ϕ ϓ ϔ]
  have ϙ : (t : ℂ) ≠ 1 := by
    intro h
    have Ϗ := congrArg Complex.re h
    dsimp [t] at Ϗ
    norm_num at Ϗ
    linarith
  rw [geom_sum_eq ϙ]
  dsimp [s, t]
  push_cast
  field_simp [Ĥ ϒ.ne']
  ring
lemma õ {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϓ : ύ ^ 2 = 1) (ϒ : ό ^ 2 = 1)
    (ϟ : ύ ≠ 1) (ϝ : ό ≠ 1)
    (Ϟ : ą ύ ό ≠ 1)
    {A ϋ : ℝ} (ϡ : 0 ≤ A) (ϙ : 0 < ϋ) (ϛ : ϋ ≤ 1 / 8)
    {ϊ : ℕ} (ϖ : 0 < ϊ)
    (Ϛ : ∀ m, ‖ŀ ύ ό m‖ ≤ A * (2 / 3 : ℝ) ^ m) :
    1 - (ļ ύ ό).re * (1 + ϋ) ^ ϊ / ϋ -
        4 * A * (3 / 4 : ℝ) ^ ϊ ≤
      (Ň ύ ό (1 - ϋ)).re := by
  let partialSum := ũ ύ ό ϊ (1 + ϋ)
  let tail := Ū (ŀ ύ ό) ϊ (1 + ϋ)
  have ώ : (1 : ℂ) ≤ partialSum :=
    ļ5 ύ ό ϓ ϒ ϖ (by linarith)
  have Ϝ : 1 ≤ partialSum.re := (Complex.le_def.mp ώ).1
  have ϔ : ‖tail‖ ≤ 4 * A * (3 / 4 : ℝ) ^ ϊ :=
    ļ2 (ŀ ύ ό) ϊ ϡ
      (by linarith) (by linarith) Ϛ
  have Ϡ : -(4 * A * (3 / 4 : ℝ) ^ ϊ) ≤ tail.re := by
    exact (neg_le_neg ϔ).trans ((abs_le.mp (Complex.abs_re_le_norm tail)).1)
  have ϑ := congrArg Complex.re
    (û ύ ό ϟ ϝ Ϟ ϊ ϙ)
  have ϐ : (((1 + ϋ : ℝ) : ℂ) ^ ϊ) =
      (((1 + ϋ) ^ ϊ : ℝ) : ℂ) := by
    norm_cast
  have Ϗ : (1 : ℂ) + ϋ = ((1 + ϋ : ℝ) : ℂ) := by
    push_cast
    rfl
  have ϗ : ((1 + (ϋ : ℂ)) ^ ϊ).re = (1 + ϋ) ^ ϊ := by
    rw [Ϗ, ϐ]
    rfl
  have Ϙ : ((1 + (ϋ : ℂ)) ^ ϊ).im = 0 := by
    rw [Ϗ, ϐ]
    rfl
  have ϕ :
      (ļ ύ ό * (((1 + ϋ : ℝ) : ℂ) ^ ϊ) / ϋ).re =
        (ļ ύ ό).re * (1 + ϋ) ^ ϊ / ϋ := by
    simp
    rw [ϗ, Ϙ]
    ring
  rw [Complex.sub_re, Complex.add_re, ϕ] at ϑ
  change (Ň ύ ό (1 - ϋ)).re =
      partialSum.re + tail.re -
        (ļ ύ ό).re * (1 + ϋ) ^ ϊ / ϋ at ϑ
  linarith
lemma Û {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ϊ : Ā M)
    (ύ : ϋ ^ 2 = 1) (ό : ϊ ^ 2 = 1)
    (ϕ : ϋ ≠ 1) (ϓ : ϊ ≠ 1)
    (ϔ : ą ϋ ϊ ≠ 1) :
    0 ≤ ļ ϋ ϊ := by
  obtain ⟨C, _hC, K, ϒ⟩ := Î
  let A : ℝ := C * ((N : ℝ) * (M : ℝ)) ^ K
  have ώ : Tendsto (λ m ↦ ŀ ϋ ϊ m)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (λ m ↦ Ĕ (ŀ ϋ ϊ m))
      (λ m ↦ ϒ ϋ ϊ ϕ ϓ ϔ m) ?_
    have ϗ := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖(2 / 3 : ℝ)‖ < 1 by norm_num)
    have ϑ : Tendsto (λ _ : ℕ ↦ A) atTop (𝓝 A) := tendsto_const_nhds
    have Ϗ := ϑ.mul ϗ
    simpa [A] using Ϗ
  have ϐ : Tendsto (λ m ↦ ň ϋ ϊ m)
      atTop (𝓝 (ļ ϋ ϊ)) := by
    have ϖ : (λ m ↦ ň ϋ ϊ m) =
        λ m ↦ ŀ ϋ ϊ m + ļ ϋ ϊ := by
      funext m
      exact ť ϋ ϊ ϕ ϓ ϔ m
    rw [ϖ]
    simpa using ώ.add_const (ļ ϋ ϊ)
  exact ge_of_tendsto ϐ <| Ĝ λ m ↦
    Ó ϋ ϊ ύ ό m
def ŉ (B Q : ℝ) (K : ℕ) : ℕ :=
  ⌈4 * Ă (B * Q ^ K)⌉₊ + 1

lemma Ŀ3 {B Q : ℝ} {K : ℕ}
    (ύ : 1 ≤ B) (ϐ : 1 ≤ Q) :
    4 * Ă (B * Q ^ K) < ŉ B Q K := by
  have ό : 0 ≤ B := Į ύ
  have ϋ : 1 ≤ Q ^ K := one_le_pow₀ ϐ
  have Ϗ : 1 ≤ B * Q ^ K :=
    ύ.trans (by simpa only [mul_one] using ă ϋ ό)
  have ώ : 0 ≤ 4 * Ă (B * Q ^ K) :=
    ĕ (by norm_num) (Đ Ϗ)
  unfold ŉ
  rw [Nat.cast_add, Nat.cast_one]
  have ϊ := Nat.le_ceil (4 * Ă (B * Q ^ K))
  exact ϊ.trans_lt (lt_add_one _)
lemma Ŀ2 {B Q : ℝ} {K : ℕ}
    (ύ : 1 ≤ B) (Ϗ : 1 ≤ Q) :
    (ŉ B Q K : ℝ) <
      4 * Ă (B * Q ^ K) + 2 := by
  have ό : 0 ≤ B := Į ύ
  have ϊ : 1 ≤ Q ^ K := one_le_pow₀ Ϗ
  have ώ : 1 ≤ B * Q ^ K :=
    ύ.trans (by simpa only [mul_one] using ă ϊ ό)
  have ϋ : 0 ≤ 4 * Ă (B * Q ^ K) :=
    ĕ (by norm_num) (Đ ώ)
  unfold ŉ
  rw [Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one ϋ]
lemma Ŀ7 {B Q ϊ : ℝ} {K : ℕ}
    (Ϛ : 1 ≤ B) (Ϝ : 1 ≤ Q) (ώ : 0 ≤ ϊ) (ϛ : ϊ ≤ 1 / 8) :
    (1 + ϊ) ^ ŉ B Q K ≤
      Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) := by
  let ϋ := ŉ B Q K
  let X := B * Q ^ K
  have ϝ : 0 ≤ B := Į Ϛ
  have ϐ : 0 ≤ Q := Į Ϝ
  have ϖ : 0 < Q := ĭ Ϝ
  have ϕ : 0 < X := mul_pos (ĭ Ϛ) (pow_pos ϖ K)
  have Ϗ := Ŀ2 (K := K) Ϛ Ϝ
  have Ϙ : (ϋ : ℝ) * ϊ ≤
      (4 * Ă X + 2) * ϊ :=
    Ą Ϗ.le ώ
  have ό : (ϋ : ℝ) * ϊ ≤ 4 * ϊ * Ă X + 2 := by
    calc
      (ϋ : ℝ) * ϊ ≤ (4 * Ă X + 2) * ϊ := Ϙ
      _ ≤ 4 * ϊ * Ă X + 2 := by nlinarith
  have ϔ : 1 + ϊ ≤ Real.exp ϊ := by
    simpa only [add_comm] using Real.add_one_le_exp ϊ
  have ϑ : 0 ≤ 1 + ϊ := by linarith
  have ϗ : (1 + ϊ) ^ ϋ ≤ (Real.exp ϊ) ^ ϋ := by
    exact pow_le_pow_left₀ ϑ ϔ ϋ
  calc
    (1 + ϊ) ^ ϋ ≤ (Real.exp ϊ) ^ ϋ := ϗ
    _ = Real.exp ((ϋ : ℝ) * ϊ) := by
      rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (4 * ϊ * Ă X + 2) := Real.exp_le_exp.mpr ό
    _ = Real.exp 2 * X ^ (4 * ϊ) := by
      rw [Real.exp_add, Real.rpow_def_of_pos ϕ]
      have ϙ : 4 * ϊ * Ă X = Ă X * (4 * ϊ) := by ring
      rw [ϙ]
      ring
    _ ≤ Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) := by
      have ϓ : B ^ (4 * ϊ) ≤ B := by
        simpa only [Real.rpow_one] using
          Č Ϛ (by nlinarith : 4 * ϊ ≤ 1)
      have ϒ : (Q ^ K) ^ (4 * ϊ) = Q ^ ((4 * K : ℝ) * ϊ) := by
        calc
          (Q ^ K) ^ (4 * ϊ) = (Q ^ (4 * ϊ)) ^ K :=
            (Real.rpow_pow_comm ϐ (4 * ϊ) K).symm
          _ = Q ^ ((4 * ϊ) * K) :=
            (Real.rpow_mul_natCast ϐ (4 * ϊ) K).symm
          _ = Q ^ ((4 * K : ℝ) * ϊ) := by
            congr 1
            ring
      dsimp [X]
      rw [Real.mul_rpow ϝ (pow_nonneg ϐ K), ϒ]
      have ύ : 0 ≤ Q ^ ((4 * K : ℝ) * ϊ) := Ď ϐ _
      calc
        Real.exp 2 * (B ^ (4 * ϊ) * Q ^ ((4 * K : ℝ) * ϊ)) ≤
            Real.exp 2 * (B * Q ^ ((4 * K : ℝ) * ϊ)) :=
          ă
            (Ą ϓ ύ) (Real.exp_nonneg 2)
        _ = Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) := by ring
lemma Ŀ0 {A B Q : ℝ} {K : ℕ}
    (Ϙ : 0 ≤ A) (ϗ : 1 ≤ B) (ϙ : 8 * A ≤ B) (ϖ : 1 ≤ Q) :
    4 * A * Q ^ K * (3 / 4 : ℝ) ^ ŉ B Q K < 1 / 2 := by
  let ϊ := ŉ B Q K
  let X := B * Q ^ K
  have ώ : 0 < B := ĭ ϗ
  have ϒ : 0 < Q := ĭ ϖ
  have ϋ : 0 < Q ^ K := pow_pos ϒ K
  have ϑ : 0 < X := mul_pos ώ ϋ
  have ϐ : Ă (3 / 4 : ℝ) ≤ -1 / 4 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (3 / 4 : ℝ) by norm_num)
    norm_num at h ⊢
    exact h
  have ϕ : 4 * Ă X < (ϊ : ℝ) := by
    exact Ŀ3 ϗ ϖ
  have ύ : 0 ≤ (ϊ : ℝ) := by positivity
  have ό : Ă (3 / 4 : ℝ) * (ϊ : ℝ) < -Ă X := by
    calc
      Ă (3 / 4 : ℝ) * (ϊ : ℝ) ≤
          (-1 / 4 : ℝ) * (ϊ : ℝ) :=
        Ą ϐ ύ
      _ < -Ă X := by nlinarith
  have ϔ : (3 / 4 : ℝ) ^ ϊ < 1 / X := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    have h := Real.exp_lt_exp.mpr ό
    rw [Real.exp_neg, Real.exp_log ϑ] at h
    simpa only [inv_eq_one_div] using h
  rcases Ϙ.eq_or_lt with rfl | ϓ
  · norm_num
  · have Ϗ : 0 < 4 * A * Q ^ K := mul_pos (mul_pos (by norm_num) ϓ) ϋ
    calc
      4 * A * Q ^ K * (3 / 4 : ℝ) ^ ϊ <
          4 * A * Q ^ K * (1 / X) := mul_lt_mul_of_pos_left ϔ Ϗ
      _ = 4 * A / B := by
        dsimp [X]
        field_simp
      _ ≤ 1 / 2 := by
        rw [div_le_iff₀ ώ]
        nlinarith
lemma Ŀ5 {A B Q ϊ : ℝ} {K : ℕ}
    (ϐ : 0 ≤ A) (Ϗ : 1 ≤ B) (ύ : 8 * A ≤ B) (ώ : 1 ≤ Q)
    (ϋ : 0 ≤ ϊ) (ό : ϊ ≤ 1 / 8) :
    4 * A * Q ^ K * (3 / 4 : ℝ) ^ ŉ B Q K < 1 / 2 ∧
      (1 + ϊ) ^ ŉ B Q K ≤
        Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) :=
  ⟨Ŀ0 ϐ Ϗ ύ ώ,
    Ŀ7 Ϗ ώ ϋ ό⟩
lemma à {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϑ : ύ ^ 2 = 1) (ϐ : ό ^ 2 = 1)
    (Ϝ : ύ ≠ 1) (Ϛ : ό ≠ 1)
    (ϛ : ą ύ ό ≠ 1)
    {C B Q ϊ : ℝ} {K : ℕ}
    (Ϣ : 0 < C) (ϣ : 1 ≤ B) (Ϟ : 8 * C ≤ B) (ϡ : 1 ≤ Q)
    (ϓ : 0 < ϊ) (Ϗ : ϊ ≤ 1 / 8)
    (ϙ : ∀ m, ‖ŀ ύ ό m‖ ≤
      C * Q ^ K * (2 / 3 : ℝ) ^ m)
    (Ϙ : 2 * (Real.exp 2 * B) * (ļ ύ ό).re *
      Q ^ ((4 * K : ℝ) * ϊ) < ϊ) :
    0 < (Ň ύ ό (1 - ϊ)).re := by
  let ϋ := ŉ B Q K
  have ϗ : 0 < ϋ := by
    dsimp [ϋ, ŉ]
    omega
  have ϖ := Û ύ ό ϑ ϐ Ϝ Ϛ ϛ
  have ϕ : 0 ≤ (ļ ύ ό).re :=
    (Complex.le_def.mp ϖ).1
  have ώ := Ŀ5 (K := K)
    Ϣ.le ϣ Ϟ ϡ ϓ.le Ϗ
  have ϟ : 4 * (C * Q ^ K) * (3 / 4 : ℝ) ^ ϋ < 1 / 2 := by
    simpa only [mul_assoc] using ώ.1
  have ϔ : (1 + ϊ) ^ ϋ ≤
      Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ) := ώ.2
  have ϒ :
      (ļ ύ ό).re * (1 + ϊ) ^ ϋ ≤
        (ļ ύ ό).re *
          (Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ)) :=
    ă ϔ ϕ
  have Ϡ :
      (ļ ύ ό).re * (1 + ϊ) ^ ϋ / ϊ < 1 / 2 := by
    calc
      (ļ ύ ό).re * (1 + ϊ) ^ ϋ / ϊ ≤
          (ļ ύ ό).re *
            (Real.exp 2 * B * Q ^ ((4 * K : ℝ) * ϊ)) / ϊ :=
        Ķ ϒ ϓ.le
      _ < 1 / 2 := by
        rw [div_lt_iff₀ ϓ]
        ring_nf at Ϙ ⊢
        linarith
  have ϝ := õ ύ ό ϑ ϐ
    Ϝ Ϛ ϛ (ĕ Ϣ.le (pow_nonneg (Į ϡ) K))
    ϓ Ϗ ϗ ϙ
  linarith
lemma ŀ5 :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
      ∀ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
        (ύ : Ā N) (ό : Ā M),
        ύ ^ 2 = 1 → ό ^ 2 = 1 → ύ ≠ 1 → ό ≠ 1 →
          ą ύ ό ≠ 1 →
          ∀ s : ℝ, 7 / 8 ≤ s → s < 1 →
            C * ‖ļ ύ ό‖ <
              (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) →
              0 < (Ň ύ ό s).re := by
  obtain ⟨C0, Ϥ, K, ϝ⟩ := Î
  let B : ℝ := max 1 (8 * C0)
  have Ϩ : 1 ≤ B := le_max_left _ _
  have Ϡ : 8 * C0 ≤ B := le_max_right _ _
  have ϟ : 0 < B := ĭ Ϩ
  refine ⟨2 * (Real.exp 2 * B), mul_pos (by norm_num) (mul_pos (Real.exp_pos 2) ϟ),
    4 * K, ?_⟩
  intro N M ϥ Ϧ ϡ ύ ό Ϗ ώ ϗ ϕ ϖ s Ϣ ϙ ϛ
  let Q : ℝ := (N : ℝ) * (M : ℝ)
  let ϊ : ℝ := 1 - s
  have Ϝ : 0 < ϊ := sub_pos.mpr ϙ
  have ϒ : ϊ ≤ 1 / 8 := by
    dsimp [ϊ]
    linarith
  have ϩ : (1 : ℝ) ≤ N := by exact_mod_cast Ė N
  have Ϫ : (1 : ℝ) ≤ M := by exact_mod_cast Ė M
  have ϧ : 1 ≤ Q := by
    dsimp [Q]
    nlinarith [Ġ ϩ Ϫ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ N)]
  have Ϙ : 0 < Q := ĭ ϧ
  have ϣ : 0 ≤ Q := Ϙ.le
  have ϔ := Û ύ ό Ϗ ώ ϗ ϕ ϖ
  have ϋ := Complex.le_def.mp ϔ
  have ϑ : ‖ļ ύ ό‖ =
      (ļ ύ ό).re := by
    have Ϟ := Complex.abs_re_eq_norm.mpr ϋ.2.symm
    rw [Ę ϋ.1] at Ϟ
    exact Ϟ.symm
  have ϐ :
      2 * (Real.exp 2 * B) * (ļ ύ ό).re *
        Q ^ ((4 * K : ℝ) * ϊ) < ϊ := by
    have hsmall' : 2 * (Real.exp 2 * B) * (ļ ύ ό).re <
        ϊ * Q ^ (-((4 * K : ℝ) * ϊ)) := by
      simpa [Q, ϊ, ϑ] using ϛ
    have Ϛ : 0 < Q ^ ((4 * K : ℝ) * ϊ) := ċ Ϙ _
    calc
      2 * (Real.exp 2 * B) * (ļ ύ ό).re *
          Q ^ ((4 * K : ℝ) * ϊ) <
        (ϊ * Q ^ (-((4 * K : ℝ) * ϊ))) *
          Q ^ ((4 * K : ℝ) * ϊ) :=
        mul_lt_mul_of_pos_right hsmall' Ϛ
      _ = ϊ := by
        rw [Real.rpow_neg ϣ]
        field_simp
  have ϓ := à ύ ό Ϗ ώ
    ϗ ϕ ϖ Ϥ Ϩ Ϡ ϧ Ϝ ϒ
    (λ m ↦ by simpa [Q, mul_assoc] using ϝ ύ ό ϗ ϕ ϖ m) ϐ
  simpa [ϊ] using ϓ
def Á (C : ℝ) (D : ℕ) : Prop :=
  0 < C ∧
    ∀ {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
      (chi : Ā N) (psi : Ā M),
      chi ^ 2 = 1 → psi ^ 2 = 1 → chi ≠ 1 → psi ≠ 1 →
        ą chi psi ≠ 1 →
        ∀ s : ℝ, 7 / 8 ≤ s → s < 1 →
          C * ‖ļ chi psi‖ <
            (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) →
            0 < (Ň chi psi s).re

lemma Ľ6 :
    ∃ C : ℝ, ∃ D : ℕ, Á C D := by
  obtain ⟨C, ϋ, D, ϊ⟩ := ŀ5
  exact ⟨C, D, ϋ, ϊ⟩
lemma ì {C : ℝ} {D : ℕ}
    (ϑ : Á C D)
    {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϋ : ύ ^ 2 = 1) (ϊ : ό ^ 2 = 1)
    (ϕ : ύ ≠ 1) (ϓ : ό ≠ 1)
    (ϔ : ą ύ ό ≠ 1)
    {s : ℝ} (Ϗ : 7 / 8 ≤ s) (ώ : s < 1)
    (ϖ : (Ň ύ ό s).re ≤ 0) :
    (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) ≤
      C * ‖ļ ύ ό‖ := by
  apply le_of_not_gt
  intro ϐ
  have ϒ := ϑ.2 ύ ό ϋ ϊ ϕ ϓ ϔ
    s Ϗ ώ ϐ
  linarith
lemma ü {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ό : Ā N) (ϊ : Ā M)
    (ϑ : ό ≠ 1) (ϐ : ą ό ϊ ≠ 1) :
    ‖ļ ό ϊ‖ ≤
      ł ^ 2 * (1 + Ă N) *
        (1 + Ă (N.lcm M)) * ‖ϊ.LFunction 1‖ := by
  have ώ := æ ό ϑ
  have ύ := æ (ą ό ϊ) ϐ
  have ϒ : (1 : ℝ) ≤ N := by exact_mod_cast Ė N
  have Ϗ : 0 ≤ 1 + Ă N := by linarith [Đ ϒ]
  have ϋ : 0 ≤
      (ł * (1 + Ă N)) * ‖ϊ.LFunction 1‖ :=
    ĕ (ĕ ų.le Ϗ) (Ĕ _)
  rw [ļ, ē, ē]
  calc
    ‖ό.LFunction 1‖ * ‖ϊ.LFunction 1‖ *
        ‖(ą ό ϊ).LFunction 1‖ ≤
      (ł * (1 + Ă N)) *
        ‖ϊ.LFunction 1‖ *
          (ł * (1 + Ă (N.lcm M))) := by
      exact Ġ (Ą ώ (Ĕ _)) ύ
        (Ĕ _) ϋ
    _ = ł ^ 2 * (1 + Ă N) *
        (1 + Ă (N.lcm M)) * ‖ϊ.LFunction 1‖ := by ring
lemma Ŀ4 {C : ℝ} {D : ℕ}
    (ώ : Á C D)
    {N M : ℕ} [Ć N] [Ć M] [Ć (N.lcm M)]
    (ύ : Ā N) (ό : Ā M)
    (ϋ : ύ ^ 2 = 1) (ϊ : ό ^ 2 = 1)
    (ϓ : ύ ≠ 1) (ϔ : ό ≠ 1)
    (ϒ : ą ύ ό ≠ 1)
    {s : ℝ} (ϐ : 7 / 8 ≤ s) (Ϗ : s < 1)
    (ϑ : (Ň ύ ό s).re ≤ 0) :
    (1 - s) * ((N : ℝ) * (M : ℝ)) ^ (-(D : ℝ) * (1 - s)) ≤
      C * (ł ^ 2 * (1 + Ă N) *
        (1 + Ă (N.lcm M)) * ‖ό.LFunction 1‖) := by
  exact (ì ώ ύ ό ϋ ϊ
    ϓ ϔ ϒ ϐ Ϗ ϑ).trans
      (ă (ü ύ ό ϓ ϒ)
        ώ.1.le)
def Ŗ
    (C : ℝ) (N : ℕ) (ϊ : ℝ) : ℝ :=
  C * ł ^ 2 * (1 + Ă N) * (1 + ϊ⁻¹)
lemma Ï {C ϊ : ℝ} {N : ℕ}
    (ϐ : 0 < C) (Ϗ : 0 < N) (ό : 0 < ϊ) :
    0 < Ŗ C N ϊ := by
  have ύ : (1 : ℝ) ≤ N := by exact_mod_cast Ϗ
  have ώ : 0 < 1 + Ă N := by
    linarith [Đ ύ]
  have ϋ : 0 < 1 + ϊ⁻¹ := by
    have : 0 < ϊ⁻¹ := inv_pos.mpr ό
    linarith
  unfold Ŗ
  exact mul_pos (mul_pos (mul_pos ϐ (pow_pos ų 2)) ώ)
    ϋ
def Ř
    (C ϊ s : ℝ) (N : ℕ) : ℝ :=
  ((1 - s) / Ŗ C N (ϊ / 2)) *
    (N : ℝ) ^ (-ϊ)
lemma ļ9 {C ϊ s : ℝ} {N : ℕ}
    (Ϗ : 0 < C) (ό : 0 < ϊ) (ύ : 0 < N) (ώ : s < 1) :
    0 < Ř C ϊ s N := by
  have ϋ := Ï Ϗ ύ
    (div_pos ό zero_lt_two)
  unfold Ř
  exact mul_pos (div_pos (sub_pos.mpr ώ) ϋ)
    (ċ (by exact_mod_cast ύ) (-ϊ))
lemma ľ5 {x ϊ : ℝ}
    (ώ : 1 ≤ x) (ϋ : 0 < ϊ) :
    1 + Ă x ≤ (1 + ϊ⁻¹) * x ^ ϊ := by
  have ό : 1 ≤ x ^ ϊ := by
    simpa using ķ zero_le_one ώ ϋ.le
  have ύ := Real.log_le_rpow_div (Į ώ) ϋ
  calc
    1 + Ă x ≤ x ^ ϊ + x ^ ϊ / ϊ := add_le_add ό ύ
    _ = (1 + ϊ⁻¹) * x ^ ϊ := by
      rw [ė]
      ring
lemma Ľ5 {N M : ℕ}
    (ϑ : 0 < N) (ϒ : 0 < M) {ϊ : ℝ} (ώ : 0 < ϊ) :
    1 + Ă (N.lcm M) ≤
      (1 + ϊ⁻¹) * ((N : ℝ) * (M : ℝ)) ^ ϊ := by
  have Ϗ : 0 < N * M := Nat.mul_pos ϑ ϒ
  have ό : N.lcm M ≤ N * M :=
    Nat.le_of_dvd Ϗ (Nat.lcm_dvd_mul N M)
  have ϐ : (0 : ℝ) < N.lcm M := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero ϑ.ne' ϒ.ne')
  have ύ : (N.lcm M : ℝ) ≤ (N * M : ℕ) := by
    exact_mod_cast ό
  have ϋ : (1 : ℝ) ≤ (N * M : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Ϗ.ne'
  calc
    1 + Ă (N.lcm M) ≤ 1 + Ă (N * M : ℕ) := by
      simpa [add_comm] using add_le_add_left (đ ϐ ύ) 1
    _ ≤ (1 + ϊ⁻¹) * (N * M : ℕ) ^ ϊ :=
      ľ5 ϋ ώ
    _ = (1 + ϊ⁻¹) * ((N : ℝ) * (M : ℝ)) ^ ϊ := by
      norm_num
lemma ľ9 {prefactor ό base ϊ ϋ ώ value : ℝ}
    (ϑ : 0 < prefactor) (ϔ : 0 < ό) (ϖ : 1 ≤ base)
    (Ϙ : ϊ + ϋ ≤ ώ)
    (ϒ : prefactor * base ^ (-ϊ) ≤
      ό * base ^ ϋ * value) :
    (prefactor / ό) * base ^ (-ώ) ≤ value := by
  have ύ : 0 < base := ĭ ϖ
  have ϐ : 0 < base ^ ϋ := ċ ύ ϋ
  have Ϗ : 0 < ό * base ^ ϋ := mul_pos ϔ ϐ
  have ϕ :
      (prefactor * base ^ (-ϊ)) / (ό * base ^ ϋ) ≤ value := by
    rw [div_le_iff₀ Ϗ]
    simpa [mul_assoc, mul_comm, mul_left_comm] using ϒ
  have ϓ :
      (prefactor * base ^ (-ϊ)) / (ό * base ^ ϋ) =
        (prefactor / ό) * base ^ (-(ϊ + ϋ)) := by
    rw [show -(ϊ + ϋ) = -ϊ + -ϋ by ring,
      ď ύ, Real.rpow_neg ύ.le]
    field_simp
    rw [← ď ύ]
    norm_num
  have ϗ : base ^ (-ώ) ≤ base ^ (-(ϊ + ϋ)) :=
    Č ϖ (by linarith)
  calc
    (prefactor / ό) * base ^ (-ώ) ≤
        (prefactor / ό) * base ^ (-(ϊ + ϋ)) :=
      ă ϗ (div_nonneg ϑ.le ϔ.le)
    _ = (prefactor * base ^ (-ϊ)) / (ό * base ^ ϋ) :=
      ϓ.symm
    _ ≤ value := ϕ
lemma ļ7 (s : ℝ) : (riemannZeta s).im = 0 := by
  have ϊ := riemannZeta_conj (s : ℂ)
  have ϋ := congrArg Complex.im ϊ
  simp at ϋ
  linarith
lemma Ľ7 :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ s : ℝ, 1 - eta < s → s < 1 → (riemannZeta s).re < 0 := by
  have ώ : Tendsto (λ s : ℝ ↦ (s : ℂ))
      (nhdsWithin 1 (Iio 1)) (nhdsWithin 1 ({1}ᶜ : Set ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left inf_le_left
    · filter_upwards [self_mem_nhdsWithin] with s ϔ
      have ϑ : s ≠ 1 := ne_of_lt (Set.mem_Iio.mp ϔ)
      change (s : ℂ) ≠ 1
      exact_mod_cast ϑ
  have ό : Tendsto
      (λ s : ℝ ↦ (((s : ℂ) - 1) * riemannZeta s).re)
      (nhdsWithin 1 (Iio 1)) (nhds 1) := by
    convert Complex.continuous_re.continuousAt.tendsto.comp
      (riemannZeta_residue_one.comp ώ) using 1 <;>
        simp [Function.comp_def]
  have ϊ : ∀ᶠ s : ℝ in nhdsWithin 1 (Iio 1),
      0 < (((s : ℂ) - 1) * riemannZeta s).re :=
    ό (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨eta, ϒ, ϐ⟩ := Metric.mem_nhdsWithin_iff.mp ϊ
  refine ⟨eta, ϒ, ?_⟩
  intro s ϓ ϋ
  have Ϗ : dist s 1 < eta := by
    rw [Real.dist_eq]
    rw [abs_of_nonpos (sub_nonpos.mpr ϋ.le)]
    linarith
  have ύ : 0 < (((s : ℂ) - 1) * riemannZeta s).re :=
    ϐ ⟨Ϗ, ϋ⟩
  have ϕ := ļ7 s
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
    Complex.sub_im, Complex.ofReal_im, Complex.one_im, zero_mul,
    sub_zero] at ύ
  nlinarith
lemma Ľ2 {ϊ : ℝ}
    (Ϗ : 7 / 8 ≤ ϊ) (ώ : ϊ < 1) :
    ∃ s : ℝ, ϊ ≤ s ∧ 7 / 8 ≤ s ∧ s < 1 ∧ (riemannZeta s).re < 0 := by
  obtain ⟨eta, ϒ, ϐ⟩ := Ľ7
  let s := max ϊ (1 - eta / 2)
  have ό : ϊ ≤ s := le_max_left _ _
  have ύ : 7 / 8 ≤ s := Ϗ.trans ό
  have ϋ : s < 1 := by
    apply max_lt ώ
    linarith
  have ϑ : 1 - eta < s := by
    have : 1 - eta < 1 - eta / 2 := by linarith
    exact this.trans_le (le_max_right _ _)
  exact ⟨s, ό, ύ, ϋ, ϐ s ϑ ϋ⟩
lemma Œ {s : ℝ} (ϊ : 7 / 8 ≤ s)
    (ό : s ≤ 1) : (s : ℂ) ∈ Ō := by
  rw [Ō, Metric.mem_ball, Complex.dist_eq]
  have ϋ : s - 2 ≤ 0 := by linarith
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub,
    Ĭ, Ē,
    abs_of_nonpos ϋ]
  norm_num at ϊ ⊢
  linarith
lemma ý {N : ℕ} [Ć N]
    (ό : Ā N) (ϊ : ό ^ 2 = 1)
    (k : ℕ) (s : ℝ) : (Ö ό k s).im = 0 := by
  unfold Ö H.ņ
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro j Ϗ
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr ϊ j with ϋ | ύ | ώ
  · simp [ϋ]
  · rw [ύ, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Ğ (k * N + j.val),
      ← Complex.ofReal_cpow (Nat.cast_nonneg (k * N + j.val)) (-s)]
    simp
  · rw [ώ, show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by norm_num,
      ← Ğ (k * N + j.val),
      ← Complex.ofReal_cpow (Nat.cast_nonneg (k * N + j.val)) (-s)]
    simp
lemma œ {N : ℕ} [Ć N]
    (ϋ : Ā N) (ϊ : ϋ ^ 2 = 1) (ό : ϋ ≠ 1)
    {s : ℝ} (ώ : (s : ℂ) ∈ Ō) :
    (ϋ.LFunction s).im = 0 := by
  have ύ : Summable (λ k : ℕ ↦ Ö ϋ k s) := by
    apply Summable.of_norm
    exact (Ë N).of_nonneg_of_le
      (λ k ↦ Ĕ _) λ k ↦ Ñ ϋ ό k ώ
  rw [Æ ϋ ό ώ]
  unfold ÿ H.ō
  rw [Complex.im_tsum ύ]
  convert tsum_zero with k
  exact ý ϋ ϊ k s
lemma ţ {N : ℕ} [Ć N]
    (ό : Ā N) (ϊ : ό ^ 2 = 1) (Ϗ : ό ≠ 1)
    {s : ℝ} (ύ : 7 / 8 ≤ s) (ϋ : s < 1)
    (ώ : ∀ t : ℝ, s ≤ t → t ≤ 1 → ό.LFunction t ≠ 0) :
    0 < (ό.LFunction s).re := by
  let f : ℝ → ℝ := λ t ↦ (ό.LFunction t).re
  have ϓ : Continuous f := by
    exact Complex.continuous_re.comp
      ((ό.differentiable_LFunction Ϗ).continuous.comp Complex.continuous_ofReal)
  have ϔ : 0 < f 1 := Ţ ό ϊ Ϗ
  by_contra hnot
  have ϖ := œ ό ϊ Ϗ
    (Œ ύ ϋ.le)
  have ϑ : f s ≠ 0 := by
    intro ϙ
    apply ώ s le_rfl ϋ.le
    apply Complex.ext
    · simpa [f] using ϙ
    · simpa using ϖ
  have ϒ : f s < 0 := lt_of_le_of_ne (le_of_not_gt hnot) ϑ
  have ϐ : 0 ∈ Icc (f s) (f 1) := ⟨ϒ.le, ϔ.le⟩
  obtain ⟨t, ϗ, Ϙ⟩ := intermediate_value_Icc ϋ.le ϓ.continuousOn ϐ
  have ϕ := œ ό ϊ Ϗ
    (Œ (ύ.trans ϗ.1) ϗ.2)
  apply ώ t ϗ.1 ϗ.2
  apply Complex.ext
  · simpa [f] using Ϙ
  · simpa using ϕ
lemma Ð {N : ℕ} [Ć N]
    (ώ : Ā N) [Ć ώ.conductor]
    (ύ : ώ ^ 2 = 1) (ϕ : ώ ≠ 1)
    {s : ℝ} (ϓ : 7 / 8 ≤ s) (ϒ : s < 1)
    (ϔ : ∀ t : ℝ, s ≤ t → t ≤ 1 →
      ώ.primitiveCharacter.LFunction t ≠ 0) :
    0 < (ώ.LFunction s).re := by
  have ϋ := Ű ώ ϕ
  have ϊ := Ž ώ ύ
  have Ϗ := ţ ώ.primitiveCharacter
    ϊ ϋ ϓ ϒ ϔ
  have ϑ := Ľ3 ώ ύ
    (show 0 < s by linarith)
  have ό := Complex.lt_def.mp ϑ
  have ϐ := œ ώ.primitiveCharacter
    ϊ ϋ
    (Œ ϓ ϒ.le)
  rw [ë ώ ϕ, Complex.mul_re]
  rw [ϐ]
  norm_num
  exact mul_pos Ϗ (by simpa using ό.1)
lemma ú {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (Ϗ : Ā N) (ώ : Ā M)
    (ϋ : Ϗ ^ 2 = 1) (ϊ : ώ ^ 2 = 1)
    (ϗ : Ne Ϗ 1) (ϕ : Ne ώ 1)
    (ϖ : Ne (ą Ϗ ώ) 1)
    {s : ℝ} (ύ : 7 / 8 ≤ s) (ό : s < 1) :
    (Ň Ϗ ώ s).re =
      (riemannZeta s).re * (Ϗ.LFunction s).re * (ώ.LFunction s).re *
        ((ą Ϗ ώ).LFunction s).re := by
  have ϐ := ó Ϗ ώ ϋ ϊ
  have ϑ := ļ7 s
  have ϔ := œ Ϗ ϋ ϗ
    (Œ ύ ό.le)
  have ϒ := œ ώ ϊ ϕ
    (Œ ύ ό.le)
  have ϓ := œ (ą Ϗ ώ)
    ϐ ϖ (Œ ύ ό.le)
  simp only [Ň, Ŕ, Complex.mul_re, Complex.mul_im,
    ϑ, ϔ, ϒ, ϓ, mul_zero, zero_mul, add_zero, sub_zero]
  ring
def ő (s : ℝ) : Prop :=
  ∀ (N : ℕ) [Ć N] (chi : Ā N),
    DirichletCharacter.IsPrimitive chi → chi ^ 2 = 1 → Ne chi 1 ->
      ∀ t : ℝ, s ≤ t → t ≤ 1 → Ne (chi.LFunction t) 0

lemma ő.mono {ό s : ℝ}
    (ϋ : ő ό) (h : ό ≤ s) :
    ő s := by
  intro N _ ϐ ϊ ύ Ϗ t ώ ϑ
  exact ϋ N ϐ ϊ ύ Ϗ t (h.trans ώ) ϑ
lemma á {N M : ℕ}
    [Ć N] [Ć M] [Ć (N.lcm M)]
    (ϋ : Ā N) (ό : Ā M)
    {s : ℝ} (ϊ : ϋ.LFunction s = 0) :
    (Ň ϋ ό s).re ≤ 0 := by
  simp [Ň, Ŕ, ϊ]
lemma È {M : ℕ}
    [Ć M] [Ć ((4 : ℕ).lcm M)]
    (ϋ : Ā M)
    (ό : DirichletCharacter.IsPrimitive ϋ)
    (ϊ : ϋ ^ 2 = 1) (ϗ : Ne ϋ 1)
    (ϝ : 4 < M) {s : ℝ} (ϑ : 7 / 8 ≤ s) (ϐ : s < 1)
    (Ϝ : (riemannZeta s).re < 0)
    (Ϗ : ő s) :
    (Ň ľ ϋ s).re ≤ 0 := by
  have ϛ : Ne 4 M := Ne.symm (Nat.ne_of_gt ϝ)
  have Ϙ := ŵ ľ ϋ
    ŧ ό ϛ
  have ϓ := ó ľ ϋ
    Š ϊ
  have ϔ := Ϗ 4 ľ
    ŧ Š
      ŗ
  have ϖ := ţ ľ
    Š ŗ ϑ ϐ ϔ
  have ϕ := Ϗ M ϋ ό ϊ ϗ
  have ϙ := ţ ϋ ϊ ϗ
    ϑ ϐ ϕ
  let _ : Ć (ą ľ ϋ).conductor :=
    ⟨(ą ľ ϋ).conductor_ne_zero⟩
  have ύ := Ž
    (ą ľ ϋ) ϓ
  have ϒ := Ű
    (ą ľ ϋ) Ϙ
  have ώ := Ϗ
    (ą ľ ϋ).conductor
    (ą ľ ϋ).primitiveCharacter
    (ą ľ ϋ).primitiveCharacter_isPrimitive
    ύ ϒ
  have Ϛ := Ð
    (ą ľ ϋ) ϓ Ϙ
      ϑ ϐ ώ
  rw [ú ľ ϋ
    Š ϊ ŗ ϗ Ϙ
      ϑ ϐ]
  exact (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos Ϝ ϖ) ϙ)
      Ϛ).le
def ŀ4 (ϋ : ℝ) (N : ℕ) (ϊ : Ā N)
    (s : ℝ) : Prop :=
  0 < N ∧ DirichletCharacter.IsPrimitive ϊ ∧ ϊ ^ 2 = 1 ∧ Ne ϊ 1 ∧
    ϋ ≤ s ∧ 7 / 8 ≤ s ∧ s < 1 ∧
      ∀ (M : ℕ) [Ć N] [Ć M] [Ć (N.lcm M)]
        (psi : Ā M), N < M ->
          DirichletCharacter.IsPrimitive psi → psi ^ 2 = 1 → Ne psi 1 ->
            (Ň ϊ psi s).re ≤ 0
lemma ŀ6 {ώ : ℝ}
    (ϔ : 7 / 8 ≤ ώ) (ϗ : ώ < 1) :
    ∃ (N : ℕ) (ϕ : Ā N) (s : ℝ),
      ŀ4 ώ N ϕ s := by
  by_cases ϊ : ő ώ
  · obtain ⟨s, ϋ, Ϗ, ό, Ϛ⟩ :=
      Ľ2 ϔ ϗ
    have ϐ := ϊ.mono ϋ
    refine ⟨4, ľ, s, ?_⟩
    refine ⟨by norm_num, ŧ,
      Š, ŗ,
      ϋ, Ϗ, ό, ?_⟩
    intro M _ _ _ ϙ ϟ ύ ϑ Ϝ
    exact È ϙ ύ
      ϑ Ϝ ϟ Ϗ ό Ϛ ϐ
  · rw [ő] at ϊ
    push Not at ϊ
    obtain ⟨N, Ϟ, ϕ, ϒ, ϓ, Ϙ, s,
      ϋ, ϛ, ϖ⟩ := ϊ
    let _ : Ć N := Ϟ
    have ό : s < 1 := by
      apply lt_of_le_of_ne ϛ
      intro ϝ
      apply ϕ.LFunction_apply_one_ne_zero Ϙ
      simpa [ϝ] using ϖ
    refine ⟨N, ϕ, s, ?_⟩
    refine ⟨Ė N, ϒ, ϓ, Ϙ,
      ϋ, ϔ.trans ϋ, ό, ?_⟩
    intro M _ _ _ ϙ _ _ _ _
    exact á ϕ ϙ ϖ
lemma Ľ4 {C ϋ : ℝ} {D N : ℕ}
    {Ϥ : Ā N} {s : ℝ}
    (ϖ : Á C D) (Ϝ : 0 < ϋ)
    (ϥ : ŀ4 (Í ϋ D) N Ϥ s) :
    ∀ (M : ℕ) [Ć M] [Ć (N.lcm M)]
      (Ϗ : Ā M), N < M ->
        DirichletCharacter.IsPrimitive Ϗ → Ϗ ^ 2 = 1 → Ne Ϗ 1 ->
          Ř C ϋ s N * (M : ℝ) ^ (-ϋ) ≤
            (Ϗ.LFunction 1).re := by
  obtain ⟨Ϩ, ϐ, ϔ, Ϭ, Ϡ,
    ϝ, ϒ, ϑ⟩ := ϥ
  let _ : Ć N := ⟨Ϩ.ne'⟩
  intro M _ _ Ϗ ϩ ώ ό Ϛ
  have ϭ : 0 < M := Ė M
  have Ϫ := ŵ Ϥ Ϗ
    ϐ ώ (Ne.symm (Nat.ne_of_gt ϩ))
  have ϟ := ϑ M Ϗ ϩ ώ ό Ϛ
  have ϣ := Ŀ4 ϖ Ϥ Ϗ ϔ ό
    Ϭ Ϛ Ϫ ϝ ϒ ϟ
  have Ϧ := ù Ϗ ό Ϛ
  rw [Ϧ] at ϣ
  have Ϙ := Ţ Ϗ ό Ϛ
  let ϊ : ℝ := ϋ / 2
  let base : ℝ := (N : ℝ) * (M : ℝ)
  let ύ : ℝ := C * ł ^ 2 * (1 + Ă N)
  have ϛ : 0 < ϊ := by
    dsimp [ϊ]
    positivity
  have ϧ : 1 ≤ base := by
    dsimp [base]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero Ϩ.ne' ϭ.ne')
  have ϡ : 0 < ύ := by
    have Ϣ : (1 : ℝ) ≤ N := by exact_mod_cast Ϩ
    have ϫ : 0 < 1 + Ă N := by
      linarith [Đ Ϣ]
    dsimp [ύ]
    exact mul_pos (mul_pos ϖ.1 (pow_pos ų 2)) ϫ
  have ϙ : 1 + Ă (N.lcm M) ≤
      (1 + ϊ⁻¹) * base ^ ϊ := by
    simpa [ϊ, base] using Ľ5 Ϩ ϭ ϛ
  have Ϟ : ύ * (1 + Ă (N.lcm M)) * (Ϗ.LFunction 1).re ≤
      ύ * ((1 + ϊ⁻¹) * base ^ ϊ) * (Ϗ.LFunction 1).re :=
    Ą
      (ă ϙ ϡ.le) Ϙ.le
  have ϗ :
      (1 - s) * base ^ (-((D : ℝ) * (1 - s))) ≤
        Ŗ C N ϊ * base ^ ϊ *
          (Ϗ.LFunction 1).re := by
    calc
      (1 - s) * base ^ (-((D : ℝ) * (1 - s))) ≤
          ύ * (1 + Ă (N.lcm M)) * (Ϗ.LFunction 1).re := by
        simpa [base, ύ, mul_assoc] using ϣ
      _ ≤ ύ * ((1 + ϊ⁻¹) * base ^ ϊ) *
          (Ϗ.LFunction 1).re := Ϟ
      _ = Ŗ C N ϊ * base ^ ϊ *
          (Ϗ.LFunction 1).re := by
        dsimp [ύ]
        unfold Ŗ
        ring
  have ϓ := ľ9 (sub_pos.mpr ϒ)
    (Ï ϖ.1 Ϩ ϛ) ϧ
      (ľ3 Ϝ D Ϡ) ϗ
  have ϕ : base ^ (-ϋ) =
      (N : ℝ) ^ (-ϋ) * (M : ℝ) ^ (-ϋ) := by
    dsimp [base]
    exact Real.mul_rpow (by positivity) (by positivity)
  rw [ϕ] at ϓ
  simpa [Ř, ϊ, mul_assoc] using ϓ
lemma Ł0 :
    ∀ ϊ > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ (M : ℕ) [Ć M] (ϑ : Ā M), 3 ≤ M ->
        DirichletCharacter.IsPrimitive ϑ → ϑ ^ 2 = 1 → Ne ϑ 1 ->
          c * (M : ℝ) ^ (-ϊ) ≤ (ϑ.LFunction 1).re := by
  intro ϊ ύ
  obtain ⟨C, D, ϓ⟩ := Ľ6
  obtain ⟨N, Ϛ, s, ϒ⟩ := ŀ6
    (í ϊ D)
    (Ľ8 ύ D)
  have ϗ : 0 < N := ϒ.1
  have ϔ : s < 1 := ϒ.2.2.2.2.2.2.1
  let _ : Ć N := ⟨ϗ.ne'⟩
  let c := min (ş ϊ N)
    (Ř C ϊ s N)
  have ϐ : 0 < c := by
    apply lt_min
    · exact ľ6 ϊ N
    · exact ļ9 ϓ.1 ύ ϗ ϔ
  refine ⟨c, ϐ, ?_⟩
  intro M _ ϑ ϙ Ϗ ώ ϕ
  have ό : 0 ≤ (M : ℝ) ^ (-ϊ) :=
    Ď (Nat.cast_nonneg M) (-ϊ)
  by_cases ϖ : M ≤ N
  · have ϋ : c ≤ ş ϊ N := min_le_left _ _
    exact (Ą ϋ ό).trans
      (Ľ1 ϖ ϙ ϑ ώ ϕ)
  · have Ϙ : N < M := Nat.lt_of_not_ge ϖ
    let _ : Ć (N.lcm M) :=
      ⟨Nat.lcm_ne_zero ϗ.ne' (NeZero.ne M)⟩
    have ϋ : c ≤ Ř C ϊ s N :=
      min_le_right _ _
    exact (Ą ϋ ό).trans
      (Ľ4 ϓ ύ ϒ M ϑ Ϙ
        Ϗ ώ ϕ)

end S
end

section
open Filter Real Complex Metric DirichletCharacter H
open scoped Topology
namespace B

lemma Ł8 {q : ℕ} [Ć q] (χ : Ā q)
    {x M t : ℝ} (ϊ : 0 < x) (ώ : 0 < M) (ϋ : 16*M^8*x < 1)
    (ό : ‖LFunctionTrivChar q (1+x)‖ ≤ M/x)
    (ύ : ‖(χ^2).LFunction (1+x+2*I*t)‖ ≤ M) :
    2*M*x < ‖χ.LFunction (1+x+I*t)‖ := by
  by_contra! h
  have H := χ.norm_LFunction_product_ge_one ϊ t
  simp only [ē,norm_pow] at H
  have H' : (1:ℝ) ≤ (M/x)^3*(2*M*x)^4*M := H.trans (by gcongr)
  have e : (M/x)^3*(2*M*x)^4*M = 16*M^8*x := by field_simp; ring
  linarith [e]
lemma ł0 {q : ℕ} [Ć q] (χ : Ā q) (ϐ : χ ≠ 1)
    {x M t : ℝ} (ϋ : 0 < x) (ύ : 0 < M) (ώ : 16*M^8*x < 1)
    (Ϗ : ‖LFunctionTrivChar q (1+x)‖ ≤ M/x)
    (ϒ : ‖(χ^2).LFunction (1+x+2*I*t)‖ ≤ M)
    (D : ∀ z ∈ Metric.closedBall (1+x+I*t) (3*x/2), ‖deriv χ.LFunction z‖ ≤ M)
    {z : ℂ} (ϊ : z ∈ Metric.closedBall (1+x+I*t) (3*x/2)) :
    M*x/2 < ‖χ.LFunction z‖ ∧ ‖deriv χ.LFunction z / χ.LFunction z‖ ≤ 2/x := by
  let c : ℂ := 1+x+I*t
  have ϓ : c ∈ Metric.closedBall c (3*x/2) := Metric.mem_closedBall_self (by positivity)
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (λ z _ ↦ (differentiable_LFunction ϐ z)) D (convex_closedBall c _) ϊ ϓ
  have ϔ : ‖c-z‖ ≤ 3*x/2 := by rw [←dist_eq_norm,dist_comm]; exact ϊ
  have ϑ := Ł8 χ ϋ ύ ώ Ϗ ϒ
  change 2*M*x < ‖χ.LFunction c‖ at ϑ
  have ό : M*x/2 < ‖χ.LFunction z‖ := by
    linarith [norm_sub_norm_le (χ.LFunction c) (χ.LFunction z), ă ϔ ύ.le]
  refine ⟨ό, ?_⟩
  rw [ī, div_le_div_iff₀ (lt_trans (by positivity) ό) ϋ]
  nlinarith [Ą (D z ϊ) ϋ.le]
lemma ŀ8 {q : ℕ} [Ć q] {u : ℝ} (ϊ : 1 < u) :
    ‖LFunctionTrivChar q u‖ ≤ ‖riemannZeta u‖ := by
  have h : (u:ℂ) ≠ 1 := by exact_mod_cast ϊ.ne'
  rw [LFunctionTrivChar_eq_mul_riemannZeta h, ē, norm_prod]
  apply į (Ĕ _)
  apply Finset.prod_le_one (λ _ _ ↦ Ĕ _)
  intro p ϋ
  have ό : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors ϋ).one_le
  have ώ : 0 ≤ (p:ℝ)^(-u) := by positivity
  have ύ := Real.rpow_le_one_of_one_le_of_nonpos ό (show -u ≤ 0 by linarith)
  have e : (1:ℂ) - (p:ℂ)^(-(u:ℂ)) = ((1-(p:ℝ)^(-u):ℝ):ℂ) := by
    push_cast; rw [Complex.ofReal_cpow (by positivity)]; simp
  rw [e, Ĭ, Ē, Ę (by linarith)]; linarith
lemma ŀ7 : ∀ᶠ u : ℝ in 𝓝[>] 1, ∀ (q : ℕ) [Ć q],
    ‖LFunctionTrivChar q u‖ ≤ 2 / (u-1) := by
  have ώ : Tendsto (λ x : ℝ ↦ (x:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (by
      intro x ύ; change (x:ℂ) ≠ 1; exact_mod_cast (show 1 < x from ύ).ne')
  have Ϗ := (riemannZeta_residue_one.comp ώ).norm.eventually (gt_mem_nhds (show ‖(1:ℂ)‖ < 2 by norm_num))
  filter_upwards [Ϗ, eventually_mem_nhdsWithin] with u ϋ ό
  have ϊ : 1 < u := ό
  intro q _
  apply (ŀ8 ϊ).trans
  apply (le_div_iff₀ (sub_pos.mpr ϊ)).mpr
  change ‖((u:ℂ)-1)*riemannZeta u‖ < 2 at ϋ
  rw [ē, ←ofReal_one, ←ofReal_sub, norm_real, Ē, ĸ (sub_pos.mpr ϊ)] at ϋ
  simpa [mul_comm] using ϋ.le
lemma ŀ9 : 0 ≤ C := by unfold C; positivity

lemma Ł7 {q : ℕ} [Ć q] (χ : Ā q) (ϗ : χ ≠ 1)
    {x r T L D M : ℝ} (ϒ : 0 < x) (ϰ : x ≤ 1/4) (ϓ : 0 < r) (ϱ : r ≤ 1/2)
    (_hL : 0 < L) (Ϟ : 0 < D) (ϴ : 2 ≤ M) (Ϙ : D ≤ M)
    (ϊ : ∀ t : ℝ, |t| ≤ 2*|T|+2 → Ă (Q q t) ≤ L)
    (ϋ : 3*x ≤ 1/(52*L)) (ύ : 16*M^8*x < 1)
    (ϔ : 52*C*L^2 ≤ D) (ϕ : 2*C*L+1/r ≤ M)
    (Ϩ : ‖LFunctionTrivChar q (1+x)‖ ≤ M/x)
    (ϑ : χ^2 = 1 → 2*D*(x+r) ≤ ‖χ.LFunction 1‖)
    {s : ℂ} (ϖ : |s.re-1| ≤ x/2) (ϧ : |s.im| ≤ T) :
    χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ 2/x := by
  have ϩ := (abs_nonneg _).trans ϧ
  have H {z : ℂ} (a : |z.re-1| ≤ 3*x) (b : |z.im| ≤ 2*|T|+2) :=
    Ń6 χ ϗ z (a.trans (ϋ.trans (ı
      (by have := ŀ0 (N:=q) z.im; positivity) (ă (ϊ _ b) (by norm_num)))))
  have ϐ {z : ℂ} (a : |z.re-1| ≤ 3*x) (b : |z.im| ≤ 2*|T|+2) : ‖deriv χ.LFunction z‖ ≤ D := by
    apply (H a b).2.trans; apply le_trans _ ϔ; gcongr; exact ĕ (by norm_num) ŀ9; exact (ŀ0 (N:=q) z.im).trans' (by norm_num); exact ϊ _ b
  have Ϯ : |s.im| ≤ 2*|T|+2 := by rw [Ę ϩ]; linarith
  have Ϫ := ϐ (by linarith : |s.re-1| ≤ 3*x) Ϯ
  by_cases ό : χ^2 = 1 ∧ |s.im| ≤ r
  · let K := {z : ℂ | |z.re-1| ≤ x ∧ |z.im| ≤ r}
    have ϭ : Convex ℝ K := by
      intro a ϝ b Ϝ u v Ϧ ϥ Ϗ
      obtain ⟨ϝ,ϳ⟩ := ϝ; obtain ⟨Ϝ,ϲ⟩ := Ϝ
      change |(u • a + v • b).re-1| ≤ x ∧ |(u • a + v • b).im| ≤ r
      simp only [add_re,add_im,smul_re,smul_im,smul_eq_mul]
      rw [show u*a.re+v*b.re-1=u*(a.re-1)+v*(b.re-1) by linear_combination Ϗ]
      constructor <;> apply (abs_add_le ..).trans <;> rw [abs_mul, abs_mul,Ę Ϧ,Ę ϥ]
      · calc _ ≤ u*x+v*x := by gcongr
             _ = x := by linear_combination x*Ϗ
      · calc _ ≤ u*r+v*r := by gcongr
             _ = r := by linear_combination r*Ϗ
    have Ϭ : ∀ z ∈ K, ‖deriv χ.LFunction z‖ ≤ D := λ z ώ ↦ ϐ (ώ.1.trans (by linarith)) (ώ.2.trans (by linarith [abs_nonneg T]))
    have oneK : (1:ℂ) ∈ K := by change |(1:ℂ).re-1| ≤ x ∧ |(1:ℂ).im| ≤ r; simpa using And.intro ϒ.le ϓ.le
    have ϣ : s ∈ K := ⟨ϖ.trans (by linarith),ό.2⟩
    have ϯ := Convex.norm_image_sub_le_of_norm_deriv_le (λ z _ ↦ (differentiable_LFunction ϗ z)) Ϭ ϭ ϣ oneK
    have d : ‖1-s‖ ≤ x+r := by
      apply (norm_le_abs_re_add_abs_im _).trans
      simp only [sub_re,one_re,sub_im,one_im,zero_sub,abs_neg,abs_sub_comm 1 s.re]; linarith [ό.2]
    have Ϥ : D*(x+r) ≤ ‖χ.LFunction s‖ := by linarith [norm_sub_norm_le (χ.LFunction 1) (χ.LFunction s),ă d Ϟ.le,ϑ ό.1]
    have pos : 0 < ‖χ.LFunction s‖ := Ĳ (by positivity) Ϥ
    refine ⟨norm_pos_iff.mp pos, ?_⟩
    rw [ī,div_le_div_iff₀ pos ϒ]; nlinarith [Ą Ϫ ϒ.le,mul_pos Ϟ ϓ]
  · let c : ℂ := 1+x+I*s.im
    have ϟ : c.re = 1+x := by simp [c,mul_re]
    have Ϡ : c.im = s.im := by simp [c,mul_im]
    have ϫ : ∀ z ∈ closedBall c (3*x/2), ‖deriv χ.LFunction z‖ ≤ M := by
      intro z ώ; rw [mem_closedBall,dist_eq_norm] at ώ
      have a := (abs_re_le_norm (z-c)).trans ώ; have b := (abs_im_le_norm (z-c)).trans ώ
      rw [sub_re,ϟ] at a; rw [sub_im,Ϡ] at b
      apply (ϐ _ _).trans Ϙ
      · rw [abs_le] at a ⊢; constructor <;> linarith [a.1,a.2]
      · have := abs_add_le (z.im-s.im) s.im; rw [sub_add_cancel] at this; linarith [le_abs_self T]
    have ώ : s ∈ closedBall c (3*x/2) := by
      rw [mem_closedBall,dist_eq_norm]; apply (norm_le_abs_re_add_abs_im _).trans; rw [sub_re,sub_im,ϟ,Ϡ,sub_self,abs_zero,add_zero,abs_le]; rw [abs_le] at ϖ; constructor <;> linarith [ϖ.1,ϖ.2]
    have ϙ : ‖(χ^2).LFunction (1+x+2*I*s.im)‖ ≤ M := by
      by_cases Ϛ : χ^2 = 1
      · have ϛ : r < |s.im| := lt_of_not_ge (λ h ↦ ό ⟨Ϛ,h⟩)
        apply (Ń4 s.im χ ϗ ϒ (by linarith) (abs_pos.mp (ϓ.trans ϛ))).trans
        apply le_trans _ ϕ; apply add_le_add
        · exact ă (ϊ _ (by rw [abs_mul]; norm_num; linarith [le_abs_self T])) (by positivity [ŀ9])
        · exact ı ϓ ϛ.le
      · let z : ℂ := 1+x+2*I*s.im
        have ϡ : z.re = 1+x := by simp [z,mul_re,mul_im]
        have Ϣ : z.im = 2*s.im := by simp [z,mul_re,mul_im]
        have B := ϊ z.im (by rw [Ϣ,abs_mul]; norm_num; linarith [le_abs_self T])
        have V := (Ń6 (χ^2) Ϛ z (by rw [ϡ,add_sub_cancel_left,ĸ ϒ]; apply le_trans (by linarith : x ≤ 1/(52*L)); apply ı (by have := ŀ0 (N:=q) z.im; positivity); gcongr)).1
        apply V.trans; nlinarith [ă B ŀ9, ĕ ŀ9 _hL.le,one_div_pos.mpr ϓ]
    obtain ⟨a,b⟩ := ł0 χ ϗ ϒ (by linarith) ύ Ϩ ϙ ϫ ώ
    exact ⟨norm_pos_iff.mp (lt_trans (by positivity) a), b⟩
def E (t a : ℝ) := Real.exp (a*t)
lemma ł5 (t a : ℝ) : 0 < E t a := exp_pos _
lemma ń7 (t a b : ℝ) : E t (a+b) = E t a * E t b := by simp [E, add_mul,Real.exp_add]
lemma ń9 (t a : ℝ) : E t (-a) = (E t a)⁻¹ := by simp [E,Real.exp_neg]
lemma ń3 (t a : ℝ) (n : ℕ) : E t a ^ n = E t (n*a) := by simp [E,mul_assoc,Real.exp_nat_mul]
lemma ľ8 (a b K k : ℝ) (ϊ : a < b) (ό : 0 < k) :
    ∀ᶠ t : ℝ in atTop, K*E t a < k*E t b := by
  have ύ := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr ϊ))).eventually (eventually_gt_atTop (K/k))
  filter_upwards [ύ] with t ϋ
  change K/k < E t (b-a) at ϋ
  have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ ό).mp ϋ) (ł5 t a)
  rwa [mul_right_comm,←ń7,sub_add_cancel,mul_comm (E t b)] at h
lemma ł2 (A B : ℝ) (ϒ : 0 < A) (ϑ : 0 < B) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : ℕ), (q:ℝ) ≤ E t B → ∀ y : ℝ,
    |y| ≤ 2*|E t A|+2 → Ă (Q q y) ≤ E t (1/256) := by
  have ύ := (isLittleO_pow_exp_pos_mul_atTop 1 (by norm_num : (0:ℝ)<1/256)).def (show 0 < 1/(A+B+8) by positivity)
  filter_upwards [ύ,ĳ (1:ℝ)] with t ϊ Ϗ
  have ώ : 1 ≤ E t A := Real.one_le_exp (by positivity)
  have ϐ : 1 ≤ E t B := Real.one_le_exp (by positivity)
  intro q ό y ϋ
  rw [ĸ (ł5 ..)] at ϋ
  have H : Q q y ≤ 8 * (E t A*E t B) := by unfold Q; nlinarith [Ą ό (by positivity : 0 ≤ 2+|y|),Ą ϋ (ł5 t B).le,Ą ώ (ł5 t B).le]
  have H' := đ (by unfold Q; positivity) H
  rw [← ń7, ĺ (by norm_num) (ł5 ..).ne', E,Real.log_exp] at H'
  simp only [pow_one] at ϊ
  change ‖t‖ ≤ (1/(A+B+8))*‖E t (1/256)‖ at ϊ
  rw [Ē,ĸ (by linarith),Ē,ĸ (ł5 ..),one_div_mul_eq_div] at ϊ
  have h := (le_div_iff₀ (by positivity)).mp ϊ
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
lemma ń8 (t : ℝ) : E t 0 = 1 := by simp [E]
lemma ń2 (A B : ℝ) (ϓ : 0 < A) (ϒ : 0 < B) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : ℕ) [Ć q] (χ : Ā q), χ ≠ 1 → χ.IsPrimitive →
      (q:ℝ) ≤ E t B → ∀ s : ℂ, |s.re-1| ≤ E t (-1/2) → |s.im| ≤ E t A →
      χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ E t (1/2) := by
  have ύ : 0 < 1/(128*B) := by positivity
  obtain ⟨k,ϐ,ϑ⟩ := S.Ł0 _ ύ
  have p : Tendsto (λ t ↦ 1+E t (-1/3)) atTop (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr; constructor
    · simpa [E] using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1/3:ℝ)<0))).const_add 1
    · exact Ĝ (λ t ↦ show 1 < 1+E t (-1/3) by linarith [ł5 t (-1/3)])
  filter_upwards [p.eventually ŀ7,ł2 A B ϓ ϒ,
    ľ8 (-1/3) 0 1 (1/4) (by norm_num) (by norm_num), ľ8 (-1/32) 0 1 (1/2) (by norm_num) (by norm_num),
    ľ8 0 (1/28) 2 1 (by norm_num) (by norm_num), ľ8 (1/64) (1/28) 1 1 (by norm_num) (by norm_num),
    ľ8 (-1/3+1/256) 0 156 1 (by norm_num) (by norm_num),
    ľ8 (8*(1/28)-1/3) 0 16 1 (by norm_num) (by norm_num),
    ľ8 (2*(1/256)) (1/64) (52*C) 1 (by norm_num) (by norm_num),
    ľ8 (1/256) (1/28) (2*C) (1/2) (by norm_num) (by norm_num),
    ľ8 (1/32) (1/28) 1 (1/2) (by norm_num) (by norm_num),
    ľ8 (1/64-1/3) (-1/128) 2 (k/2) (by norm_num) (by positivity),
    ľ8 (1/64-1/32) (-1/128) 2 (k/2) (by norm_num) (by positivity),
    ľ8 (-1/2) (-1/3) 2 1 (by norm_num) (by norm_num), ľ8 (1/3) (1/2) 2 1 (by norm_num) (by norm_num)] with t hp hlog hx hr hM hDM hna hsm hd hdb1 hdb2 hs1 hs2 hw hfin
  simp only [ń8,one_mul,mul_one] at *
  intro q _ χ ϊ ϋ ό s ϔ Ϗ
  have IX (a : ℝ) : 1 / E t (-a) = E t a := by rw [ń9,one_div,inv_inv]
  obtain ⟨a,b⟩ := Ł7 χ ϊ (x:=E t (-1/3)) (r:=E t (-1/32)) (T:=E t A) (L:=E t (1/256)) (D:=E t (1/64)) (M:=E t (1/28)) (ł5 ..) hx.le (ł5 ..) hr.le (ł5 ..) (ł5 ..) hM.le hDM.le (hlog _ ό) (by
    apply (le_div_iff₀ (mul_pos (by norm_num) (ł5 ..))).mpr; rw [ń7] at hna; linarith) (by
    rw [ń3]; norm_num only [Nat.cast_ofNat]; rw [sub_eq_add_neg,ń7] at hsm; linarith) (by simpa only [ń3,Nat.cast_ofNat] using hd.le) (by
    rw [show (-1/32:ℝ) = -(1/32) by ring,IX]; linarith) (by
    have H := hp q; rw [add_sub_cancel_left] at H; push_cast at H; exact H.trans (Ķ hM.le (ł5 ..).le)) (by
    intro ώ; have h := ϑ q χ (S.î χ ϊ) ϋ ώ ϊ
    have pow := č (show 0 < (q:ℝ) by exact_mod_cast Ė q) ό (neg_nonpos.mpr ύ.le)
    have e : (E t B)^(-(1/(128*B))) = E t (-1/128) := by unfold E; rw [← Real.exp_mul]; congr 1; field_simp
    rw [e] at pow
    have z := le_trans (ă pow ϐ.le) (h.trans (re_le_norm _))
    rw [sub_eq_add_neg,ń7] at hs1 hs2
    norm_num only [neg_div] at *; nlinarith) (by linarith) Ϗ
  refine ⟨a,b.trans ?_⟩
  rw [div_eq_mul_one_div, show (-1/3:ℝ) = -(1/3) by ring, IX]; exact hfin.le
lemma ł1 (A B : ℝ) (ύ : 0 < A) (ό : 0 < B) :
    ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [Ć q] (χ : Ā q), χ ≠ 1 → χ.IsPrimitive →
      (q:ℝ) ≤ (Ă X)^B → ∀ s : ℂ, |s.re-1| ≤ 1/Real.sqrt (Ă X) → |s.im| ≤ (Ă X)^A →
      χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ Real.sqrt (Ă X) := by
  filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (ń2 A B ύ ό),eventually_gt_atTop (1:ℝ)] with X ϊ ϋ
  have e (a : ℝ) : E (Ă (Ă X)) a = (Ă X)^a := by rw [Real.rpow_def_of_pos (Ĺ ϋ),mul_comm]; rfl
  change ∀ (q : ℕ) [Ć q] (χ : Ā q), _ at ϊ
  simp only [Function.comp_apply, e] at ϊ
  rw [Real.sqrt_eq_rpow]; have en : (-1/2:ℝ) = -(1/2) := by ring
  simpa only [en,Real.rpow_neg (Ĺ ϋ).le,one_div] using ϊ

end B
end

section
open Complex Real MeasureTheory Set Filter DirichletCharacter FourierTransform
open scoped Topology
namespace P



abbrev ź (c t : ℝ) : ℂ := (c : ℂ) + I * t
abbrev κ (s : ℂ) : ℂ := (s * (s + 1))⁻¹
abbrev Ń5 {q : ℕ} (χ : Ā q) (Y : ℝ) : ℂ :=
  ∑ k ∈ Ě 1 ⌊Y⌋₊, (ā k : ℂ) * χ k * ((Y : ℂ) - k)
abbrev Ń7 {q : ℕ} [Ć q] (χ : Ā q) (s : ℂ) : ℂ := -deriv χ.LFunction s / χ.LFunction s

lemma Ń9 {c : ℝ} (ϊ : 0 < c) (t : ℝ) : ź c t ≠ 0 := λ e ↦ by
  have := congr_arg re e; simp [ź, mul_re] at this; linarith
lemma ł7 {c : ℝ} (ϊ : 0 < c) (t : ℝ) : ź c t + 1 ≠ 0 := λ e ↦ by
  have := congr_arg re e; simp [ź, mul_re] at this; linarith
lemma ń5 {c : ℝ} (ύ : 0 < c) (t : ℝ) : ‖κ (ź c t)‖ ≤ (c ^ 2 + t ^ 2)⁻¹ := by
  rw [κ, norm_inv, ē]
  have ό : c ^ 2 + t ^ 2 = ‖ź c t‖ ^ 2 := by rw [Complex.sq_norm, normSq_apply]; simp [ź, mul_re, mul_im, sq]
  have ϋ : ‖ź c t‖ ≤ ‖ź c t + 1‖ := by
    rw [← sq_le_sq₀ (Ĕ _) (Ĕ _), Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp [ź, mul_re, mul_im]; nlinarith
  have ϊ : 0 < ‖ź c t‖ := norm_pos_iff.mpr (Ń9 ύ t)
  rw [inv_le_inv₀ (mul_pos ϊ (ϊ.trans_le ϋ)) (by positivity), ό, sq]
  exact ă ϋ ϊ.le
lemma ł8 {c : ℝ} (ϊ : 0 < c) : Integrable (λ t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹) :=
  ((integrable_inv_one_add_sq.comp_div ϊ.ne').const_mul (c ^ 2)⁻¹).congr
    (Ĝ λ _ ↦ by field_simp [ϊ.ne'])
lemma Ń8 {c : ℝ} (ϊ : 1 < c) : Summable (λ n : ℕ ↦ ā n / (n : ℝ) ^ c) := by
  refine ((ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa)).norm).congr λ n ↦ ?_
  rcases eq_or_ne n 0 with rfl | h
  · simp [LSeries.term]
  rw [LSeries.term_of_ne_zero h, ī, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  simp [norm_real, Ę (Ĉ n)]
lemma ń4 {q : ℕ} (χ : Ā q) {c : ℝ} (t : ℝ) (n : ℕ) :
    ‖LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n‖ ≤
      ā n / (n : ℝ) ^ c := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [LSeries.term]
  rw [LSeries.term_of_ne_zero h, ī, ē, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  simp only [ź, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero,
    norm_real, Ē, Ę (Ĉ n)]
  gcongr; exact İ (Ĉ n) (χ.norm_le_one n)

lemma ń6 {c y : ℝ} (ώ : 0 < c) (ύ : 0 < y) :
    (1 / (2 * π : ℂ)) * ∫ t : ℝ, (y : ℂ) ^ ź c t * κ (ź c t) = if 1 ≤ y then 1 - (y : ℂ)⁻¹ else 0 := by
  let h : ℝ → ℂ := λ u ↦ if 0 ≤ u then cexp (-(c : ℂ) * u) - cexp (-((c : ℂ) + 1) * u) else 0
  have Ϙ : Continuous h := Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id λ _ e ↦ by simp [← e]
  have ϖ : Integrable h := by
    rw [show h = (Ici (0 : ℝ)).indicator (λ u : ℝ ↦ cexp (-(c : ℂ) * u) - cexp (-((c : ℂ) + 1) * u)) by ext; simp [h, indicator, mem_Ici],
      integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_complex_Ioi (a := -(c : ℂ)) (by simpa) 0).sub
      (integrableOn_exp_mul_complex_Ioi (a := -((c : ℂ) + 1)) (by simp; linarith) 0)
  have ϐ : ∀ ξ : ℝ, 𝓕 h ξ = κ (ź c (2 * π * ξ)) := λ ξ ↦ by
    rw [Real.fourier_eq']
    have ϗ : (λ v : ℝ ↦ cexp (↑(-2 * π * inner ℝ v ξ) * I) • h v) =
        (Ici (0 : ℝ)).indicator (λ v : ℝ ↦ cexp (-ź c (2 * π * ξ) * v) - cexp (-(ź c (2 * π * ξ) + 1) * v)) := by
      ext v; by_cases Ϗ : 0 ≤ v
      · simp only [h, ź, Ϗ, ↓reduceIte, indicator_of_mem (mem_Ici.mpr Ϗ), smul_eq_mul,
          RCLike.inner_apply, conj_trivial, mul_sub, ← Complex.exp_add]
        congr 1 <;> (congr 1; push_cast; ring)
      · simp [h, Ϗ]
    have ϕ : (-ź c (2 * π * ξ)).re < 0 := by simp [ź, mul_re]; linarith
    have ϔ : (-(ź c (2 * π * ξ) + 1)).re < 0 := by simp [ź, mul_re]; linarith
    rw [ϗ, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_sub (integrableOn_exp_mul_complex_Ioi ϕ 0) (integrableOn_exp_mul_complex_Ioi ϔ 0),
      integral_exp_mul_complex_Ioi ϕ 0, integral_exp_mul_complex_Ioi ϔ 0]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, div_neg, neg_div, neg_neg]
    rw [div_sub_div _ _ (Ń9 ώ _) (ł7 ώ _), one_mul, mul_one,
      show ź c (2 * π * ξ) + 1 - ź c (2 * π * ξ) = 1 by ring, one_div]
  have ϒ : Integrable (𝓕 h) :=
    ((ł8 ώ).comp_mul_left' (by positivity : (2 * π) ≠ 0)).mono'
      (show Continuous (𝓕 h) by rw [show 𝓕 h = _ from funext ϐ]; exact Continuous.inv₀ (by fun_prop) λ ξ ↦ mul_ne_zero (Ń9 ώ _) (ł7 ώ _)).aestronglyMeasurable
      (Ĝ λ ξ ↦ by rw [ϐ]; exact ń5 ώ _)
  have ϊ := congr_fun (Ϙ.fourierInv_fourier_eq ϖ ϒ) (Ă y)
  rw [Real.fourierInv_eq'] at ϊ
  simp_rw [ϐ, smul_eq_mul, RCLike.inner_apply, conj_trivial] at ϊ
  have ό := Measure.integral_comp_mul_left (g := λ t : ℝ ↦ cexp (↑(Ă y * t) * I) * κ (ź c t)) (a := 2 * π)
  rw [ĸ (by positivity : (0 : ℝ) < (2 * π)⁻¹)] at ό
  rw [show (λ ξ : ℝ ↦ cexp (↑(2 * π * (Ă y * ξ)) * I) * κ (ź c (2 * π * ξ))) =
      λ ξ : ℝ ↦ cexp (↑(Ă y * (2 * π * ξ)) * I) * κ (ź c (2 * π * ξ)) by ext ξ; rw [show 2 * π * (Ă y * ξ) = Ă y * (2 * π * ξ) by ring], ό] at ϊ
  have ϓ := congr_arg ((y : ℂ) ^ (c : ℂ) * ·) ϊ
  have ϑ : (y : ℂ) ^ (c : ℂ) * ((2 * π)⁻¹ • ∫ t : ℝ, cexp (↑(Ă y * t) * I) * κ (ź c t)) =
      (1 / (2 * π : ℂ)) * ∫ t : ℝ, (y : ℂ) ^ ź c t * κ (ź c t) := by
    rw [real_smul, ← mul_assoc, mul_comm ((y : ℂ) ^ (c : ℂ)), mul_assoc, ← integral_const_mul]
    simp only [one_div, ofReal_inv, ofReal_mul, ofReal_ofNat]
    congr 1; refine integral_congr_ae (Ĝ λ t ↦ ?_)
    dsimp only; rw [← mul_assoc]; congr 1
    rw [cpow_def_of_ne_zero (Ĥ ύ.ne'), cpow_def_of_ne_zero (Ĥ ύ.ne'),
      ← Complex.exp_add, ← ofReal_log ύ.le]; congr 1; dsimp [ź]; ring
  rw [ϑ] at ϓ; rw [ϓ]; dsimp only [h]
  by_cases ϋ : 1 ≤ y
  · simp only [ϋ, Đ ϋ, ↓reduceIte, mul_sub]
    rw [cpow_def_of_ne_zero (Ĥ ύ.ne'), ← ofReal_log ύ.le, ← Complex.exp_add, ← Complex.exp_add,
      show (Ă y : ℂ) * c + -(c : ℂ) * Ă y = 0 by ring,
      show (Ă y : ℂ) * c + -((c : ℂ) + 1) * Ă y = -(Ă y : ℂ) by ring,
      Complex.exp_zero, Complex.exp_neg, ← ofReal_exp, Real.exp_log ύ]
  · simp [ϋ, not_le.mpr (Real.log_neg ύ (not_le.mp ϋ))]
lemma Ń1 {c : ℝ} (ύ : 1 < c) (ϗ : c ≤ 2) :
    (∑' n : ℕ, ā n / (n : ℝ) ^ c) ≤ 6 / (c - 1) ^ 2 := by
  set d := (c - 1) / 2
  have ϑ : 0 < d := by positivity
  have ϐ : ∀ n : ℕ, ā n / (n : ℝ) ^ c ≤ (1 / d) * ((n : ℝ) ^ (1 + d))⁻¹ := λ n ↦ by
    rcases eq_or_ne n 0 with rfl | ϕ
    · simp; positivity
    have ϋ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ϕ)
    have ϖ : Ă (n : ℝ) ≤ (n : ℝ) ^ d / d := by
      have := Real.log_le_sub_one_of_pos (ċ ϋ d)
      rw [Real.log_rpow ϋ] at this; rw [le_div_iff₀ ϑ]; linarith
    refine (Ķ (ArithmeticFunction.vonMangoldt_le_log.trans ϖ) (by positivity)).trans_eq ?_
    rw [show (n : ℝ) ^ c = (n : ℝ) ^ d * (n : ℝ) ^ (1 + d) by rw [← ď ϋ]; congr 1; dsimp [d]; ring]
    field_simp [ϑ.ne', (ċ ϋ d).ne', (ċ ϋ (1 + d)).ne']
  have ό : Summable (λ n : ℕ ↦ ((n : ℝ) ^ (1 + d))⁻¹) := Real.summable_nat_rpow_inv.mpr (by linarith)
  have ϒ : (∑' n : ℕ, ((n : ℝ) ^ (1 + d))⁻¹) ≤ 1 + 1 / d := by
    rw [ό.tsum_eq_zero_add, show ((0 : ℕ) : ℝ) ^ (1 + d) = 0 by simp [Real.zero_rpow (by linarith : 1 + d ≠ 0)],
      inv_zero, zero_add]
    let f : ℝ → ℝ := λ x ↦ (x + 1) ^ (-(1 + d))
    have ϊ : (Ioi (0 : ℝ)).indicator f = λ x ↦ (Ioi (1 : ℝ)).indicator (λ y : ℝ ↦ y ^ (-(1 + d))) (x + 1) := by
      ext x; by_cases Ϗ : 0 < x <;> simp [f, indicator, mem_Ioi, Ϗ, show 1 < x + 1 ↔ 0 < x by constructor <;> intro h <;> linarith]
    have ϓ := (show AntitoneOn f (Ici 0) from λ x Ϗ y _ hxy ↦
      č (by linarith [mem_Ici.mp Ϗ]) (by linarith) (by linarith)).tsum_le_integral
        (by rw [← integrable_indicator_iff measurableSet_Ioi, ϊ]
            exact ((integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)).comp_add_right 1)
        (λ _ ϐ ↦ Ď (by linarith [mem_Ioi.mp ϐ]) _)
    have ώ : ∫ x in Ioi (0 : ℝ), f x = 1 / d := by
      rw [← integral_indicator measurableSet_Ioi, ϊ, integral_add_right_eq_self,
        integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
        show -(1 + d) + 1 = -d by ring, Real.one_rpow]; field_simp [ϑ.ne']
    rw [show f 0 = 1 by simp [f], ώ] at ϓ
    rwa [show (λ n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (1 + d))⁻¹) = λ n : ℕ ↦ f n by
      ext n; dsimp [f]; rw [Real.rpow_neg (by positivity)]; push_cast; rfl]
  have ϔ : 0 < c - 1 := sub_pos.mpr ύ
  exact ((Ń8 ύ).tsum_le_tsum ϐ (ό.mul_left _)).trans <|
    (tsum_mul_left.le.trans (ă ϒ (by positivity))).trans <| by
      rw [show 1 / d * (1 + 1 / d) = 2 * (c + 1) / (c - 1) ^ 2 by dsimp [d]; field_simp [ϔ.ne']; ring]
      gcongr; linarith
lemma Ń2 {q : ℕ} [Ć q] (χ : Ā q) {X c : ℝ} (ϛ : 1 ≤ X) (ϓ : 1 < c) :
    Ń5 χ X = (1 / (2 * π : ℂ)) * ∫ t : ℝ, Ń7 χ (ź c t) * (X : ℂ) ^ (ź c t + 1) * κ (ź c t) := by
  have ϊ : 0 < X := ĭ ϛ
  have ϋ : 0 < c := zero_lt_one.trans ϓ
  let F : ℕ → ℝ → ℂ := λ n t ↦
    LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n * (X : ℂ) ^ (ź c t + 1) * κ (ź c t)
  have Ϙ : ∀ n, AEStronglyMeasurable (F n) volume := λ n ↦ by
    rcases eq_or_ne n 0 with rfl | ό
    · simp [F, LSeries.term]; exact aestronglyMeasurable_const
    refine Continuous.aestronglyMeasurable ?_
    dsimp [F, κ]; simp only [LSeries.term_of_ne_zero ό]
    have ϐ : Continuous (λ t : ℝ ↦ (n : ℂ) ^ ź c t) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr ό))
    have Ϝ : Continuous (λ t : ℝ ↦ (X : ℂ) ^ (ź c t + 1)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (Ĥ ϊ.ne'))
    exact ((continuous_const.div ϐ λ _ ↦ by rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr ό)]; exact Complex.exp_ne_zero _).mul Ϝ).mul
      (Continuous.inv₀ (by fun_prop) λ t ↦ mul_ne_zero (Ń9 ϋ t) (ł7 ϋ t))
  have ϙ : (∑' n : ℕ, ∫⁻ t, ‖F n t‖ₑ) ≠ ⊤ := by
    have ϖ : ∀ n, ∫⁻ t, ‖F n t‖ₑ ≤
        ENNReal.ofReal ((ā n / (n : ℝ) ^ c) * X ^ (c + 1)) * ∫⁻ t, ENNReal.ofReal ((c ^ 2 + t ^ 2)⁻¹) := λ n ↦ by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_mono λ t ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity [Ĉ n]), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [F]; rw [ē, ē, ě ϊ]
      simp only [ź, add_re, ofReal_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero]
      exact Ġ (Ą (ń4 χ t n) (by positivity)) (ń5 ϋ t) (Ĕ _) (by positivity)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum ϖ)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_
      ((hasFiniteIntegral_iff_ofReal (Ĝ λ _ ↦ by positivity)).mp (ł8 ϋ).hasFiniteIntegral).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (λ n ↦ by positivity [Ĉ n]) ((Ń8 ϓ).mul_right _)]
    exact ENNReal.ofReal_ne_top
  have ϑ := (MeasureTheory.integral_tsum Ϙ ϙ).symm
  have ϕ : ∀ t : ℝ, (∑' n : ℕ, F n t) = Ń7 χ (ź c t) * (X : ℂ) ^ (ź c t + 1) * κ (ź c t) := λ t ↦ by
    have ώ : 1 < (ź c t).re := by simp [ź, mul_re]; exact ϓ
    have ϗ : ∑' n : ℕ, LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n = Ń7 χ (ź c t) := by
      have ϐ := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ ώ
      rw [Ń7, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ ώ, Ċ χ ώ, ← ϐ]
      change LSeries _ _ = LSeries _ _; congr 1; funext k; simp [Pi.mul_apply, mul_comm]
    simp_rw [F, mul_assoc, tsum_mul_right, ϗ]
  simp_rw [ϕ] at ϑ
  rw [← ϑ, ← tsum_mul_left]
  have ϔ : ∀ n : ℕ, (1 / (2 * π : ℂ)) * ∫ t : ℝ, F n t =
      if n ∈ Ě 1 ⌊X⌋₊ then (ā n : ℂ) * χ n * ((X : ℂ) - n) else 0 := λ n ↦ by
    rcases eq_or_ne n 0 with rfl | ό
    · simp [F, LSeries.term]
    have Ϗ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ό)
    have Ϛ : (λ t : ℝ ↦ F n t) = λ t : ℝ ↦
        ((ā n : ℂ) * χ n * (X : ℂ)) * (((X / n : ℝ) : ℂ) ^ ź c t * κ (ź c t)) := by
      ext t; dsimp [F]; rw [LSeries.term_of_ne_zero ό]
      have hc' : (X : ℂ) ^ (ź c t + 1) / (n : ℂ) ^ ź c t = (X : ℂ) * ((X / n : ℝ) : ℂ) ^ ź c t := by
        rw [add_comm, cpow_add _ _ (Ĥ ϊ.ne'), cpow_one, mul_div_assoc]; congr 1
        rw [cpow_def_of_ne_zero (Ĥ ϊ.ne'), cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr ό),
          cpow_def_of_ne_zero (Ĥ (div_pos ϊ Ϗ).ne'), ← Complex.exp_sub,
          ← ofReal_log ϊ.le, ← ofReal_natCast, ← ofReal_log Ϗ.le,
          ← ofReal_log (div_pos ϊ Ϗ).le, Real.log_div ϊ.ne' Ϗ.ne']; congr 1; push_cast; ring
      rw [show (ā n : ℂ) * χ n / (n : ℂ) ^ ź c t * (X : ℂ) ^ (ź c t + 1) * κ (ź c t) =
        (ā n : ℂ) * χ n * ((X : ℂ) ^ (ź c t + 1) / (n : ℂ) ^ ź c t) * κ (ź c t) by ring, hc']; ring
    rw [Ϛ, integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * π : ℂ)), mul_assoc, ń6 ϋ (div_pos ϊ Ϗ)]
    have ύ : 1 ≤ X / n ↔ n ∈ Ě 1 ⌊X⌋₊ := by
      rw [one_le_div Ϗ, Finset.mem_Icc, Nat.le_floor_iff ϊ.le]
      exact ⟨λ h ↦ ⟨Nat.one_le_iff_ne_zero.mpr ό, h⟩, λ h ↦ h.2⟩
    by_cases ϒ : n ∈ Ě 1 ⌊X⌋₊
    · simp only [ϒ, ύ.mpr ϒ, ↓reduceIte, ofReal_div, inv_div]; push_cast; field_simp [Ĥ ϊ.ne']
    · have ϐ : ¬ 1 ≤ X / n := λ h ↦ ϒ (ύ.mp h); simp [ϒ, ϐ]
  simp_rw [ϔ]
  rw [tsum_eq_sum (s := Ě 1 ⌊X⌋₊) (λ _ h ↦ if_neg h)]
  exact (Finset.sum_congr rfl λ _ h ↦ if_pos h).symm
lemma ń1 {q : ℕ} [Ć q] (χ : Ā q) (Ϣ : χ ≠ 1)
    {Y a c T M : ℝ} (ϛ : 1 ≤ Y) (Ϫ : 1 / 2 ≤ a) (Ϗ : a ≤ c) (ϊ : 1 < c) (ϟ : c ≤ 2)
    (Ϥ : 1 ≤ T) (ϥ : 0 ≤ M)
    (H : ∀ s : ℂ, a ≤ s.re → s.re ≤ c → |s.im| ≤ T → χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M) :
    ‖Ń5 χ Y‖ ≤ (12 / (c - 1) ^ 2) * Y ^ (c + 1) / T + 4 * M * Y ^ (a + 1) * T + 4 * M * Y ^ (c + 1) / T ^ 2 := by
  have ύ : 0 < Y := ĭ ϛ
  have ϋ : 0 < T := ĭ Ϥ
  have ϔ : 0 < c := zero_lt_one.trans ϊ
  let g : ℂ → ℂ := λ s ↦ Ń7 χ s * (Y : ℂ) ^ (s + 1) * κ s
  rw [Ń2 χ ϛ ϊ, ē]
  refine (į (Ĕ _) (by
    rw [one_div, norm_inv, ē, Complex.norm_ofNat, norm_real, Ē, ĸ pi_pos]
    exact inv_le_one_of_one_le₀ (by linarith [pi_gt_three]))).trans ?_
  have ϓ : ∀ t : ℝ, ‖g (ź c t)‖ ≤ (6 / (c - 1) ^ 2) * Y ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := λ t ↦ by
    have ϒ : 1 < (ź c t).re := by simp [ź, mul_re]; exact ϊ
    have Ϧ : ‖Ń7 χ (ź c t)‖ ≤ 6 / (c - 1) ^ 2 := by
      have ϖ := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ ϒ
      rw [Ń7, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ ϒ, Ċ χ ϒ,
        show -deriv (LSeries λ x ↦ χ ↑x) (ź c t) / LSeries (λ x ↦ χ ↑x) (ź c t) =
          ∑' n : ℕ, LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n by
            rw [← ϖ]; change LSeries _ _ = LSeries _ _; congr 1; funext k; simp [Pi.mul_apply, mul_comm]]
      have ϑ : Summable (λ n : ℕ ↦ ‖LSeries.term (λ k ↦ (ā k : ℂ) * χ k) (ź c t) n‖) :=
        (Ń8 ϊ).of_norm_bounded λ n ↦ by rw [norm_norm]; exact ń4 χ t n
      exact (norm_tsum_le_tsum_norm ϑ).trans ((ϑ.tsum_le_tsum (ń4 χ t) (Ń8 ϊ)).trans (Ń1 ϊ ϟ))
    dsimp [g]; rw [ē, ē, ě ύ]
    simp only [ź, add_re, ofReal_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero]
    exact Ġ (Ą Ϧ (by positivity)) (ń5 ϔ t) (Ĕ _) (by positivity)
  have ϙ : ∀ s : ℂ, 0 < s.re → χ.LFunction s ≠ 0 → DifferentiableAt ℂ g s := λ s hs hnz ↦ by
    have Ϛ := ĉ Ϣ
    change DifferentiableAt ℂ (λ z ↦ (-deriv χ.LFunction z / χ.LFunction z) * (Y : ℂ) ^ (z + 1) * (z * (z + 1))⁻¹) s
    exact (((Ϛ.deriv.differentiableAt.neg.div Ϛ.differentiableAt hnz).mul
      ((differentiableAt_id.add (differentiableAt_const 1)).const_cpow (Or.inl (Ĥ ύ.ne')))).mul
      ((differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))).inv
        (mul_ne_zero (λ e ↦ by subst e; simp at hs) (λ e ↦ by have := congr_arg re e; simp at this; linarith))))
  have ό : Integrable (λ t : ℝ ↦ g (ź c t)) :=
    ((ł8 ϔ).const_mul _).mono'
      (continuous_iff_continuousAt.mpr λ t ↦ ContinuousAt.comp (f := ź c)
        (ϙ _ (by simp [ź, mul_re]; exact ϔ)
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl Ϣ) (by simp [ź, mul_re]; exact ϊ.le))).continuousAt
        (by fun_prop)).aestronglyMeasurable (Ĝ ϓ)
  have ϗ : ∀ f : ℝ → ℂ, Integrable f → (∀ t : ℝ, ‖f t‖ ≤ (6 / (c - 1) ^ 2) * Y ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹) →
      ‖∫ t in Ioi T, f t‖ ≤ (6 / (c - 1) ^ 2) * Y ^ (c + 1) / T := λ f hfi hfb ↦ by
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hfi.norm.integrableOn
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ϋ).const_mul _) measurableSet_Ioi λ t ώ ↦
        (hfb t).trans (ă (by
          rw [Real.rpow_neg (ϋ.trans ώ).le, Real.rpow_two]
          exact inv_anti₀ (sq_pos_of_pos (ϋ.trans ώ)) (by nlinarith)) (by positivity))).trans_eq ?_)
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ϋ, show -(2 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one]; ring
  have ϝ : (∫ t : ℝ, g (ź c t)) =
      (∫ t in -T..T, g (ź c t)) + (∫ t in Iic (-T), g (ź c t)) + (∫ t in Ioi T, g (ź c t)) := by
    have ϖ := integral_add_compl measurableSet_Ioc ό (s := Ioc (-T) T)
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [show (Ioc (-T) T)ᶜ = Iic (-T) ∪ Ioi T by
        ext t; simp only [mem_compl_iff, mem_Ioc, mem_union, mem_Iic, mem_Ioi]; constructor <;> intro h
        · by_cases ώ : t ≤ -T; exact Or.inl ώ; exact Or.inr (lt_of_not_ge λ ϕ ↦ h ⟨lt_of_not_ge ώ, ϕ⟩)
        · rcases h with h | h <;> intro ϕ <;> linarith [ϕ.1, ϕ.2],
      setIntegral_union (disjoint_left.mpr λ _ ϖ ϕ ↦ by simp only [mem_Iic, mem_Ioi] at ϖ ϕ; linarith)
        measurableSet_Ioi ό.integrableOn ό.integrableOn] at ϖ
    rw [← ϖ]; ring
  have ϐ := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g (⟨a, -T⟩ : ℂ) (⟨c, T⟩ : ℂ)
    (λ s hs ↦ by
      simp only [mem_reProdIm, uIcc_of_le Ϗ, uIcc_of_le (show -T ≤ T by linarith)] at hs
      exact (ϙ s (by linarith [hs.1.1]) (H s hs.1.1 hs.1.2 (abs_le.mpr hs.2)).1).differentiableWithinAt)
  simp only [smul_eq_mul, show ∀ t : ℝ, (c : ℂ) + (t : ℂ) * I = ź c t by intro; dsimp [ź]; ring,
    show ∀ t : ℝ, (a : ℂ) + (t : ℂ) * I = ź a t by intro; dsimp [ź]; ring] at ϐ
  have Ϟ : (∫ t in -T..T, g (ź c t)) = (∫ t in -T..T, g (ź a t)) +
      I * (∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)) - I * (∫ x in a..c, g ((x : ℂ) + (T : ℝ) * I)) := by
    have ϣ := congr_arg ((-I) * ·) ϐ
    simp only [mul_zero, mul_add, mul_sub, neg_mul, ← mul_assoc, I_mul_I, neg_neg, one_mul] at ϣ
    linear_combination ϣ
  have ϧ : ‖∫ t in -T..T, g (ź a t)‖ ≤ 4 * M * Y ^ (a + 1) * T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M * Y ^ (a + 1)) λ t ώ ↦ ?_).trans_eq
      (by rw [sub_neg_eq_add, ĸ (by linarith)]; ring)
    rw [uIoc_of_le (by linarith)] at ώ
    have Ϝ := (H (ź a t) (by simp [ź, mul_re]) (by simp [ź, mul_re]; exact Ϗ)
      (by simp only [ź, add_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul, zero_add]; exact abs_le.mpr ⟨ώ.1.le, ώ.2⟩)).2
    dsimp [g, Ń7, κ]; rw [ē, ē, norm_inv, ← ė, neg_div, norm_neg, ě ύ]
    simp only [ź, add_re, ofReal_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero]
    have ϡ : 1 / 2 ≤ ‖ź a t‖ := by have := abs_re_le_norm (ź a t); simp [ź, mul_re] at this; linarith [le_abs_self a]
    have Ϡ : 1 ≤ ‖ź a t + 1‖ := by have := abs_re_le_norm (ź a t + 1); simp [ź, mul_re] at this; linarith [le_abs_self (a + 1)]
    exact (div_le_div₀ (by positivity) (Ą Ϝ (Ď ύ.le _)) (by norm_num : (0 : ℝ) < 1 / 2)
      (show 1 / 2 ≤ ‖ź a t * (ź a t + 1)‖ by rw [ē]; nlinarith)).trans_eq (by ring)
  have Ϙ : ∀ sgn : ℝ, |sgn| = T → ‖∫ x in a..c, g ((x : ℂ) + (sgn : ℂ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := λ sgn hsgn ↦ by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * Y ^ (c + 1) / T ^ 2) λ x hx ↦ ?_).trans ?_
    · rw [uIoc_of_le Ϗ] at hx
      have Ϝ := (H ((x : ℂ) + (sgn : ℂ) * I) (by simp [mul_re]; exact hx.1.le) (by simp [mul_re]; exact hx.2) (by simp [mul_im, hsgn])).2
      dsimp [g, Ń7, κ]; rw [ē, ē, norm_inv, ← ė, neg_div, norm_neg, ě ύ]
      simp only [add_re, ofReal_re, one_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero]
      have ϡ : T ≤ ‖(x : ℂ) + (sgn : ℂ) * I‖ := by simpa [mul_im, hsgn] using abs_im_le_norm ((x : ℂ) + (sgn : ℂ) * I)
      have Ϡ : T ≤ ‖(x : ℂ) + (sgn : ℂ) * I + 1‖ := by simpa [mul_im, hsgn] using abs_im_le_norm ((x : ℂ) + (sgn : ℂ) * I + 1)
      exact div_le_div₀ (by positivity) (Ġ Ϝ (Č ϛ (by linarith [hx.2])) (by positivity) ϥ)
        (by positivity) (by rw [ē, sq]; exact Ġ ϡ Ϡ ϋ.le (Ĕ _))
    · rw [Ę (sub_nonneg.mpr Ϗ)]
      exact (ă (show c - a ≤ 2 by linarith) (by positivity)).trans_eq (by ring)
  change ‖∫ t : ℝ, g (ź c t)‖ ≤ _; rw [ϝ]
  have Ϩ := ϗ _ ό ϓ
  have ϩ : ‖∫ t in Iic (-T), g (ź c t)‖ ≤ (6 / (c - 1) ^ 2) * Y ^ (c + 1) / T := by
    rw [show ∫ t in Iic (-T), g (ź c t) = ∫ t in Ioi T, g (ź c (-t)) by
      simpa using integral_comp_neg_Iic (-T) (λ t : ℝ ↦ g (ź c (-t)))]
    exact ϗ _ ό.comp_neg λ t ↦ by simpa [neg_sq] using ϓ (-t)
  have ϑ : ‖∫ t in -T..T, g (ź c t)‖ ≤ 4 * M * Y ^ (a + 1) * T + 4 * M * Y ^ (c + 1) / T ^ 2 := by
    rw [Ϟ]
    have Ϭ : ‖I * ∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := by
      rw [ē, norm_I, one_mul]; simpa using Ϙ (-T) (by rw [abs_neg, ĸ ϋ])
    have ϫ : ‖I * ∫ x in a..c, g ((x : ℂ) + (T : ℝ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := by
      rw [ē, norm_I, one_mul]; exact Ϙ T (ĸ ϋ)
    set H := M * Y ^ (c + 1) / T ^ 2
    linarith [Ī ((∫ t in -T..T, g (ź a t)) + I * ∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I))
        (I * ∫ x in a..c, g ((x : ℂ) + (T : ℝ) * I)),
      ĩ (∫ t in -T..T, g (ź a t)) (I * ∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)),
      show 4 * M * Y ^ (c + 1) / T ^ 2 = 4 * H by dsimp [H]; ring,
      show 2 * M * Y ^ (c + 1) / T ^ 2 = 2 * H by dsimp [H]; ring]
  set E := (6 / (c - 1) ^ 2) * Y ^ (c + 1) / T
  linarith [ĩ ((∫ t in -T..T, g (ź c t)) + ∫ t in Iic (-T), g (ź c t)) (∫ t in Ioi T, g (ź c t)),
    ĩ (∫ t in -T..T, g (ź c t)) (∫ t in Iic (-T), g (ź c t)),
    show (12 / (c - 1) ^ 2) * Y ^ (c + 1) / T = 2 * E by dsimp [E]; ring]
lemma Ŀ9
    (Ϗ : ∀ A B : ℝ, 0 < A → 0 < B →
      ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [Ć q] (χ : Ā q), χ ≠ 1 → χ.IsPrimitive →
        (q : ℝ) ≤ (Ă X) ^ B → ∀ s : ℂ, |s.re - 1| ≤ 1 / Real.sqrt (Ă X) →
        |s.im| ≤ (Ă X) ^ A →
        χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ Real.sqrt (Ă X)) :
    ∀ B A : ℝ, 0 < B → 0 < A → ∃ K > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (q : ℕ) [Ć q] (χ : Ā q), χ.IsPrimitive → χ ≠ 1 →
        (q : ℝ) ≤ (Ă n) ^ B →
        ‖∑ k ∈ Ě 1 n, (ā k : ℂ) * χ k‖ ≤ K * n / (Ă n) ^ A := by
  intro B A Ϫ ϶; refine ⟨1000, by norm_num, ?_⟩
  have ϥ : ∀ᶠ n : ℕ in atTop, 4 ≤ Ă (n : ℝ) :=
    (Real.tendsto_log_atTop.comp ğ).eventually (eventually_ge_atTop (4 : ℝ))
  have ϕ : ∀ᶠ n : ℕ in atTop, (Ă (n : ℝ)) ^ (A + 2) ≤ n := by
    filter_upwards [ğ.eventually
      (((isLittleO_log_rpow_rpow_atTop (A + 2) zero_lt_one).def zero_lt_one).and (ĳ (1 : ℝ)))] with n hn
    simpa [Real.norm_of_nonneg (Ď (Đ hn.2) _),
      Real.norm_of_nonneg (Į hn.2), Real.rpow_one] using hn.1
  have ύ : ∀ᶠ n : ℕ in atTop, (Ă (n : ℝ)) ^ (4 * A + 13) ≤ Real.exp (Real.sqrt (Ă (n : ℝ))) := by
    filter_upwards [(Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp ğ)).eventually
        ((isLittleO_rpow_exp_atTop (8 * A + 26)).def zero_lt_one), ϥ] with n hu h4
    simp only [Function.comp_apply] at hu h4
    rw [Real.norm_of_nonneg (Ď (Real.sqrt_nonneg _) _), Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hu
    rwa [show (Real.sqrt (Ă (n : ℝ))) ^ (8 * A + 26) = (Ă (n : ℝ)) ^ (4 * A + 13) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; congr 1; ring] at hu
  filter_upwards [ğ.eventually (Ϗ (2 * A + 10) B (by linarith) Ϫ),
    ϥ, ϕ, ύ, eventually_ge_atTop 4] with n H hL4 ϕ ύ hn4
  intro q _ χ ϧ ϣ Ϧ
  set L := Ă (n : ℝ); set a := 1 - 1 / Real.sqrt L; set c := 1 + 1 / L
  set T := L ^ (2 * A + 10); set h := (n : ℝ) / L ^ (A + 2)
  set U := (n : ℝ) ^ 2 / L ^ (2 * A + 2); set V := (n : ℝ) / L ^ A
  have ϊ : 0 < L := by linarith
  have ϋ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ϴ : 0 ≤ U := by positivity
  have ϳ : 0 ≤ V := by positivity
  have ϛ : 2 ≤ Real.sqrt L := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have ϖ : Real.sqrt L ≤ L := by nlinarith [Real.sq_sqrt ϊ.le]
  have ϩ : 1 / 2 ≤ a := by dsimp [a]; linarith [ı (by norm_num) ϛ]
  have Ϡ : 1 < c := by dsimp [c]; linarith [one_div_pos.mpr ϊ]
  have ϟ : c ≤ 2 := by dsimp [c]; linarith [(div_le_one ϊ).mpr (by linarith : 1 ≤ L)]
  have ϐ : 1 ≤ T := Real.one_le_rpow (by linarith) (by linarith)
  have ώ : 0 < h := by positivity
  have ϰ : 1 ≤ h := by dsimp [h]; rwa [one_le_div (by positivity)]
  have ϯ : h ≤ n := div_le_self ϋ.le (Real.one_le_rpow (by linarith) (by linarith))
  have Ϥ : ∀ Y : ℝ, (n : ℝ) ≤ Y → Y ≤ 2 * n → ‖Ń5 χ Y‖ ≤ 400 * U := λ Y hYn hY2 ↦ by
    have ϱ : 0 < Y := ϋ.trans_le hYn
    have ϵ := ń1 χ ϣ ((show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)).trans hYn) ϩ
      (by dsimp [a, c]; linarith [one_div_pos.mpr ϊ, one_div_pos.mpr (by linarith : 0 < Real.sqrt L)]) Ϡ ϟ ϐ
      (Real.sqrt_nonneg L) λ s ό ϔ Ϛ ↦
        H q χ ϣ ϧ Ϧ s (abs_le.mpr ⟨by linarith, by linarith [ı (by linarith) ϖ]⟩) Ϛ
    have ϡ : Y ^ (c + 1) ≤ 24 * (n : ℝ) ^ 2 := by
      have ό : Y ^ (c + 1) ≤ (2 : ℝ) ^ (c + 1) * (n : ℝ) ^ (c + 1) := by
        rw [← Real.mul_rpow (by norm_num) ϋ.le]; exact ķ (by positivity) hY2 (by linarith)
      have ϔ : (2 : ℝ) ^ (c + 1) ≤ 8 := (Č (by norm_num) (by linarith : c + 1 ≤ (3 : ℝ))).trans_eq (by norm_num)
      have Ϛ : (n : ℝ) ^ (c + 1) ≤ 3 * (n : ℝ) ^ 2 := by
        rw [show c + 1 = 2 + 1 / L by dsimp [c]; ring, ď ϋ, Real.rpow_two,
          Real.rpow_def_of_pos ϋ, mul_one_div_cancel ϊ.ne']
        nlinarith [Real.exp_one_lt_d9, sq_nonneg (n : ℝ)]
      exact ό.trans ((Ġ ϔ Ϛ (by positivity) (by norm_num)).trans_eq (by ring))
    have ϲ : Y ^ (a + 1) ≤ 4 * (n : ℝ) ^ 2 / Real.exp (Real.sqrt L) := by
      have ό : Y ^ (a + 1) ≤ (2 : ℝ) ^ (a + 1) * (n : ℝ) ^ (a + 1) := by
        rw [← Real.mul_rpow (by norm_num) ϋ.le]; exact ķ (by positivity) hY2 (by linarith)
      have ϔ : (2 : ℝ) ^ (a + 1) ≤ 4 := (Č (by norm_num)
        (by dsimp [a]; linarith [one_div_pos.mpr (by linarith : 0 < Real.sqrt L)] : a + 1 ≤ (2 : ℝ))).trans_eq (by norm_num)
      rw [show (n : ℝ) ^ (a + 1) = (n : ℝ) ^ 2 / Real.exp (Real.sqrt L) by
        rw [show a + 1 = 2 + -(1 / Real.sqrt L) by dsimp [a]; ring, ď ϋ, Real.rpow_two,
          Real.rpow_def_of_pos ϋ, show L * -(1 / Real.sqrt L) = -Real.sqrt L by
            field_simp [(by linarith : 0 < Real.sqrt L).ne']; linarith [Real.mul_self_sqrt ϊ.le],
          Real.exp_neg, ė]] at ό
      exact ό.trans ((Ą ϔ (by positivity)).trans_eq (by ring))
    have Ϯ : (12 / (c - 1) ^ 2) * Y ^ (c + 1) / T ≤ 288 * U := by
      rw [show c - 1 = 1 / L by dsimp [c]; ring, one_div_pow, one_div, div_inv_eq_mul]
      have ό : L ^ (2 * A + 2) * L ^ 2 / T ≤ 1 := by
        rw [← Real.rpow_natCast L 2, ← ď ϊ, div_le_one (by positivity)]
        exact Č (by linarith) (by norm_num; linarith)
      refine ((Ķ (ă ϡ (by positivity)) (by positivity)).trans_eq ?_).trans
        ((ă ό (by positivity)).trans_eq (mul_one _))
      dsimp [U]; field_simp [(ċ ϊ (2 * A + 2)).ne', (ĭ ϐ).ne']; ring
    have ϭ : 4 * Real.sqrt L * Y ^ (a + 1) * T ≤ 16 * U := by
      have ϙ : L ^ (4 * A + 13) = L ^ (2 * A + 2) * L * L ^ (2 * A + 10) := by
        rw [show 4 * A + 13 = (2 * A + 2) + 1 + (2 * A + 10) by ring, ď ϊ, ď ϊ, Real.rpow_one]
      have ό : 4 * Real.sqrt L * Y ^ (a + 1) * T ≤ 4 * L * (4 * (n : ℝ) ^ 2 / Real.exp (Real.sqrt L)) * T := by gcongr
      refine (ό.trans_eq ?_).trans ((ă ((div_le_one (Real.exp_pos _)).mpr ύ) (by positivity)).trans_eq (mul_one _))
      dsimp [U, T]; rw [ϙ]; field_simp [(ċ ϊ (2 * A + 2)).ne', (Real.exp_pos _).ne']; ring
    have Ϭ : 4 * Real.sqrt L * Y ^ (c + 1) / T ^ 2 ≤ 48 * U := by
      have ό : L ^ (2 * A + 2) * L / T ^ 2 ≤ 1 / 2 := by
        dsimp [T]; rw [div_le_iff₀ (by positivity), ← Real.rpow_add_one ϊ.ne', ← Real.rpow_natCast _ 2, ← Real.rpow_mul ϊ.le]
        have ϸ : L ^ (2 * A + 2 + 1) * 2 ≤ L ^ (2 * A + 2 + 1 + 1) := by
          rw [Real.rpow_add_one ϊ.ne' (2 * A + 2 + 1)]; exact ă (by linarith) (Ď ϊ.le _)
        have Ϸ : L ^ (2 * A + 2 + 1 + 1) ≤ L ^ ((2 * A + 10) * (2 : ℝ)) :=
          Č (by linarith) (by linarith)
        rw [Nat.cast_ofNat]; linarith
      have ϔ : 4 * Real.sqrt L * Y ^ (c + 1) / T ^ 2 ≤ 4 * L * (24 * (n : ℝ) ^ 2) / T ^ 2 := by gcongr
      refine (ϔ.trans_eq ?_).trans ((ă ό (show 0 ≤ 96 * U by positivity)).trans_eq (by ring))
      dsimp [U]; field_simp [(ċ ϊ (2 * A + 2)).ne', (ĭ ϐ).ne']; ring
    linarith
  have Ϝ : n ≤ ⌊(n : ℝ) + h⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by linarith)
  have Ϟ : (h : ℂ) * (∑ k ∈ Ě 1 n, (ā k : ℂ) * χ k) =
      Ń5 χ ((n : ℝ) + h) - Ń5 χ (n : ℝ) -
      (∑ k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊, (ā k : ℂ) * χ k * ((((n : ℝ) + h : ℝ) : ℂ) - k)) := by
    dsimp [Ń5]; rw [Nat.floor_natCast,
      show Ě 1 ⌊(n : ℝ) + h⌋₊ = Ě 1 n ∪ Finset.Ioc n ⌊(n : ℝ) + h⌋₊ by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr λ _ a b ↦ by simp only [Finset.mem_Icc, Finset.mem_Ioc] at a b; omega),
      add_sub_right_comm, add_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl λ _ _ ↦ by push_cast; ring
  have Ϣ : ‖∑ k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊, (ā k : ℂ) * χ k * ((((n : ℝ) + h : ℝ) : ℂ) - k)‖ ≤
      h * ((h + 1) * Ă ((n : ℝ) + h)) := by
    refine (norm_sum_le _ _).trans ((Ļ (g := λ _ ↦ h * Ă ((n : ℝ) + h)) λ k hk ↦ ?_).trans ?_)
    · rw [Finset.mem_Ioc] at hk
      have ϝ : (k : ℝ) ≤ n + h := (Nat.cast_le.mpr hk.2).trans (Nat.floor_le (by positivity))
      rw [ē, ē, norm_real, Ē, Ę (Ĉ k),
        show ((((n : ℝ) + h : ℝ) : ℂ) - k) = (((n : ℝ) + h - k : ℝ) : ℂ) by push_cast; ring,
        norm_real, Ē, Ę (by linarith)]
      have ό : ā k * ‖χ k‖ ≤ Ă ((n : ℝ) + h) :=
        (İ (Ĉ k) (χ.norm_le_one k)).trans
          (ArithmeticFunction.vonMangoldt_le_log.trans (đ (Nat.cast_pos.mpr (by omega)) ϝ))
      exact (Ġ ό (show (n : ℝ) + h - k ≤ h by linarith [show (n : ℝ) < k from Nat.cast_lt.mpr hk.1])
        (by linarith) (Đ (by linarith))).trans_eq (mul_comm _ _)
    · rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      have Ϩ : ((⌊(n : ℝ) + h⌋₊ - n : ℕ) : ℝ) ≤ h + 1 := by rw [Nat.cast_sub Ϝ]; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ n + h)]
      exact (Ą Ϩ (ĕ ώ.le (Đ (by linarith)))).trans_eq (by ring)
  have ϑ := congr_arg norm Ϟ
  rw [ē, norm_real, Ē, ĸ ώ] at ϑ
  have ϓ : h * ‖∑ k ∈ Ě 1 n, (ā k : ℂ) * χ k‖ ≤
      800 * U + h * ((h + 1) * Ă ((n : ℝ) + h)) := by
    linarith [Ϥ ((n : ℝ) + h) (by linarith) (by linarith), Ϥ (n : ℝ) le_rfl (by linarith),
      Ī (Ń5 χ ((n : ℝ) + h) - Ń5 χ (n : ℝ))
        (∑ k ∈ Finset.Ioc n ⌊(n : ℝ) + h⌋₊, (ā k : ℂ) * χ k * ((((n : ℝ) + h : ℝ) : ℂ) - k)),
      Ī (Ń5 χ ((n : ℝ) + h)) (Ń5 χ (n : ℝ))]
  have Ϙ : 800 * U / h = 800 * V := by
    dsimp [U, V, h]; rw [show L ^ (2 * A + 2) = L ^ A * L ^ (A + 2) by rw [← ď ϊ]; congr 1; ring]
    field_simp [ϋ.ne', (ċ ϊ A).ne', (ċ ϊ (A + 2)).ne']
  have ϫ : (h + 1) * Ă ((n : ℝ) + h) ≤ 4 * V := by
    have ό := đ (by positivity) (show (n : ℝ) + h ≤ 2 * n by linarith)
    rw [ĺ (by norm_num) ϋ.ne'] at ό
    have ϒ : Ă ((n : ℝ) + h) ≤ 2 * L := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine ((Ġ (show h + 1 ≤ 2 * h by linarith) ϒ (Đ (by linarith)) (by positivity)).trans_eq ?_).trans
      ((ă ((div_le_one ϊ).mpr (by linarith : 1 ≤ L)) (by positivity)).trans_eq (mul_one _))
    dsimp [h, V]; rw [show L ^ (A + 2) = L ^ A * L ^ 2 by rw [← Real.rpow_natCast L 2, ← ď ϊ]; push_cast; rfl]
    field_simp [(ċ ϊ A).ne', ϊ.ne']; ring
  have ϗ := (le_div_iff₀' ώ).mpr ϓ
  rw [add_div, mul_div_cancel_left₀ _ ώ.ne', Ϙ] at ϗ
  rw [show 1000 * (n : ℝ) / L ^ A = 1000 * V by dsimp [V]; ring]; linarith
end P
end

namespace V
open Filter Finset
open scoped Topology

lemma Ń0 (ϝ : ∀ B A : ℝ, 0 < B → 0 < A → ∃ K > (0 : ℝ), ∀ᶠ X : ℕ in atTop,
    ∀ (d : ℕ) [Ć d] (χ : Ā d), χ.IsPrimitive → χ ≠ 1 → (d : ℝ) ≤ Ă X ^ B →
    ‖∑ n ∈ Icc 1 X, (ā n : ℂ) * χ n‖ ≤ K * X / Ă X ^ A) :
    ∀ A B : ℝ, 0 < A → 0 < B → ∃ C > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
    ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Ă x ^ B → ∀ χ : Ā d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
    ‖∑ n ∈ Icc 1 y, (ā n : ℂ) * χ n‖ ≤ C * x / Ă x ^ A := by
  intro A B Ϛ Ϣ
  obtain ⟨K, Ϩ, h⟩ := ϝ (B + 1) A (by linarith) Ϛ
  obtain ⟨T, Ϡ⟩ := eventually_atTop.mp h
  refine ⟨max 1 (K * (2 : ℝ) ^ A), ĭ (le_max_left _ _), ?_⟩
  have ϥ := ğ.eventually (Real.tendsto_sqrt_atTop.eventually (ĳ (max 3 (T : ℝ))))
  have Ϥ := ğ.eventually (Real.tendsto_log_atTop.eventually (ĳ (2 * (2 : ℝ) ^ B)))
  have ϣ := ğ.eventually ((((isLittleO_log_rpow_rpow_atTop (A + 1) (by norm_num : (0 : ℝ) < 1 / 2)).def zero_lt_one).and (ĳ (1 : ℝ))).mono λ X hX ↦ by
    simpa only [Real.norm_of_nonneg (Ď (Đ hX.2) _), Real.norm_of_nonneg (Ď (Į hX.2) _), one_mul] using hX.1)
  filter_upwards [ϥ, Ϥ, ϣ] with x ϙ ϒ ϐ
  intro d ϧ ϗ χ ϕ ϛ y Ϝ
  let _ : Ć d := ⟨by omega⟩
  rw [← Real.sqrt_eq_rpow] at ϐ
  have Ϙ : 3 ≤ Real.sqrt x := (le_max_left 3 _).trans ϙ
  have ϑ : 0 < Real.sqrt x := by linarith
  have ϊ : 0 < (x : ℝ) := Real.sqrt_pos.mp ϑ
  have ύ : 0 < Ă x := Ĳ (by positivity : 0 < 2 * (2 : ℝ) ^ B) ϒ
  have Ϗ : (y : ℝ) ≤ x := Nat.cast_le.mpr Ϝ
  by_cases ώ : (y : ℝ) ≤ Real.sqrt x
  · have ϖ : ‖∑ n ∈ Icc 1 y, (ā n : ℂ) * χ n‖ ≤ Real.sqrt x * Ă x := by
      have ϔ : (1 : ℝ) ≤ x := by nlinarith [Real.sq_sqrt ϊ.le]
      refine (norm_sum_le _ _).trans ((Ļ (g := λ _ ↦ Ă x) λ n hn ↦ ?_).trans ?_)
      · rw [ē, Ĭ, Ē, Ę (Ĉ n)]
        exact (İ (Ĉ n) (χ.norm_le_one n)).trans
          (ArithmeticFunction.vonMangoldt_le_log.trans (đ (Nat.cast_pos.mpr (mem_Icc.mp hn).1) ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans Ϗ)))
      · simpa [Nat.card_Icc] using Ą ώ (Đ ϔ)
    refine ϖ.trans ?_
    calc Real.sqrt x * Ă x
        ≤ ((x : ℝ) / Ă x ^ (A + 1)) * Ă x := Ą ((le_div_iff₀ (ċ ύ _)).mpr
          ((ă ϐ (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt ϊ.le))) ύ.le
      _ = (x : ℝ) / Ă x ^ A := by rw [ď ύ, Real.rpow_one]; field_simp
      _ ≤ _ := by gcongr; exact le_mul_of_one_le_left ϊ.le (le_max_left _ _)
  · have ϓ : Real.sqrt x ≤ y := le_of_not_ge ώ
    have Ϧ : 3 ≤ (y : ℝ) := Ϙ.trans ϓ
    have ό : 0 < Ă y := Ĺ (by linarith)
    have ϋ : Ă x ≤ 2 * Ă y := by have h := đ ϑ ϓ; rw [Real.log_sqrt ϊ.le] at h; linarith
    have Ϟ : (d : ℝ) ≤ Ă y ^ (B + 1) := by
      calc (d : ℝ) ≤ Ă x ^ B := ϗ
        _ ≤ (2 * Ă y) ^ B := ķ ύ.le ϋ Ϣ.le
        _ = (2 : ℝ) ^ B * Ă y ^ B := Real.mul_rpow (by norm_num) ό.le
        _ ≤ Ă y * Ă y ^ B := Ą (by linarith) (by positivity)
        _ = Ă y ^ (B + 1) := by rw [ď ό, Real.rpow_one]; ring
    have ϡ := Ϡ y (by exact_mod_cast ((le_max_right 3 _).trans ϙ).trans ϓ) d χ ϕ ϛ Ϟ
    have ϟ : Ă x ^ A ≤ (2 : ℝ) ^ A * Ă y ^ A := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ό.le]; exact ķ ύ.le ϋ Ϛ.le
    refine ϡ.trans (le_trans (show K * y / Ă y ^ A ≤ K * (2 : ℝ) ^ A * x / Ă x ^ A from
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
        calc K * y * Ă x ^ A ≤ K * y * ((2 : ℝ) ^ A * Ă y ^ A) := ă ϟ (by positivity)
          _ = (K * (2 : ℝ) ^ A * Ă y ^ A) * y := by ring
          _ ≤ (K * (2 : ℝ) ^ A * Ă y ^ A) * x := ă Ϗ (by positivity)
          _ = K * (2 : ℝ) ^ A * x * Ă y ^ A := by ring))
      (by gcongr; exact le_max_right (1 : ℝ) _))
end V

end
theorem OMA_SW5_H1.sol :
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C > (0:ℝ), ∀ᶠ x : ℕ in Filter.atTop,
    ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (Real.log x)^B →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
      ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤ C*x/(Real.log x)^A :=
  V.Ń0 (P.Ŀ9 B.ł1)
end RatioSW
section
noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.LargeSieve


def primitiveCharacters (q : Nat) : Finset (DirichletCharacter Complex q) := by
  classical
  exact Finset.univ.filter DirichletCharacter.IsPrimitive


end BombieriVinogradov.LargeSieve
end

section
noncomputable section

open Finset
open scoped BigOperators

namespace BombieriVinogradov.VaughanMeanValue

open BombieriVinogradov.LargeSieve


def psiCharacterSum (y q : Nat) (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Icc 1 y,
    (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q)


def maximalPsiNorm (x : Real) {q : Nat}
    (chi : DirichletCharacter Complex q) : Real :=
  (range (⌊x⌋₊ + 1)).sup' (by simp) fun y => ‖psiCharacterSum y q chi‖


end BombieriVinogradov.VaughanMeanValue
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov


noncomputable def nonprincipalPrimitiveMaximalSum (X : Real) (q : Nat) : Real :=
  Finset.sum ((LargeSieve.primitiveCharacters q).erase 1)
    (fun chi => VaughanMeanValue.maximalPsiNorm X chi)


noncomputable def primitiveConductorMean (X : Real) (Q : Nat) : Real :=
  Finset.sum (Finset.Icc 1 Q)
    (fun d => nonprincipalPrimitiveMaximalSum X d / (d.totient : Real))

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov


noncomputable def psiGlobal (x : Nat) : Real :=
  Finset.sum (Finset.Icc 1 x) ArithmeticFunction.vonMangoldt


noncomputable def psiProgression (x N : Nat) (a : ZMod N) : Real :=
  Finset.sum (Finset.Icc 1 x)
    (fun n => if a = (n : ZMod N) then ArithmeticFunction.vonMangoldt n else 0)

end BombieriVinogradov.WeightedBombieriVinogradov
end
section
namespace BombieriVinogradov.DirichletCharacter


theorem primitiveCharacter_ne_one_of_ne_one {N : Nat} [NeZero N]
    (chi : _root_.DirichletCharacter Complex N) (hchi : chi ≠ 1) :
    chi.primitiveCharacter ≠ 1 := by
  intro hprimitive
  apply hchi
  rw [← chi.changeLevel_primitiveCharacter, hprimitive]
  simp

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem primitive_sigma_eq_of_lift_eq {d e N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (he : Dvd.dvd e N)
    (chi : _root_.DirichletCharacter Complex d) (psi : _root_.DirichletCharacter Complex e)
    (hchi : chi.IsPrimitive) (hpsi : psi.IsPrimitive)
    (h : _root_.DirichletCharacter.changeLevel hd chi =
      _root_.DirichletCharacter.changeLevel he psi) :
    (Sigma.mk d chi : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) =
      Sigma.mk e psi := by
  have hConductor := congrArg
    (fun eta : _root_.DirichletCharacter Complex N => eta.conductor) h
  rw [_root_.DirichletCharacter.conductor_changeLevel,
    _root_.DirichletCharacter.conductor_changeLevel] at hConductor
  rw [(_root_.DirichletCharacter.isPrimitive_def chi).mp hchi,
    (_root_.DirichletCharacter.isPrimitive_def psi).mp hpsi] at hConductor
  subst e
  have hChar := _root_.DirichletCharacter.changeLevel_injective hd h
  cases hChar
  rfl

theorem primitiveCharacter_sigma_changeLevel_eq {d N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (chi : _root_.DirichletCharacter Complex d)
    (hchi : chi.IsPrimitive) :
    (Sigma.mk (_root_.DirichletCharacter.changeLevel hd chi).conductor
      (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter :
        Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) = Sigma.mk d chi := by
  exact primitive_sigma_eq_of_lift_eq
    (_root_.DirichletCharacter.changeLevel hd chi).conductor_dvd_level hd
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter chi
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter_isPrimitive hchi
    (_root_.DirichletCharacter.changeLevel hd chi).changeLevel_primitiveCharacter

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem sum_nonprincipal_eq_sum_primitive_conductors {N : Nat} [NeZero N]
    (F : (q : Nat) -> _root_.DirichletCharacter Complex q -> Real) :
    Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => F chi.conductor chi.primitiveCharacter) =
    Finset.sum N.divisors (fun q =>
      Finset.sum ((LargeSieve.primitiveCharacters q).erase 1) (F q)) := by
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p hp => _root_.DirichletCharacter.changeLevel
      (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2)
    ?mem ?inj ?surj ?weight
  case mem =>
    intro p hp
    have hChar := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
    apply Finset.mem_erase.mpr
    exact And.intro
      (fun h => hChar ((_root_.DirichletCharacter.changeLevel_eq_one_iff _).mp h))
      (Finset.mem_univ _)
  case inj =>
    intro p hp q hq h
    exact primitive_sigma_eq_of_lift_eq _ _ p.2 q.2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).2).2 h
  case surj =>
    intro chi hchi
    exact Exists.intro (Sigma.mk chi.conductor chi.primitiveCharacter)
      (Exists.intro (Finset.mem_sigma.mpr (And.intro
        (Nat.mem_divisors.mpr (And.intro chi.conductor_dvd_level (NeZero.ne N)))
        (Finset.mem_erase.mpr (And.intro
          (primitiveCharacter_ne_one_of_ne_one chi (Finset.mem_erase.mp hchi).1)
          (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
            chi.primitiveCharacter_isPrimitive)))))) chi.changeLevel_primitiveCharacter)
  case weight =>
    intro p hp
    exact (congrArg (fun z : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q) =>
      F z.1 z.2) (primitiveCharacter_sigma_changeLevel_eq
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2)).symm

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem card_nonprincipal_add_one_eq_totient {N : Nat} [NeZero N] :
    (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card + 1 = N.totient := by
  have hCard := Finset.card_erase_add_one
    (Finset.mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [Finset.card_univ, <- Nat.card_eq_fintype_card,
    _root_.DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex N] at hCard
  exact hCard

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov

theorem exists_primeFactor_pow_with_log_bound
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (Nat.Coprime n N)) (hPrimePow : IsPrimePow n) :
    exists p k : Nat, And ((N.primeFactors : Set Nat) p)
      (And (0 < k) (And (k <= Nat.log 2 x) (n = p ^ k))) := by
  have hWitness := (isPrimePow_nat_iff_bounded_log n).mp hPrimePow
  let k : Nat := hWitness.choose
  have hkBound : k <= Nat.log 2 n := hWitness.choose_spec.1
  have hkPos : 0 < k := hWitness.choose_spec.2.1
  have hPrimeWitness : exists p : Nat,
      And (p <= n) (And (n = p ^ k) (Nat.Prime p)) := hWitness.choose_spec.2.2
  let p : Nat := hPrimeWitness.choose
  have hPower : n = p ^ k := hPrimeWitness.choose_spec.2.1
  have hPrime : Nat.Prime p := hPrimeWitness.choose_spec.2.2
  have hDiv : Dvd.dvd p N := by
    by_cases h : Dvd.dvd p N
    case pos => exact h
    case neg =>
      have hCoprime : Nat.Coprime p N := hPrime.coprime_iff_not_dvd.mpr h
      have hPowerCoprime : Nat.Coprime (p ^ k) N := hCoprime.pow_left k
      have hNCoprime : Nat.Coprime n N := by
        rw [hPower]
        exact hPowerCoprime
      exact False.elim (hBad hNCoprime)
  have hpMem : (N.primeFactors : Set Nat) p :=
    Nat.mem_primeFactors.mpr (And.intro hPrime (And.intro hDiv hN))
  have hLogMono : Nat.log 2 n <= Nat.log 2 x := Nat.log_mono_right hn
  exact Exists.intro p (Exists.intro k
    (And.intro hpMem (And.intro hkPos (And.intro (hkBound.trans hLogMono) hPower))))

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem badPrimePower_dvd_level_pow_log
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (Nat.Coprime n N)) (hPrimePow : IsPrimePow n) :
    Dvd.dvd n (N ^ Nat.log 2 x) := by
  have hWitness := exists_primeFactor_pow_with_log_bound hN hn hBad hPrimePow
  let p : Nat := hWitness.choose
  let k : Nat := hWitness.choose_spec.choose
  have hData := hWitness.choose_spec.choose_spec
  have hDiv : Dvd.dvd p N := (Nat.mem_primeFactors.mp hData.1).2.1
  have hExponent : k <= Nat.log 2 x := hData.2.2.1
  have hPower : n = p ^ k := hData.2.2.2
  have hPowerDiv : Dvd.dvd (p ^ k) (N ^ Nat.log 2 x) :=
    pow_dvd_pow_of_dvd_of_le hDiv hExponent
  rw [hPower]
  exact hPowerDiv

end BombieriVinogradov
end

section
namespace BombieriVinogradov

theorem nonCoprimeMangoldtSum_le_natLog_mul_log
    {N : Nat} (hN : Ne N 0) (x : Nat) :
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
      ArithmeticFunction.vonMangoldt <=
        (Nat.log 2 x : Real) * Real.log N := by
  classical
  let s : Finset Nat := (Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N))
  have hPowerNe : Ne (N ^ Nat.log 2 x) 0 := pow_ne_zero _ hN
  have hCover : forall n : Nat,
      (s.filter (fun m => Ne (ArithmeticFunction.vonMangoldt m) 0) : Set Nat) n ->
        ((N ^ Nat.log 2 x).divisors : Set Nat) n := by
    intro n hn
    have hNonzeroData :
        And ((s : Set Nat) n) (Ne (ArithmeticFunction.vonMangoldt n) 0) :=
      (Finset.mem_filter (s := s) (a := n)
        (p := fun m : Nat => Ne (ArithmeticFunction.vonMangoldt m) 0)).mp hn
    have hBadData :
        And ((Finset.Icc 1 x : Set Nat) n) (Not (Nat.Coprime n N)) :=
      (Finset.mem_filter (s := Finset.Icc 1 x) (a := n)
        (p := fun m : Nat => Not (Nat.Coprime m N))).mp hNonzeroData.1
    have hnLe : n <= x := (Finset.mem_Icc.mp hBadData.1).2
    have hDiv := badPrimePower_dvd_level_pow_log hN hnLe hBadData.2
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hNonzeroData.2)
    exact Nat.mem_divisors.mpr (And.intro hDiv hPowerNe)
  change Finset.sum s ArithmeticFunction.vonMangoldt <= _
  calc
    Finset.sum s ArithmeticFunction.vonMangoldt =
        Finset.sum (s.filter (fun n => Ne (ArithmeticFunction.vonMangoldt n) 0))
          ArithmeticFunction.vonMangoldt :=
      (Finset.sum_filter_ne_zero s).symm
    _ <= Finset.sum (N ^ Nat.log 2 x).divisors ArithmeticFunction.vonMangoldt :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((N ^ Nat.log 2 x : Nat) : Real) := ArithmeticFunction.vonMangoldt_sum
    _ = (Nat.log 2 x : Real) * Real.log N := by
      rw [Nat.cast_pow, Real.log_pow]

end BombieriVinogradov
end

section
namespace BombieriVinogradov.RealAnalysis

theorem natLog_two_le_real_log_div {x : Nat} (hx : 0 < x) :
    (Nat.log 2 x : Real) <= Real.log x / Real.log (2 : Real) := by
  have hxNe : Ne x 0 := by omega
  have hPower : 2 ^ Nat.log 2 x <= x := Nat.pow_log_le_self 2 hxNe
  have hRaw : ((2 ^ Nat.log 2 x : Nat) : Real) <= (x : Real) :=
    Nat.cast_le.mpr hPower
  norm_num only [Nat.cast_pow] at hRaw
  have hLogPower : Real.log ((2 : Real) ^ Nat.log 2 x) <= Real.log x :=
    Real.log_le_log (by positivity) hRaw
  rw [Real.log_pow] at hLogPower
  have hLogTwo : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have hLogTwoNe : Ne (Real.log (2 : Real)) 0 := by linarith
  have hCancel :
      (Real.log x / Real.log (2 : Real)) * Real.log (2 : Real) = Real.log x := by
    field_simp [hLogTwoNe]
  nlinarith

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov

theorem nonCoprimeMangoldtSum_le_log_mul_log
    {N x : Nat} (hN : Ne N 0) (hx : 0 < x) :
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
      ArithmeticFunction.vonMangoldt <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  calc
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
        ArithmeticFunction.vonMangoldt <=
          (Nat.log 2 x : Real) * Real.log N :=
      nonCoprimeMangoldtSum_le_natLog_mul_log hN x
    _ <= (Real.log x / Real.log (2 : Real)) * Real.log N :=
      mul_le_mul_of_nonneg_right (RealAnalysis.natLog_two_le_real_log_div hx)
        (Real.log_natCast_nonneg N)
    _ = Real.log N * Real.log x / Real.log (2 : Real) := by ring

end BombieriVinogradov
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem natCast_sub_primitiveCharacter_eq {N : Nat}
    (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor) =
      if Nat.Coprime n N then 0
      else -chi.primitiveCharacter (n : ZMod chi.conductor) := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    have hInt := chi.primitiveCharacter_apply_of_isCoprime
      (Nat.isCoprime_iff_coprime.mpr h)
    have hNat :
        chi.primitiveCharacter (n : ZMod chi.conductor) = chi (n : ZMod N) := by
      simpa only [Int.cast_natCast] using hInt
    rw [hNat]
    ring
  case neg =>
    rw [if_neg h]
    have hZero : chi (n : ZMod N) = 0 :=
      chi.map_nonunit (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))
    rw [hZero]
    ring

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem norm_mangoldt_mul_natCast_sub_primitive_le
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    norm ((ArithmeticFunction.vonMangoldt n : Complex) *
      (chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor))) <=
        if Nat.Coprime n N then 0 else ArithmeticFunction.vonMangoldt n := by
  rw [natCast_sub_primitiveCharacter_eq]
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h, if_pos h]
    simp only [mul_zero, norm_zero, le_refl]
  case neg =>
    simp only [h, if_false]
    rw [norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
      (chi.primitiveCharacter.norm_le_one n)

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.VaughanMeanValue

theorem norm_psiCharacterSum_sub_primitive_le_mangoldt
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (x : Nat) :
    norm (psiCharacterSum x N chi -
      psiCharacterSum x chi.conductor chi.primitiveCharacter) <=
        Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
          ArithmeticFunction.vonMangoldt := by
  classical
  unfold psiCharacterSum
  rw [<- Finset.sum_sub_distrib]
  calc
    norm (Finset.sum (Finset.Icc 1 x) (fun n =>
        (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod N) -
          (ArithmeticFunction.vonMangoldt n : Complex) *
            chi.primitiveCharacter (n : ZMod chi.conductor))) <=
        Finset.sum (Finset.Icc 1 x) (fun n => norm
          ((ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod N) -
            (ArithmeticFunction.vonMangoldt n : Complex) *
              chi.primitiveCharacter (n : ZMod chi.conductor))) := norm_sum_le _ _
    _ <= Finset.sum (Finset.Icc 1 x) (fun n =>
        if Nat.Coprime n N then 0 else ArithmeticFunction.vonMangoldt n) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [<- mul_sub]
      exact DirichletCharacter.norm_mangoldt_mul_natCast_sub_primitive_le chi n
    _ = Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
        ArithmeticFunction.vonMangoldt := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases h : Nat.Coprime n N
      case pos =>
        have hh : Not (Not (Nat.Coprime n N)) := fun hn => hn h
        rw [if_pos h, if_neg hh]
      case neg => rw [if_neg h, if_pos h]

end BombieriVinogradov.VaughanMeanValue
end

section
namespace BombieriVinogradov.VaughanMeanValue

theorem norm_psiCharacterSum_le_primitive_add_log_mul_log
    {N x : Nat} [NeZero N] (chi : _root_.DirichletCharacter Complex N) (hx : 0 < x) :
    norm (psiCharacterSum x N chi) <=
      norm (psiCharacterSum x chi.conductor chi.primitiveCharacter) +
        Real.log N * Real.log x / Real.log (2 : Real) := by
  exact (norm_le_norm_add_norm_sub' (psiCharacterSum x N chi)
    (psiCharacterSum x chi.conductor chi.primitiveCharacter)).trans
    (add_le_add (le_refl _) ((norm_psiCharacterSum_sub_primitive_le_mangoldt chi x).trans
      (nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne N) hx)))

end BombieriVinogradov.VaughanMeanValue
end

section
namespace BombieriVinogradov.RealAnalysis

theorem sum_div_add_error_div_le_sum_div_add_error
    {I : Type} (s : Finset I) (f g : I -> Real) {B t : Real}
    (ht : 0 < t) (hCard : (s.card : Real) + 1 = t)
    (hfg : forall i : I, (s : Set I) i -> f i <= g i + B) :
    Finset.sum s f / t + B / t <= Finset.sum s g / t + B := by
  have hSum := Finset.sum_le_sum hfg
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hSum
  have hDiv := div_le_div_of_nonneg_right hSum ht.le
  have hCancel : t * B / t = B := by field_simp
  calc
    Finset.sum s f / t + B / t <=
        (Finset.sum s g + (s.card : Real) * B) / t + B / t :=
      add_le_add hDiv (le_refl _)
    _ = Finset.sum s g / t + ((s.card : Real) + 1) * B / t := by ring
    _ = Finset.sum s g / t + B := by rw [hCard, hCancel]

end BombieriVinogradov.RealAnalysis
end

section
namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem ofReal_psiGlobal (x : Nat) :
    (psiGlobal x : Complex) =
      Finset.sum (Finset.Icc 1 x) (fun n => (ArithmeticFunction.vonMangoldt n : Complex)) := by
  rw [psiGlobal, Complex.ofReal_sum]

theorem ofReal_psiProgression (x N : Nat) (a : ZMod N) :
    (psiProgression x N a : Complex) =
      Finset.sum (Finset.Icc 1 x) (fun n =>
        if a = (n : ZMod N) then (ArithmeticFunction.vonMangoldt n : Complex) else 0) := by
  rw [psiProgression, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n _hn
  by_cases h : a = (n : ZMod N)
  case pos => simp only [if_pos h]
  case neg => simp only [if_neg h, Complex.ofReal_zero]

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem sum_characters_weighted_eq_totient_mul_residue
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
      chi (Inv.inv (a : ZMod N)) *
        Finset.sum s (fun n => f n * chi (n : ZMod N))) =
      (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _hn
  calc
    Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
        chi (Inv.inv (a : ZMod N)) * (f n * chi (n : ZMod N))) =
        f n * Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
          chi (Inv.inv (a : ZMod N)) * chi (n : ZMod N)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro chi _hchi
      ring
    _ = f n * (if (a : ZMod N) = (n : ZMod N) then (N.totient : Complex) else 0) := by
      rw [_root_.DirichletCharacter.sum_char_inv_mul_char_eq (R := Complex) a.isUnit]
    _ = (N.totient : Complex) *
        (if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
      by_cases h : (a : ZMod N) = (n : ZMod N)
      case pos => rw [if_pos h, if_pos h]; ring
      case neg => rw [if_neg h, if_neg h]; ring

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem totient_mul_residue_eq_nonprincipal_add_principal
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) =
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N))) +
        Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) := by
  have hOne : (1 : _root_.DirichletCharacter Complex N)
      (Inv.inv (a : ZMod N)) = 1 := by
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe (Inv.inv a)
  have hSplit := Finset.sum_erase_add
    (Finset.univ : Finset (_root_.DirichletCharacter Complex N))
    (fun chi => chi (Inv.inv (a : ZMod N)) *
      Finset.sum s (fun n => f n * chi (n : ZMod N)))
    (Finset.mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [hOne, one_mul, sum_characters_weighted_eq_totient_mul_residue] at hSplit
  exact hSplit.symm

end BombieriVinogradov.DirichletCharacter
end

section
open scoped Classical

namespace BombieriVinogradov.DirichletCharacter

theorem norm_totient_mul_residue_sub_sum_le
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    norm ((N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) -
          Finset.sum s f) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
      norm (Finset.sum s f - Finset.sum s (fun n => f n *
        (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) := by
  have hRest :
      norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N)))) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro chi _hchi
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (chi.norm_le_one (Inv.inv (a : ZMod N)))
  calc
    norm ((N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) -
          Finset.sum s f) =
      norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N))) -
        (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)))) := by
      rw [totient_mul_residue_eq_nonprincipal_add_principal]
      congr 1
      ring
    _ <= norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
        norm (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) := norm_sub_le _ _
    _ <= Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
        norm (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) :=
      add_le_add hRest (le_refl _)

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem principal_natCast_eq_indicator (N n : Nat) :
    (1 : _root_.DirichletCharacter Complex N) (n : ZMod N) =
      if Nat.Coprime n N then 1 else 0 := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)
  case neg =>
    rw [if_neg h]
    exact (1 : _root_.DirichletCharacter Complex N).map_nonunit
      (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem sum_sub_principal_eq_sum_filter (N : Nat)
    (s : Finset Nat) (f : Nat -> Complex) :
    Finset.sum s f - Finset.sum s (fun n =>
      f n * (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) =
      Finset.sum (s.filter (fun n => Not (Nat.Coprime n N))) f := by
  rw [<- Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _hn
  rw [principal_natCast_eq_indicator]
  by_cases h : Nat.Coprime n N
  case pos =>
    have hNot : Not (Not (Nat.Coprime n N)) := fun hBad => hBad h
    rw [if_pos h, if_neg hNot, mul_one, sub_self]
  case neg =>
    rw [if_neg h, if_pos h, mul_zero, sub_zero]

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.DirichletCharacter

theorem norm_psiGlobal_sub_principal_le_log_mul_log
    {N x : Nat} [NeZero N] (hx : 0 < x) :
    norm ((WeightedBombieriVinogradov.psiGlobal x : Complex) -
      VaughanMeanValue.psiCharacterSum x N (1 : _root_.DirichletCharacter Complex N)) <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  rw [WeightedBombieriVinogradov.ofReal_psiGlobal, VaughanMeanValue.psiCharacterSum,
    sum_sub_principal_eq_sum_filter, <- Complex.ofReal_sum]
  rw [Complex.norm_of_nonneg
    (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))]
  exact nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne N) hx

end BombieriVinogradov.DirichletCharacter
end

section
namespace BombieriVinogradov.RealAnalysis

theorem abs_sub_div_le_of_abs_mul_sub_le {t p q B : Real}
    (ht : 0 < t) (h : abs (t * p - q) <= B) :
    abs (p - q / t) <= B / t := by
  have hId : t * (p - q / t) = t * p - q := by field_simp
  have hQuotient : t * (B / t) = B := by field_simp
  have hAbs : abs (t * p - q) = t * abs (p - q / t) := by
    rw [<- hId, abs_mul, abs_of_pos ht]
  have hScaled : t * abs (p - q / t) <= t * (B / t) := by
    rw [<- hAbs, hQuotient]
    exact h
  exact le_of_mul_le_mul_left hScaled ht

end BombieriVinogradov.RealAnalysis
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem abs_psiProgression_sub_psiGlobal_div_totient_le
    {N x : Nat} [NeZero N] (a : Units (ZMod N)) (hx : 0 < x) :
    abs (psiProgression x N (a : ZMod N) - psiGlobal x / (N.totient : Real)) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi)) / (N.totient : Real) +
      Real.log N * Real.log x / ((N.totient : Real) * Real.log (2 : Real)) := by
  have hFinite := DirichletCharacter.norm_totient_mul_residue_sub_sum_le a
    (Finset.Icc 1 x) (fun n => (ArithmeticFunction.vonMangoldt n : Complex))
  rw [<- ofReal_psiProgression, <- ofReal_psiGlobal] at hFinite
  change norm ((N.totient : Complex) * (psiProgression x N (a : ZMod N) : Complex) -
      (psiGlobal x : Complex)) <=
    Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi)) +
    norm ((psiGlobal x : Complex) - VaughanMeanValue.psiCharacterSum x N
      (1 : _root_.DirichletCharacter Complex N)) at hFinite
  have hBound := hFinite.trans (add_le_add (le_refl _)
    (DirichletCharacter.norm_psiGlobal_sub_principal_le_log_mul_log hx))
  rw [<- Complex.ofReal_natCast N.totient, <- Complex.ofReal_mul,
    <- Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hBound
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hNormalized := RealAnalysis.abs_sub_div_le_of_abs_mul_sub_le hTotient hBound
  simpa only [add_div, div_div, mul_comm (Real.log (2 : Real)) (N.totient : Real)]
    using hNormalized

end BombieriVinogradov.WeightedBombieriVinogradov
end

section
open scoped Classical

namespace BombieriVinogradov.WeightedBombieriVinogradov

theorem abs_psiProgression_sub_psiGlobal_div_totient_le_primitive
    {N x : Nat} [NeZero N] (a : Units (ZMod N)) (hx : 0 < x) :
    abs (psiProgression x N (a : ZMod N) - psiGlobal x / (N.totient : Real)) <=
      Finset.sum N.divisors (fun d =>
        Finset.sum ((LargeSieve.primitiveCharacters d).erase 1)
          (fun chi => norm (VaughanMeanValue.psiCharacterSum x d chi))) / (N.totient : Real) +
      Real.log N * Real.log x / Real.log (2 : Real) := by
  have hCard :
      ((Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card : Real) + 1 =
        (N.totient : Real) := by
    have hCast := congrArg (fun m : Nat => (m : Real))
      (DirichletCharacter.card_nonprincipal_add_one_eq_totient (N := N))
    simpa only [Nat.cast_add, Nat.cast_one] using hCast
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hAverage := RealAnalysis.sum_div_add_error_div_le_sum_div_add_error
    (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
    (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi))
    (fun chi => norm (VaughanMeanValue.psiCharacterSum x chi.conductor chi.primitiveCharacter))
    hTotient hCard
    (fun chi _ => VaughanMeanValue.norm_psiCharacterSum_le_primitive_add_log_mul_log chi hx)
  simp only [div_div, mul_comm (Real.log (2 : Real)) (N.totient : Real)] at hAverage
  have hCombined := (abs_psiProgression_sub_psiGlobal_div_totient_le a hx).trans hAverage
  rw [DirichletCharacter.sum_nonprincipal_eq_sum_primitive_conductors (N := N)
    (fun d chi => norm (VaughanMeanValue.psiCharacterSum x d chi))] at hCombined
  exact hCombined

end BombieriVinogradov.WeightedBombieriVinogradov
end

namespace RatioCount
open Finset ArithmeticFunction
noncomputable section

def P (X d : ℕ) := (Icc 1 X).filter fun p => p.Prime ∧ d ∣ p - 1

lemma psi_ineq {X d : ℕ} (hX : 1 ≤ X) :
    (∑ n ∈ Icc 1 X, if (1 : ZMod d) = (n : ZMod d) then vonMangoldt n else 0) ≤
      (P X d).card * Real.log X + 2 * Real.sqrt X * Real.log X := by
  have he : Ioc 0 X = Icc 1 X := by ext x; simp; omega
  have hm := Chebyshev.psi_sub_theta_le (x := X) (by exact_mod_cast hX)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, he] at hm
  have h1 : (P X d).card * Real.log X = ∑ _ ∈ P X d, Real.log X := by simp
  rw [h1]
  refine le_trans ?_ (add_le_add (le_refl _) hm)
  unfold P
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  by_cases hp : n.Prime
  · rw [if_neg (not_not.mpr hp), add_zero]
    by_cases hc : (1 : ZMod d) = (n : ZMod d)
    · have hdiv : d ∣ n - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hp.pos, Nat.cast_one, ← hc, sub_self]
      rw [if_pos hc, if_pos ⟨hp,hdiv⟩, vonMangoldt_apply_prime hp]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (mem_Icc.mp hn).2)
    · rw [if_neg hc]
      split <;> simp [Real.log_natCast_nonneg]
  · simp only [hp, false_and, if_false, not_false_eq_true, if_true, zero_add]
    split
    · exact le_rfl
    · exact vonMangoldt_nonneg

lemma error_bound {Q L : ℝ} (hq : 2 ≤ Q) (hl : 1 ≤ L) (h : 1000 * L ≤ Q) :
    L + Q * (2 * L * L + 2 * Q ^ 3 * L) ≤ Q ^ 6 / 4 := by
  have h0 : 0 ≤ Q := by linarith
  have hl0 : 0 ≤ L := by linarith
  have hlq : L ≤ Q := by linarith
  have e : L + Q * (2 * L * L + 2 * Q ^ 3 * L) ≤
      Q + Q * (2 * Q * Q + 2 * Q ^ 3 * Q) := by gcongr
  refine e.trans ?_
  have ht : 16 ≤ Q := by linarith
  have hp : Q ≤ Q ^ 5 := le_self_pow₀ (by linarith) (by decide)
  have hp' : Q ^ 3 ≤ Q ^ 5 := pow_le_pow_right₀ (by linarith) (by decide)
  nlinarith [mul_le_mul_of_nonneg_right (show 20 ≤ Q by linarith) (pow_nonneg h0 5)]

end
end RatioCount

namespace RatioCount
open Finset BombieriVinogradov.WeightedBombieriVinogradov
noncomputable section

open BombieriVinogradov.LargeSieve BombieriVinogradov.VaughanMeanValue Filter Real
open scoped Classical

def W (X d : ℕ) : ℝ :=
  ∑ χ ∈ (primitiveCharacters d).erase 1, ‖psiCharacterSum X d χ‖

lemma small_error : ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ log X →
    ∑ j ∈ d.divisors, W X j ≤ X / 8 := by
  obtain ⟨C, hC, h⟩ := RatioSW.OMA_SW5_H1.sol 3 1 (by norm_num) (by norm_num)
  filter_upwards [h, (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (8*C))] with X hX hL
  intro d hd hdx
  change 8*C ≤ log X at hL
  have hl : 0 < log X := by linarith
  let T := C * X / log X ^ 3
  have hT : 0 ≤ T := by unfold T; positivity
  have est (j : ℕ) (hj : j ∈ d.divisors) : W X j ≤ log X * T := by
    have hjp := Nat.pos_of_mem_divisors hj
    have hjx : (j:ℝ) ≤ log X :=
      (Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hj))).trans hdx
    have hcard : ((primitiveCharacters j).erase 1).card ≤ j := by
      refine (card_le_card (subset_univ _)).trans ?_
      rw [card_univ, ← Nat.card_eq_fintype_card]
      letI : NeZero j := ⟨hjp.ne'⟩
      rw [
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ j]
      exact Nat.totient_le j
    refine (sum_le_card_nsmul _ _ T ?_).trans ?_
    · intro χ hχ
      obtain ⟨hne,hprim⟩ := mem_erase.mp hχ
      have he := hX j hjp (by simpa using hjx) χ (mem_filter.mp hprim).2 hne X le_rfl
      norm_num [psiCharacterSum,T] at he ⊢
      exact he
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans hjx) hT
  refine (sum_le_card_nsmul _ _ _ est).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.card_divisors_le_self d)).trans hdx)
    (mul_nonneg hl.le hT)).trans ?_
  unfold T
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) X)]

lemma ap_lower {X Q d : ℕ} {L : ℝ}
    (hQ : 2 ≤ Q) (hX : X = Q^6) (hL : 1 ≤ L) (hLQ : 1000 * L ≤ Q)
    (hlog : Real.log ((X:ℝ) * Q) ≤ L) (hd : 1 ≤ d) (hdq : d ≤ Q)
    (hw : ∑ j ∈ d.divisors, W X j ≤ X / 8) :
    (X : ℝ) ≤ (P X d).card * d * (8 * L) := by
  have hqx : Q ≤ X := by rw [hX]; exact Nat.le_self_pow (by decide) Q
  have hx : 1 ≤ X := by omega
  have hxr : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hqr : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hlx : Real.log ((X : ℝ) + 1) ≤ L := by
    apply le_trans _ hlog
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlx' : Real.log X ≤ L :=
    le_trans (Real.log_le_log (by positivity) (by linarith)) hlx
  have hld : Real.log d ≤ L :=
    le_trans (Real.log_le_log (by positivity) (by exact_mod_cast hdq.trans hqx)) hlx'
  have : NeZero d := ⟨by omega⟩
  have ht0 := Nat.totient_pos.mpr hd
  have ht : (0 : ℝ) < d.totient := by positivity
  have htd : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  have htq : (d.totient : ℝ) ≤ Q := htd.trans (by exact_mod_cast hdq)
  have hpsi : psiGlobal X = Chebyshev.psi X := by
    unfold psiGlobal Chebyshev.psi
    rw [Nat.floor_natCast, show Ioc 0 X = Icc 1 X by ext; simp; omega]
  have hg := Chebyshev.psi_ge X
  rw [← hpsi] at hg
  have hb := abs_psiProgression_sub_psiGlobal_div_totient_le_primitive (1 : Units (ZMod d)) hx
  change |psiProgression X d 1 - psiGlobal X / (d.totient : ℝ)| ≤
    (∑ j ∈ d.divisors, W X j) / d.totient +
      Real.log d * Real.log X / Real.log 2 at hb
  have hl2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hc1 : Real.log d * Real.log X / Real.log 2 ≤ 2 * L * L := by
    rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
    calc
      _ ≤ L * L := by have := Real.log_natCast_nonneg X; gcongr
      _ ≤ 2 * L * L * Real.log 2 := by nlinarith [mul_le_mul_of_nonneg_left hl2 (sq_nonneg L)]
  have hupp : psiProgression X d 1 ≤ (P X d).card * L + 2 * (Q:ℝ)^3 * L := by
    have hsq : Real.sqrt X = (Q:ℝ)^3 := by
      rw [hX, Nat.cast_pow, show (Q:ℝ)^6 = ((Q:ℝ)^3)^2 by ring, Real.sqrt_sq (by positivity)]
    refine (psi_ineq hx (d := d)).trans ?_
    rw [hsq]
    gcongr
  have hdiv : (psiGlobal X - ∑ j ∈ d.divisors, W X j) / (d.totient : ℝ) ≤
      (P X d).card * L + (2 * L * L + 2 * (Q:ℝ)^3 * L) := by
    rw [sub_div]
    linarith [(abs_le.mp hb).1]
  have hh := (div_le_iff₀ ht).mp hdiv
  rw [add_mul] at hh
  have he := error_bound hqr hL hLQ
  rw [show (Q:ℝ)^6 = X by exact_mod_cast hX.symm] at he
  have hl0 : 0 ≤ L := by linarith
  linarith [mul_le_mul_of_nonneg_left htd (show 0 ≤ ((P X d).card : ℝ) * L by positivity),
    mul_le_mul_of_nonneg_left htq (show 0 ≤ 2 * L * L + 2 * (Q:ℝ)^3 * L by positivity),
    mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (α := ℝ) X)]

end
end RatioCount
/- Adapted from lefttosolve2/open-math-agents, Erdos821.erdos_821.variants.erdos
(Apache-2.0), generalizing the orthogonality and squarefree normalizer
to arbitrary pairs of excluded residues. The original credits Devin Robison,
Steven Enamakel, Marcus Buffett and zarnab222-dev. -/
open scoped Classical

open Finset

namespace OMALib.Sieve

noncomputable def levelFamily (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p ≤ z)

theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q :=
  fun _ hS => mem_powerset.mp (mem_filter.mp hS).1

theorem prime_product_inj {Q : Finset ℕ} (hQ : ∀ p ∈ Q,p.Prime) :
    Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S,p) Q.powerset := by
  intro S hS T hT he
  have h (U) (hU : U ∈ Q.powerset) := Nat.primeFactors_prod (s := U) fun p hp => hQ p (mem_powerset.mp hU hp)
  exact (h S hS).symm.trans ((congrArg Nat.primeFactors he).trans (h T hT))

theorem card_levelFamily_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q,p.Prime) (z : ℕ) :
    (levelFamily Q z).card ≤ z := by
  simpa using card_le_card_of_injOn (s := levelFamily Q z) (t := Ioc 0 z) (fun S => ∏ p ∈ S,p)
    (fun S hS => mem_Ioc.mpr ⟨prod_pos fun p hp => (hQ p (levelFamily_subset S hS hp)).pos,(mem_filter.mp hS).2⟩)
    ((prime_product_inj hQ).mono (filter_subset ..))

theorem prime_product_union_le (S T : Finset ℕ) (hp : ∀ p ∈ S,0 < p) :
    (∏ p ∈ S ∪ T,p) ≤ (∏ p ∈ S,p)*(∏ p ∈ T,p) := by
  rw [← prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (prod_pos fun p h => hp p (mem_inter.mp h).1)

-- The Chinese remainder theorem factors the sum over a complete period.
theorem sum_period_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (f : ℕ → ℕ → ℝ)
    (hf : ∀ p ∈ S, ∀ n, f p n = f p (n%p)) :
    ∑ n ∈ range (∏ p ∈ S,p), ∏ p ∈ S,f p n = ∏ p ∈ S, ∑ r ∈ range p,f p r := by
  let M := ∏ p ∈ S,p
  let r (n : Fin M) (p : S) : Fin p.val := ⟨n.val%p, Nat.mod_lt _ (hS p p.prop).pos⟩
  have hb : Function.Bijective r := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro n m he
      apply Fin.ext
      apply Nat.ModEq.eq_of_lt_of_lt _ n.isLt m.isLt
      have cop := S.nodup_toList.pairwise_of_forall_ne (r := Nat.Coprime)
        (fun p hp q hq => (Nat.coprime_primes (hS p (by simpa using hp)) (hS q (by simpa using hq))).mpr)
      suffices h : n.val ≡ m.val [MOD S.toList.prod] by simpa only [prod_toList] using h
      apply (Nat.modEq_list_prod_iff cop).mpr
      exact fun i => congrArg Fin.val (congrFun he ⟨_,Finset.mem_toList.mp (S.toList.get_mem i)⟩)
    · simp only [Fintype.card_fin,Fintype.card_pi]
      exact (Finset.prod_coe_sort S id).symm
  let g (v : ∀ p : S, Fin p.val) := ∏ p : S, f p (v p)
  have he := (Equiv.ofBijective r hb).sum_comp g
  rw [← Fin.sum_univ_eq_sum_range]
  calc _ = ∑ n : Fin M,g (r n) := by
            refine sum_congr rfl fun n _ => ?_
            rw [← Finset.prod_coe_sort S (fun p => f p n)]
            exact prod_congr rfl fun p _ => hf p p.prop n
       _ = ∑ v,g v := he
       _ = _ := by
         dsimp only [g]
         rw [← Fintype.prod_sum (fun (p : S) (r : Fin p.val) => f p r), ← Finset.prod_coe_sort S (fun p => ∑ r ∈ range p,f p r)]
         exact prod_congr rfl fun p _ => Fin.sum_univ_eq_sum_range _ _

theorem sum_period_le (f : ℕ → ℝ) (m N : ℕ) (hm : 0 < m) (A B : ℝ)
    (hper : ∀ n, f n = f (n%m)) (hfull : ∑ n ∈ range m,f n ≤ m*A)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : ∀ n, f n ≤ B) :
    ∑ n ∈ range N,f n ≤ N*A + m*B := by
  have shift (k i : ℕ) : f (m*k+i) = f i := by rw [hper (m*k+i),Nat.mul_add_mod,hper i]
  have blocks (k : ℕ) : ∑ n ∈ range (m*k), f n ≤ (m*k:ℕ)*A := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,sum_range_add]; simp_rw [shift]; push_cast at ih ⊢; linarith
  have he := Nat.div_add_mod N m
  conv_lhs => rw [← he]
  rw [sum_range_add]
  refine (add_le_add_left (blocks _) _).trans ?_
  simp_rw [shift]
  have hsmall : ∑ i ∈ range (N%m),f i ≤ (N%m:ℕ)*B :=
    (sum_le_sum fun i _ => hf i).trans_eq (by simp)
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast (show m*(N/m) ≤ N by omega)) ha)
    (hsmall.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt N hm).le) hb))

-- Products of centered local functions have zero cross terms on each period.
theorem orthogonal_pair (S T : Finset ℕ) (hprime : ∀ p ∈ S ∪ T, p.Prime)
    (F : ℕ → ℕ → ℝ) (H : ℕ → ℝ)
    (hper : ∀ p n, F p n = F p (n%p))
    (hmean : ∀ p ∈ S ∪ T, ∑ r ∈ range p, F p r = 0)
    (hvar : ∀ p ∈ S ∪ T, ∑ r ∈ range p, F p r * F p r ≤ p*H p) :
    ∑ n ∈ range (∏ p ∈ S ∪ T,p), (∏ p ∈ S,F p n)*(∏ p ∈ T,F p n) ≤
      (∏ p ∈ S ∪ T,(p:ℝ))*(if S=T then ∏ p ∈ S,H p else 0) := by
  let f (p n : ℕ) := (if p ∈ S then F p n else 1)*(if p ∈ T then F p n else 1)
  have he (n) : (∏ p ∈ S ∪ T,f p n) = (∏ p ∈ S,F p n)*(∏ p ∈ T,F p n) := by
    dsimp only [f]
    rw [prod_mul_distrib,prod_ite_mem,prod_ite_mem]
    simp
  simp_rw [← he]
  rw [sum_period_prod _ hprime f (fun p _ n => by dsimp [f]; rw [hper p n])]
  split_ifs with eq
  · subst T
    simp only [union_self, ← prod_mul_distrib]
    apply prod_le_prod (fun p hp => sum_nonneg fun r _ => by simpa [f,hp] using mul_self_nonneg (F p r))
    exact fun p hp => by simpa [f,hp] using hvar p (mem_union_left _ hp)
  · rw [mul_zero]
    apply le_of_eq
    have ⟨p,hp⟩ := SetLike.ext_iff.not.mp eq |> Classical.not_forall.mp
    push Not at hp
    rcases hp with ⟨hS,hT⟩ | ⟨hT,hS⟩
    · have h := mem_union_left T hS
      exact prod_eq_zero h (by simpa [f,hS,hT] using hmean p h)
    · have h := mem_union_right S hS
      exact prod_eq_zero h (by simpa [f,hS,hT] using hmean p h)
noncomputable def subsetMass (D : Finset (Finset ℕ)) (f : ℕ → ℝ) :=
  ∑ S ∈ D, ∏ p ∈ S,f p


noncomputable def localH (p : ℕ) : ℝ := (1+(p:ℝ)⁻¹)*(2/(p:ℝ))
def keep (d z : ℕ) := (Nat.primesLE z).filter (fun p => ¬ p ∣ d)
noncomputable def baseG (d z : ℕ) :=
  subsetMass (levelFamily (keep d z) z) localH

theorem sieve (d x z : ℕ) (A : Finset ℕ) (hz : 2 ≤ z) (hx : A ⊆ range (x+1))
    (ha : ∀ p ∈ keep d z, ∃ B : Finset ℕ, B ⊆ range p ∧ B.card = 2 ∧
      ∀ n ∈ A, n % p ∉ B) :
    (A.card:ℝ)*baseG d z ≤ x+1+(z:ℝ)^6 := by
  let Q := keep d z
  have hQ (p) (hp : p ∈ Q) := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  choose! B hB hb avoid' using ha
  let H := localH
  have sl (p) (hp : p ∈ Q) (a b : ℝ) :
      ∑ r ∈ range p, (if r%p ∈ B p then a else b) = 2*a + ((p:ℝ)-2)*b := by
    have eq : (range p).filter (fun r => r ∈ B p) = B p :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr (hB p hp))
    calc _ = ∑ r ∈ range p, ((if r ∈ B p then a-b else 0)+b) := by
                 refine sum_congr rfl fun r hr => ?_
                 rw [Nat.mod_eq_of_lt (mem_range.mp hr)]
                 split_ifs <;> ring
         _ = _ := by rw [sum_add_distrib,← sum_filter,eq]; simp [hb p hp]; ring
  let scale (p : ℕ) := 1+(p:ℝ)⁻¹
  let F (p n : ℕ) := if n%p ∈ B p then H p-scale p else H p
  have hH (p : ℕ) : 0 ≤ H p := by dsimp [H,localH]; positivity
  have hF (p) (hp : p ∈ Q) (n) : |F p n| ≤ p := by
    have h : (2:ℝ) ≤ p := by exact_mod_cast (hQ p hp).two_le
    have hp0 : (0:ℝ) < p := by linarith
    dsimp only [F,scale,H,localH]
    split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> field_simp <;> nlinarith [sq_nonneg ((p:ℝ)-2),mul_nonneg hp0.le (sq_nonneg ((p:ℝ)-2))]
  have moments (p) (hp : p ∈ Q) :
      (∑ r ∈ range p,F p r) = 0 ∧ (∑ r ∈ range p,F p r * F p r) ≤ p*H p := by
    have hp0 : (0:ℝ) < p := by exact_mod_cast (hQ p hp).pos
    have e : (p:ℝ)*H p = scale p*2 := by dsimp [scale,H,localH]; field_simp
    have le : scale p - H p ≤ 1 := by
      dsimp only [scale,H,localH]; field_simp <;> nlinarith
    constructor
    · dsimp only [F]; rw [sl p hp]; linarith
    · have sq (r) : F p r*F p r = if r%p ∈ B p then (H p-scale p)^2 else (H p)^2 := by
        dsimp only [F]; split_ifs <;> ring
      simp_rw [sq,sl p hp]
      nlinarith only [congrArg (· * H p) e,congrArg (· * scale p) e,
        mul_le_mul_of_nonneg_left le (mul_nonneg hp0.le (hH p))]
  have avoid (n) (hn : n ∈ A) (p) (hp : p ∈ Q) : F p n = H p := if_neg (avoid' p hp n hn)
  let N := x+1
  let D := levelFamily Q z
  let G := ∑ S ∈ D,∏ p ∈ S,H p
  suffices h : (A.card:ℝ)*G ≤ N+(z:ℝ)^6 by simpa only [G,D,H,Q,N,baseG,subsetMass,Nat.cast_add,Nat.cast_one] using h
  have hper (p n) : F p n = F p (n%p) := by
    simp only [F,Nat.mod_mod]
  let w (S : Finset ℕ) (n : ℕ) := ∏ p ∈ S,F p n
  let v (S : Finset ℕ) := ∏ p ∈ S,H p
  have hsub (S) (hS : S ∈ D) : S ⊆ Q := levelFamily_subset _ hS
  have hv (S) (_ : S ∈ D) : 0 ≤ v S := prod_nonneg fun p _ => hH p
  have bound (S) (hS : S ∈ D) : (∏ p ∈ S,p) ≤ z := (mem_filter.mp hS).2
  have hG : 1 ≤ G := by simpa only [G,v,prod_empty] using single_le_sum hv (show ∅ ∈ D by simp [D,levelFamily]; omega)
  have habs (S) (hS : S ∈ D) (n) : |w S n| ≤ z := by
    dsimp only [w]; rw [abs_prod]
    exact (prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp => hF p (hsub S hS hp) n)).trans
      (by rw [← Nat.cast_prod]; exact_mod_cast bound S hS)
  have pair (S) (hS : S ∈ D) (T) (hT : T ∈ D) :
      ∑ n ∈ range N,w S n*w T n ≤ N*(if S=T then v S else 0)+(z:ℝ)^4 := by
    let m := ∏ p ∈ S ∪ T,p
    have hu : S ∪ T ⊆ Q := union_subset (hsub S hS) (hsub T hT)
    have hm : 0 < m := prod_pos fun p hp => (hQ p (hu hp)).pos
    have hmle : m ≤ z*z := (prime_product_union_le S T (fun p hp => (hQ p (hsub S hS hp)).pos)).trans
      (Nat.mul_le_mul (bound S hS) (bound T hT))
    have period (U : Finset ℕ) (hU : U ⊆ S ∪ T) (n) : w U n = w U (n%m) :=
      prod_congr rfl fun p hp => by rw [hper p n,hper p (n%m),Nat.mod_mod_of_dvd n (show p ∣ m from dvd_prod_of_mem id (hU hp))]
    have full := orthogonal_pair S T (fun p hp => hQ p (hu hp)) F H hper
      (fun p hp => (moments p (hu hp)).1) (fun p hp => (moments p (hu hp)).2)
    have h := sum_period_le (fun n => w S n*w T n) m N hm (if S=T then v S else 0) ((z:ℝ)^2)
      (fun n => by rw [period S subset_union_left n,period T subset_union_right n])
      (by simpa only [m,Nat.cast_prod] using full)
      (by split_ifs <;> first | exact hv S hS | positivity) (sq_nonneg _)
      (fun n => (le_abs_self _).trans (by rw [abs_mul,sq]; exact mul_le_mul (habs S hS n) (habs T hT n) (abs_nonneg _) (by positivity)))
    refine h.trans (add_le_add_right ?_ _)
    nlinarith only [mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ z*z by exact_mod_cast hmle) (sq_nonneg (z:ℝ))]
  have upper : (A.card:ℝ)*G^2 ≤ ∑ n ∈ range N,(∑ S ∈ D,w S n)^2 := by
    calc _ = ∑ n ∈ A,(∑ S ∈ D,w S n)^2 := by
              rw [← nsmul_eq_mul,← sum_const]
              refine sum_congr rfl fun n hn => congrArg (·^2) (sum_congr rfl fun S hS =>
                prod_congr rfl fun p hp => (avoid n hn p (hsub S hS hp)).symm)
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => sq_nonneg _)
  conv_rhs at upper =>
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    arg 2; ext S; rw [sum_comm]
  have est := upper.trans (sum_le_sum fun S hS => sum_le_sum fun T hT => pair T hT S hS)
  simp_rw [sum_add_distrib,← mul_sum] at est
  simp only [sum_ite_eq',sum_const,nsmul_eq_mul] at est
  have diag : ∑ S ∈ D, (if S ∈ D then v S else 0) = G := sum_congr rfl fun S hS => if_pos hS
  have hc : (D.card:ℝ) ≤ z := by exact_mod_cast card_levelFamily_le hQ z
  have hmain : (A.card:ℝ)*G^2 ≤ N*G + (z:ℝ)^6 := by
    rw [diag] at est
    refine est.trans (add_le_add_right ?_ _)
    calc _ ≤ (z:ℝ)*(z*z^4) := mul_le_mul hc (mul_le_mul_of_nonneg_right hc (by positivity)) (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)
         _ = _ := by ring
  apply le_of_mul_le_mul_right _ (by linarith : 0 < G)
  nlinarith only [hmain,mul_le_mul_of_nonneg_left hG (pow_nonneg (Nat.cast_nonneg (α := ℝ) z) 6)]

noncomputable def divisorWeight (d : ℕ) : ℝ :=
  ∑ a ∈ d.divisors, 1/(a:ℝ)

lemma weight_nonneg (m : ℕ) : 0 ≤ divisorWeight m :=
  sum_nonneg fun _ _ => by positivity

-- Multiplying squarefree products groups pairs of prime sets by their union.
theorem union_expansion (Q : Finset ℕ) (f g : ℕ → ℝ) (v : Finset ℕ → ℝ) :
    ∑ S ∈ Q.powerset, ∑ T ∈ Q.powerset, (∏ p ∈ S,f p)*(∏ p ∈ T,g p)*v (S ∪ T) =
      ∑ U ∈ Q.powerset,(∏ p ∈ U,(f p+g p+f p*g p))*v U := by
  induction Q using Finset.induction_on generalizing v with
  | empty => simp
  | insert p Q hp ih =>
    let w (U : Finset ℕ) := v U + (f p+g p+f p*g p)*v (insert p U)
    have e (S) (hs : S ∈ Q.powerset) : p ∉ S := fun h => hp (mem_powerset.mp hs h)
    calc _ = ∑ S ∈ Q.powerset,∑ T ∈ Q.powerset, (∏ i ∈ S,f i)*(∏ i ∈ T,g i)*w (S∪T) := by
              simp_rw [sum_powerset_insert hp,← sum_add_distrib]
              refine sum_congr rfl fun S hS => ?_
              refine sum_congr rfl fun T hT => ?_
              simp only [prod_insert (e S hS),prod_insert (e T hT),union_insert,insert_union,insert_idem,w]
              ring
         _ = _ := by
           rw [ih,sum_powerset_insert hp,← sum_add_distrib]
           refine sum_congr rfl fun U hU => ?_
           rw [prod_insert (e U hU)]
           dsimp [w]; ring

def unionFamily (Q : Finset ℕ) (D : Finset (Finset ℕ)) :=
  (Q.powerset ×ˢ Q.powerset).filter fun st => st.1 ∪ st.2 ∈ D

theorem mass_union (Q : Finset ℕ) (D : Finset (Finset ℕ)) (hD : D ⊆ Q.powerset) (f g : ℕ → ℝ) :
    subsetMass D (fun p => f p+g p+f p*g p) =
      ∑ st ∈ unionFamily Q D,(∏ p ∈ st.1,f p)*(∏ p ∈ st.2,g p) := by
  have h := union_expansion Q f g (fun U => if U ∈ D then 1 else 0)
  rw [unionFamily,sum_filter,sum_product]
  simpa only [mul_ite,mul_one,mul_zero,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr hD,subsetMass] using h.symm
theorem reciprocal_square_sum (N : ℕ) : ∑ m ∈ Ioc 0 N, 1/(m:ℝ)^2 ≤ 2 := by
  simpa [one_div,show Ioo 0 (N+1) = Ioc 0 N by ext; simp] using sum_Ioo_inv_sq_le (α := ℝ) 0 (N+1)

-- Split each integer into a square, a squarefree divisor of d, and a squarefree part coprime to d.
theorem log_le_squarefree (d Y : ℕ) (hd : d ≠ 0) (Q : Finset ℕ) (hQ : Nat.primesLE Y ⊆ Q) :
    Real.log Y ≤ 2 * subsetMass (levelFamily (Q.filter (fun p => ¬ p ∣ d)) Y)
      (fun p => (p:ℝ)⁻¹) * divisorWeight d := by
  let A := levelFamily (Q.filter (fun p => ¬ p ∣ d)) Y
  let I := Ioc 0 Y
  let prod (u : (ℕ × Finset ℕ) × ℕ) := u.1.1^2 * (∏ p ∈ u.1.2,p) * u.2
  have cov : I ⊆ ((I ×ˢ A) ×ˢ d.divisors).image prod := by
    intro n hn
    obtain ⟨hn0,hnY⟩ := mem_Ioc.mp hn
    obtain ⟨S,hS,b,he⟩ := Nat.eq_prod_primes_mul_sq_of_mem_smoothNumbers
      (Nat.mem_smoothNumbers_of_lt hn0 (Nat.lt_succ_of_le hnY))
    let T := S.filter (fun p => ¬ p ∣ d)
    let R := S.filter (· ∣ d)
    have hp (p) (h : p ∈ S) := Nat.prime_of_mem_primesBelow (mem_powerset.mp hS h)
    have e : T.prod id * R.prod id = S.prod id := by rw [mul_comm]; exact prod_filter_mul_prod_filter_not ..
    have hR : R ⊆ d.primeFactors := fun p h => Nat.mem_primeFactors.mpr ⟨hp p (mem_filter.mp h).1,(mem_filter.mp h).2,hd⟩
    have hb : 0 < b := by by_contra! h; simp_all
    have hT := one_le_prod' (s := T) (f := id) fun p h => (hp p (mem_filter.mp h).1).one_le
    have ha := one_le_prod' (s := R) (f := id) fun p h => (hp p (mem_filter.mp h).1).one_le
    rw [he,← e] at hnY
    have hbound : b ≤ Y ∧ T.prod id ≤ Y := ⟨(Nat.le_self_pow (by decide : 2 ≠ 0) b).trans
      ((Nat.le_mul_of_pos_right _ (Nat.mul_pos hT ha)).trans hnY),
      (Nat.le_mul_of_pos_right _ ha).trans ((Nat.le_mul_of_pos_left _ (pow_pos hb 2)).trans hnY)⟩
    refine mem_image.mpr ⟨((b,T),R.prod id),mem_product.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hb,hbound.1⟩,
      mem_filter.mpr ⟨mem_powerset.mpr (fun p h => mem_filter.mpr ⟨hQ (mem_powerset.mp hS (mem_filter.mp h).1),(mem_filter.mp h).2⟩),
        hbound.2⟩⟩,Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ _ hR).trans (Nat.prod_primeFactors_dvd d),hd⟩⟩,?_⟩
    change b^2*T.prod id*R.prod id = n
    rw [mul_assoc,e,← he]
  have hh := log_le_harmonic_floor (Y:ℝ) (by positivity)
  rw [Nat.floor_natCast,harmonic_eq_sum_Icc,show Icc 1 Y = I by ext; simp [I]; omega] at hh
  push_cast at hh
  refine hh.trans ((sum_le_sum_of_subset_of_nonneg cov (fun _ _ _ => by positivity)).trans ?_)
  refine (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
  have e (b a : ℕ) (S : Finset ℕ) : ((prod ((b,S),a):ℕ):ℝ)⁻¹ =
      (1/(b:ℝ)^2 * (∏ p ∈ S,(p:ℝ)⁻¹)) * (1/(a:ℝ)) := by simp [prod,one_div,prod_inv_distrib,mul_comm,mul_left_comm]
  simp only [sum_product,e,← mul_sum,← sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (reciprocal_square_sum Y)
    (show 0 ≤ subsetMass A (fun p => (p:ℝ)⁻¹) from sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity))
    (show 0 ≤ divisorWeight d from sum_nonneg fun _ _ => by positivity)

theorem mass_rectangle (A B : Finset (Finset ℕ)) (f g : ℕ → ℝ) :
    subsetMass A f * subsetMass B g = ∑ st ∈ A ×ˢ B,(∏ p ∈ st.1,f p)*(∏ p ∈ st.2,g p) := by
  simp only [subsetMass,sum_product,← mul_sum,← sum_mul]
-- Every harmonic pair up to Y has squarefree kernels whose union costs at most Y².

theorem normalizer (d Y : ℕ) (hd : 0 < d) :
    Real.log Y ^ 2 ≤ 4 * baseG d (Y^2) * divisorWeight d ^ 2 := by
  let z := Y^2
  let Q := keep d z
  let D := levelFamily Q z
  let A := levelFamily Q Y
  let f (p : ℕ) := (p:ℝ)⁻¹
  have prime (p) (hp : p ∈ Q) := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hf (p) : 0 ≤ f p := by dsimp [f]; positivity
  have hA : A ⊆ Q.powerset := filter_subset ..
  have hD : D ⊆ Q.powerset := filter_subset ..
  have hu (S) (hS : S ∈ A) (T) (hT : T ∈ A) : S∪T ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (levelFamily_subset S hS) (levelFamily_subset T hT)),?_⟩
    have hle := prime_product_union_le S T (fun p hp => (prime p (levelFamily_subset S hS hp)).pos)
    simpa only [z,sq] using hle.trans (Nat.mul_le_mul (mem_filter.mp hS).2 (mem_filter.mp hT).2)

  have lower : subsetMass A f * subsetMass A f ≤ subsetMass D localH := by
    rw [mass_rectangle]
    calc _ ≤ ∑ st ∈ unionFamily Q D,(∏ p ∈ st.1,f p)*(∏ p ∈ st.2,f p) := by
              apply sum_le_sum_of_subset_of_nonneg _ (fun st _ _ => mul_nonneg
                (prod_nonneg fun _ _ => hf _) (prod_nonneg fun _ _ => hf _))
              intro st hst
              obtain ⟨hs,ht⟩ := mem_product.mp hst
              exact mem_filter.mpr ⟨mem_product.mpr ⟨hA hs,hA ht⟩,hu _ hs _ ht⟩
         _ = _ := (mass_union Q D hD f f).symm
         _ ≤ _ := by
           apply sum_le_sum fun S _ => prod_le_prod (fun p _ => by dsimp [f]; positivity) ?_
           intro p _
           dsimp only [localH,f]
           rw [div_eq_mul_inv]
           nlinarith [sq_nonneg (p:ℝ)⁻¹]
  have hv : Real.log Y ≤ 2*subsetMass A f*divisorWeight d :=
    log_le_squarefree d Y hd.ne' (Nat.primesLE z) (Nat.primesLE_mono (Nat.le_self_pow (by decide) _))
  change _ ≤ 4 * subsetMass D localH * divisorWeight d ^ 2
  nlinarith only [pow_le_pow_left₀ (Real.log_natCast_nonneg _) hv 2,
    mul_le_mul_of_nonneg_right lower (sq_nonneg (divisorWeight d))]
end OMALib.Sieve

namespace RatioCount
open OMALib.Sieve Finset Real Filter
open scoped Classical
noncomputable section

abbrev T := divisorWeight

lemma oneT {d : ℕ} (hd : 0 < d) : 1 ≤ T d := by
  simpa [T,divisorWeight] using single_le_sum (f := fun i : ℕ => 1/(i:ℝ)) (fun _ _ => by positivity)
    (Nat.mem_divisors.mpr ⟨one_dvd d, hd.ne'⟩)

def pairs (a b s x : ℕ) := (Icc 1 x).filter fun n => (a*n+s).Prime ∧ (b*n+1).Prime

lemma twoRoots {a b s p : ℕ} (h : s*b < a) (hp : p.Prime)
    (hnd : ¬ p ∣ a*b*(a-s*b)) :
    ∃ B : Finset ℕ, B ⊆ range p ∧ B.card = 2 ∧
    ∀ n, p < n → (a*n+s).Prime → (b*n+1).Prime → n % p ∉ B := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hb : 0 < b := Nat.pos_of_ne_zero fun h => hnd (by simp [h])
  have ha : 0 < a := by omega
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h.le, Nat.cast_mul] at hnd
  simp only [mul_eq_zero, not_or] at hnd
  obtain ⟨⟨ha',hb'⟩,hd⟩ := hnd
  let u := -(s:ZMod p) / a
  let v := -(1:ZMod p) / b
  have ne : u.val ≠ v.val := by
    rw [ne_eq,(ZMod.val_injective p).eq_iff]
    intro he
    apply hd
    dsimp [u,v] at he
    field_simp at he
    linear_combination he
  refine ⟨{u.val,v.val}, by simp [insert_subset_iff,ZMod.val_lt], by simp [ne], ?_⟩
  intro n hn h1 h2 hm
  rw [← ZMod.val_natCast] at hm
  simp only [mem_insert,mem_singleton,(ZMod.val_injective p).eq_iff] at hm
  rcases hm with he | he
  · have hdiv : p ∣ a*n+s := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,he]
      dsimp [u]; field_simp; ring
    have := (Nat.prime_dvd_prime_iff_eq hp h1).mp hdiv
    have := Nat.le_mul_of_pos_left n ha
    omega
  · have hdiv : p ∣ b*n+1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,he,Nat.cast_one]
      dsimp [v]; field_simp; ring
    have := (Nat.prime_dvd_prime_iff_eq hp h2).mp hdiv
    have := Nat.le_mul_of_pos_left n hb
    omega

lemma pair_bound {a b s x : ℕ} (ha : s*b < a) (hb : 0 < b) :
    ((pairs a b s x).card:ℝ) * log x ^ 2 ≤
    10000 * x * T (a*b*(a-s*b)) ^ 2 := by
  let d := a*b*(a-s*b)
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (by omega) hb) (Nat.sub_pos_of_lt ha)
  have ht : 1 ≤ T d ^ 2 := one_le_pow₀ (oneT hd)
  change _ ≤ 10000 * x * T d ^ 2
  have base : ((pairs a b s x).card:ℝ) ≤ x := by
    exact_mod_cast (card_le_card (filter_subset _ (Icc 1 x))).trans (by simp)
  by_cases small : x < 2^12
  · have hl : log x ≤ 12 := by
      by_cases hz : x = 0
      · simp [hz]
      have h := log_le_log (by positivity : (0:ℝ) < x)
        (by exact_mod_cast small.le : (x:ℝ) ≤ 2^12)
      rw [log_pow] at h
      push_cast at h
      linarith [log_two_lt_d9]
    exact (mul_le_mul base (by nlinarith [log_natCast_nonneg x] : log x ^ 2 ≤ 10000)
      (sq_nonneg _) (by positivity)).trans (by nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) x)])
  have hx := le_of_not_gt small
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (by omega : 1 ≤ x) (by decide : 1 < (2:ℕ)^12)
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun e => by subst k; simp at hk'; omega
  let Y := 2^k
  have hy : 2 ≤ Y := Nat.le_self_pow hk0.ne' 2
  have hyx : Y^12 ≤ x := by simpa only [Y,← pow_mul,mul_comm] using hk
  have hxy : x ≤ Y^24 := by
    apply hk'.le.trans
    rw [← pow_mul,show Y = 2^k from rfl,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : log x ^ 2 ≤ 576 * log Y ^ 2 := by
    have h := log_le_log (by positivity : (0:ℝ) < x) (by exact_mod_cast hxy : (x:ℝ) ≤ Y^24)
    rw [log_pow] at h
    push_cast at h
    nlinarith [pow_le_pow_left₀ (log_natCast_nonneg x) h 2]
  let A := (pairs a b s x).filter (Y^2 < ·)
  have hs : (A.card:ℝ)*baseG d (Y^2) ≤ 3*x := by
    have hs := sieve d x (Y^2) A (hy.trans (Nat.le_self_pow (by decide) _))
      (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp
        (mem_filter.mp hn).1).1).2)) (by
          intro p hp
          obtain ⟨hpy,hp'⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
          have hnd : ¬ p ∣ a*b*(a-s*b) := (mem_filter.mp hp).2
          obtain ⟨B,hB,hb',havoid⟩ := twoRoots ha hp' hnd
          refine ⟨B,hB,hb',fun n hn => ?_⟩
          obtain ⟨⟨_,h1,h2⟩,h3⟩ := And.imp_left mem_filter.mp (mem_filter.mp hn)
          exact havoid n (hpy.trans_lt h3) h1 h2)
    rw [Nat.cast_pow, ← pow_mul (Y:ℝ)] at hs
    have he : (Y:ℝ)^12 ≤ x := by exact_mod_cast hyx
    have : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
    norm_num at hs
    linarith
  have hc : ((pairs a b s x).card:ℝ) ≤ A.card + (Y:ℝ)^2 := by
    have hsub : pairs a b s x ⊆ A ∪ Icc 1 (Y^2) := by
      intro n hn
      by_cases hn' : Y^2 < n
      · exact mem_union_left _ (mem_filter.mpr ⟨hn,hn'⟩)
      · exact mem_union_right _ (mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,le_of_not_gt hn'⟩)
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans (by simp))
  have hy4 : (Y:ℝ)^4 ≤ x := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < Y) (by decide : 4 ≤ 12)).trans hyx
  have hylog : log Y ≤ (Y:ℝ) := log_le_self (by positivity)
  have hsmall : (Y:ℝ)^2 * log Y ^ 2 ≤ x :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg Y) hylog 2)
      (sq_nonneg (Y:ℝ))).trans (by nlinarith)
  have hbig := mul_le_mul_of_nonneg_left (normalizer d Y hd) (Nat.cast_nonneg (α := ℝ) A.card)
  nlinarith only [mul_le_mul hc hl (sq_nonneg _) (by positivity),hbig,hsmall,
    mul_le_mul_of_nonneg_right hs (sq_nonneg (T d)),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) x),Nat.cast_nonneg (α := ℝ) x]
end
end RatioCount

namespace RatioCount
open OMALib.Sieve Finset Real Filter
open scoped Classical
noncomputable section

lemma Tmul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : T (a*b) ≤ T a * T b := by
  have sub : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun x => x.1*x.2) := by
    intro i hi
    obtain ⟨j,k,hj,hk,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hi)
    exact mem_image.mpr ⟨(j,k),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hj,ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨hk,hb.ne'⟩⟩,rfl⟩
  unfold T divisorWeight
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  refine (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
  simp only [sum_product,Nat.cast_mul,one_div,mul_inv,← mul_sum,← sum_mul]
  exact le_rfl

def Z : ℝ := ∑' d : ℕ, 1 / (d:ℝ) ^ ((3:ℝ)/2)

lemma Zbound (s : Finset ℕ) : ∑ d ∈ s, 1 / (d:ℝ) ^ ((3:ℝ)/2) ≤ Z :=
  Summable.sum_le_tsum s (fun _ _ => by positivity) (Real.summable_one_div_nat_rpow.mpr (by norm_num))

lemma Zpos : 1 ≤ Z := by simpa using Zbound {1}

lemma Tsq (n : ℕ) :
    T n ^ 2 ≤ Z * ∑ d ∈ n.divisors, 1 / (d:ℝ) ^ ((1:ℝ)/2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Zbound n.divisors)
    (sum_nonneg fun _ _ => by positivity))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity) (fun _ _ => by positivity)
  intro i hi
  have hp : (0:ℝ) < i := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hi)
  rw [one_div_mul_one_div, ← Real.rpow_add hp, show (3:ℝ)/2+1/2=2 by norm_num,
      Real.rpow_two,div_pow,one_pow]

lemma div_sum (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d) =
      ∑ d ∈ Icc 1 N, (↑(N/d) : ℝ) * f d := by
  have eq (n) (hn : n ∈ Icc 1 N) : n.divisors = (Icc 1 N).filter (· ∣ n) := by
    obtain ⟨hp,hl⟩ := mem_Icc.mp hn
    ext d
    exact ⟨fun h => mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,
      (Nat.le_of_dvd hp (Nat.dvd_of_mem_divisors h)).trans hl⟩,Nat.dvd_of_mem_divisors h⟩,
      fun h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,by omega⟩⟩
  trans ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then f d else 0
  · exact sum_congr rfl fun n hn => by rw [eq n hn,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  have e : (Icc 1 N).filter (d ∣ ·) = (range (N+1)).filter fun k => k ≠ 0 ∧ d ∣ k := by
    ext k
    simp only [mem_filter, mem_Icc,mem_range]
    omega
  rw [← sum_filter,e,sum_const,Nat.card_multiples',nsmul_eq_mul]

lemma avgT (N : ℕ) : ∑ n ∈ Icc 1 N, T n ^ 2 ≤ Z^2 * N := by
  refine (sum_le_sum (s := Icc 1 N) fun n _ => Tsq n).trans ?_
  rw [← mul_sum,div_sum,sq,mul_assoc]
  have hz : 0 ≤ Z := zero_le_one.trans Zpos
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_right
    (Zbound (Icc 1 N)) (Nat.cast_nonneg N))) hz
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (mem_Icc.mp hd).1
  refine (mul_le_mul_of_nonneg_right (Nat.cast_div_le (α := ℝ)) (by positivity)).trans ?_
  rw [show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add hp,Real.rpow_one]
  exact le_of_eq (by ring)
end
end RatioCount

namespace RatioCount
open Finset Real Filter Erdos456
open scoped Classical
noncomputable section

def B (h : ℕ) := (Ioc h (2*h)).filter fun b => T b ^ 2 ≤ 4*Z^2

lemma Bsize (h : ℕ) : (h:ℝ) ≤ 2 * (B h).card := by
  let C := (Ioc h (2*h)).filter fun b => ¬ T b ^ 2 ≤ 4*Z^2
  have hc : (C.card:ℝ) * (4*Z^2) ≤ Z^2 * (2*h) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g := fun b => T b ^ 2) (fun b hb =>
      le_of_not_ge (mem_filter.mp hb).2)).trans ?_
    convert (sum_le_sum_of_subset_of_nonneg (s := C) (t := Icc 1 (2*h))
        (fun b hb => by obtain ⟨⟨_,_⟩,_⟩ := And.imp_left mem_Ioc.mp (mem_filter.mp hb)
                        exact mem_Icc.mpr (by omega)) (fun b _ _ => sq_nonneg (T b))).trans
          (avgT (2*h)) using 1
    norm_num
  have hz := Zpos
  have hh := card_filter_add_card_filter_not (s := Ioc h (2*h)) (fun b => T b ^ 2 ≤ 4*Z^2)
  rw [Nat.card_Ioc,show 2*h-h=h by omega] at hh
  have he : ((B h).card:ℝ) + C.card = h := by exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (show 0 < Z^2 by nlinarith)
  nlinarith only [hc,congrArg (fun x : ℝ => Z^2*x) he]

def hit (a n : ℕ) : ℝ := if (a*n+1).Prime then 1 else 0

lemma hit01 (a n : ℕ) : 0 ≤ hit a n ∧ hit a n ≤ 1 := by
  unfold hit; split <;> norm_num

def both (N a b : ℕ) := ∑ n ∈ Icc 1 N, hit a n * hit b n

lemma both_nn (N a b : ℕ) : 0 ≤ both N a b :=
  sum_nonneg fun _ _ => mul_nonneg (hit01 ..).1 (hit01 ..).1

lemma both_bound {N h a b : ℕ} (ha : a ∈ B h) (hb : b ∈ B h) (hlt : b < a) :
    both N a b * log N ^ 2 ≤ 160000 * N * Z^4 * T (a-b)^2 := by
  obtain ⟨ha1,ha2⟩ := mem_filter.mp ha
  obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
  have hp : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hb1).1
  have hp' := hp.trans hlt
  have hpair : both N a b = ((pairs a b 1 N).card:ℝ) := by
    unfold both pairs
    rw [← sum_boole]
    refine sum_congr rfl fun n _ => ?_
    unfold hit; split_ifs <;> simp_all
  rw [hpair]
  have h' := pair_bound (s := 1) (x := N) (show 1*b < a by simpa using hlt) hp
  rw [one_mul] at h'
  refine h'.trans ?_
  have e := Tmul (Nat.mul_pos hp' hp) (Nat.sub_pos_of_lt hlt)
  have hh := e.trans (mul_le_mul_of_nonneg_right (Tmul hp' hp) (OMALib.Sieve.weight_nonneg _))
  have hsq := pow_le_pow_left₀ (OMALib.Sieve.weight_nonneg _) hh 2
  rw [mul_pow,mul_pow] at hsq
  have he := hsq.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul ha2 hb2 (sq_nonneg _) (by positivity)) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 10000 * N)).trans (by ring_nf; exact le_rfl)

lemma off_diag (N h : ℕ) (hl : (h:ℝ) ≤ log N) :
    (∑ a ∈ B h, ∑ b ∈ (B h).filter (· < a), both N a b) ≤ 640000 * Z^6 * N := by
  by_cases hz : h = 0
  · simp [hz,B]; positivity
  have hp : (0:ℝ) < h := by positivity
  apply le_of_mul_le_mul_right _ (pow_pos (hp.trans_le hl) 2)
  rw [sum_mul]
  have row (a) (ha : a ∈ B h) :
      (∑ b ∈ (B h).filter (· < a), both N a b) * log N ^ 2 ≤
      160000 * N * Z^4 * (Z^2 * ↑(2*h:ℕ)) := by
    rw [sum_mul]
    refine (sum_le_sum fun b hb => both_bound ha (mem_filter.mp hb).1 (mem_filter.mp hb).2).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (avgT (2*h))) (by positivity)
    have hi : Set.InjOn (fun b => a-b) ((B h).filter (· < a) : Finset ℕ) := by
      intro b hb c hc he
      have := (mem_filter.mp hb).2
      have := (mem_filter.mp hc).2
      dsimp at he
      omega
    rw [← sum_image (f := fun j => T j ^ 2) hi]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    intro j hj
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    have := (mem_Ioc.mp (mem_filter.mp ha).1).2
    have := (mem_filter.mp hb).2
    exact mem_Icc.mpr (by omega)
  refine (sum_le_card_nsmul _ _ _ row).trans ?_
  rw [nsmul_eq_mul]
  have hB : ((B h).card:ℝ) ≤ 2*h := by
    exact_mod_cast (card_le_card (filter_subset _ (Ioc h (2*h)))).trans (by rw [Nat.card_Ioc]; omega)
  refine (mul_le_mul_of_nonneg_right hB (by positivity)).trans ?_
  push_cast
  convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hl 2)
    (show 0 ≤ 640000 * Z^6 * (N:ℝ) by positivity) using 1
  ring
end
end RatioCount

namespace RatioCount
open Finset Real Filter Erdos456
open scoped Classical
noncomputable section

def early (N : ℕ) := (Icc 1 N).filter fun n => (p n:ℝ) ≤ 3*N*log N
def hits (h n : ℕ) := ∑ a ∈ B h, hit a n
def total (N h : ℕ) := ∑ n ∈ Icc 1 N, hits h n

lemma diag (N h : ℕ) (hl : (h:ℝ) ≤ log N) :
    ∑ n ∈ Icc 1 N, hits h n ^ 2 ≤ total N h + 1280000*Z^6*N := by
  let f := fun a b => if b < a then both N a b else 0
  have hs : (∑ n ∈ Icc 1 N, hits h n ^ 2) = ∑ a ∈ B h, ∑ b ∈ B h, both N a b := by
    simp only [hits,both,sq,sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [hs]
  have hle (a b : ℕ) : both N a b ≤
      (if a = b then ∑ n ∈ Icc 1 N, hit a n else 0) + f a b + f b a := by
    have he : both N b a = both N a b := by unfold both; simp_rw [mul_comm (hit b _)]
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · simp [f, he, hlt, hlt.ne, not_lt.mpr hlt.le]
    · simp only [f,lt_self_iff_false,if_false,if_true,add_zero]
      exact sum_le_sum fun _ _ => mul_le_of_le_one_right (hit01 ..).1 (hit01 ..).2
    · simp [f, he, hgt, hgt.ne', not_lt.mpr hgt.le]
  have hoff : ∑ a ∈ B h, ∑ b ∈ B h, f a b ≤ 640000*Z^6*N := by
    simpa only [sum_filter,f] using off_diag N h hl
  refine (sum_le_sum fun a (_ : a ∈ B h) => sum_le_sum fun b (_ : b ∈ B h) => hle a b).trans ?_
  simp only [sum_add_distrib, sum_ite_eq]
  rw [show (∑ a ∈ B h, if a ∈ B h then ∑ n ∈ Icc 1 N, hit a n else 0) = total N h by
        unfold total hits; rw [sum_comm (s := Icc 1 N)]; exact sum_congr rfl fun _ ha => if_pos ha,
      sum_comm (f := fun a b => f b a)]
  linarith

end
end RatioCount
namespace RatioCount
open Finset Nat Real Erdos456
open scoped Classical
noncomputable section

def cost (e : ℕ) := sInf {r : ℕ | ∃ q k : ℕ, q.Prime ∧ 0 < k ∧ r = q^k ∧ e ∣ r.totient}
def activity (e : ℕ) : ℝ := e / (cost e:ℝ)
def ratio (e : ℕ) : ℝ := e / (m e:ℝ)

lemma cover_spec {e : ℕ} (he : 0 < e) : 0 < m e ∧ e ∣ (m e).totient := by
  obtain ⟨q,_,hp,hq⟩ := Nat.forall_exists_prime_gt_and_modEq 0 he.ne' (Nat.coprime_one_left e)
  have h : {r : ℕ | 0 < r ∧ e ∣ r.totient}.Nonempty :=
    ⟨q,hp.pos, by rw [totient_prime hp]; exact (Nat.modEq_iff_dvd' hp.pos).mp hq.symm⟩
  exact Nat.sInf_mem h

lemma peel {n P : ℕ} (hn : 0 < n) (hP : P.Prime) (hd : P ∣ n)
    {r : ℕ} (hr : 0 < r) (hc : n ∣ r.totient) :
    ∃ e d q k c : ℕ, n = e*d ∧ P ∣ e ∧ q.Prime ∧ 0 < k ∧
      e ∣ (q^k).totient ∧ q^k * c = r ∧ d ∣ c.totient := by
  induction r using Nat.recOnPrimePow generalizing n with
  | zero => omega
  | one =>
    rw [totient_one] at hc
    exact (hP.ne_one (eq_one_of_dvd_one (hd.trans hc))).elim
  | prime_pow_mul a q k hq hqa hk ih =>
    have ha := Nat.pos_of_mul_pos_left hr
    rw [totient_mul ((hq.coprime_iff_not_dvd.mpr hqa).pow_left k)] at hc
    obtain ⟨u,v,hu,hv,h⟩ := exists_dvd_and_dvd_of_dvd_mul hc
    subst n
    have hv' : 0 < v := Nat.pos_of_mul_pos_left hn
    rcases hP.dvd_mul.mp hd with hpu|hpv
    · exact ⟨u,v,q,k,a,rfl,hpu,hq,hk,hu,rfl,hv⟩
    obtain ⟨e,d,p,j,c,he,hpe,hp,hj,hed,hbd,hcd⟩ := ih hv' hpv ha hv
    refine ⟨e,u*d,p,j,q^k*c,by rw [he,mul_left_comm],hpe,hp,hj,hed,
      by rw [mul_left_comm,hbd],?_⟩
    have hqc : ¬ q ∣ c := fun h => hqa (h.trans ⟨p^j,by rw [← hbd,mul_comm]⟩)
    rw [totient_mul ((hq.coprime_iff_not_dvd.mpr hqc).pow_left k)]
    exact Nat.mul_dvd_mul hu hcd

lemma packet {n : ℕ} (hn : Squarefree n) :
    ∃ S : Finset ℕ, (∀ e ∈ S, 1 < e ∧ e ∣ n) ∧ S.prod id = n ∧
      ratio n ≤ ∏ e ∈ S, activity e := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn0 := Nat.pos_of_ne_zero hn.ne_zero
    obtain ⟨hm,hc⟩ := cover_spec hn0
    by_cases hu : n = 1
    · subst n
      refine ⟨∅,by simp,by simp,?_⟩
      rw [prod_empty,ratio,div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast hm
    obtain ⟨P,hP,hd⟩ := Nat.exists_prime_and_dvd hu
    obtain ⟨e,d,q,k,c,he,hpe,hq,hk,hcov,heq,hcd⟩ := peel hn0 hP hd hm hc
    have hsize : q^k*m d ≤ m n := (Nat.mul_le_mul_left _ (show m d ≤ c from
      Nat.sInf_le ⟨Nat.pos_of_mul_pos_left (show 0 < q^k*c by rwa [heq]),hcd⟩)).trans_eq heq
    subst n
    have he0 := Nat.pos_of_mul_pos_right hn0
    have hd0 := Nat.pos_of_mul_pos_left hn0
    have he1 := hP.one_lt.trans_le (Nat.le_of_dvd he0 hpe)
    have hdlt : d < e*d := by simpa using Nat.mul_lt_mul_of_pos_right he1 hd0
    obtain ⟨S,hs,hprod,hwt⟩ := ih d hdlt (hn.squarefree_of_dvd (dvd_mul_left _ _))
    have heS : e ∉ S := fun h => he1.ne' (Nat.eq_one_of_dvd_coprimes (Nat.coprime_of_squarefree_mul hn) dvd_rfl (hs e h).2)
    refine ⟨insert e S,?_,by rw [prod_insert heS,hprod]; rfl,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact ⟨he1,dvd_mul_right ..⟩
      exact ⟨(hs j hj).1,dvd_mul_of_dvd_right (hs j hj).2 _⟩
    have hmem : q^k ∈ {r : ℕ | ∃ p t : ℕ, p.Prime ∧ 0 < t ∧ r=p^t ∧ e ∣ r.totient} :=
      ⟨q,k,hq,hk,rfl,hcov⟩
    have hle : cost e ≤ q^k := Nat.sInf_le hmem
    have hc0 : 0 < cost e := by
      obtain ⟨p,t,hp,_,heq,_⟩ := Nat.sInf_mem (Set.nonempty_of_mem hmem)
      unfold cost
      rw [heq]
      exact pow_pos hp.pos _
    rw [prod_insert heS]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hwt (by unfold activity; positivity))
    rw [ratio,activity,ratio,_root_.div_mul_div_comm,Nat.cast_mul]
    apply div_le_div_of_nonneg_left (by positivity) (by have := (cover_spec hd0).1; positivity)
    exact_mod_cast (Nat.mul_le_mul_right (m d) hle).trans hsize

lemma packet_sum {n : ℕ} (hn : Squarefree n) :
    ∑ d ∈ n.divisors, ratio d ≤ exp (∑ e ∈ n.divisors, activity e) := by
  choose! S hS hprod hwt using (fun d (hd : d ∈ n.divisors) =>
    packet (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)))
  have hi : Set.InjOn S n.divisors := by
    intro a ha b hb he
    rw [← hprod a ha,he,hprod b hb]
  have sub : n.divisors.image S ⊆ n.divisors.powerset := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr fun e he => Nat.mem_divisors.mpr
      ⟨(hS d hd e he).2.trans (Nat.dvd_of_mem_divisors hd),hn.ne_zero⟩
  have hpos (e) : 0 ≤ activity e := by unfold activity; positivity
  refine (sum_le_sum hwt).trans ?_
  rw [← sum_image (f := fun s => ∏ e ∈ s, activity e) hi]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => prod_nonneg fun e _ => hpos e)).trans ?_
  rw [← prod_one_add]
  exact Real.prod_one_add_le_exp_sum _ hpos
end
end RatioCount

namespace RatioCount
open OMALib.Sieve Finset Real
open scoped Classical
noncomputable section

lemma logMass (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, log p / p ≤ 2 * log N := by
  by_cases hN : N = 0
  · simp [hN]
  have sub : Nat.primesLE N ⊆ Icc 1 N := fun p hp =>
    mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩
  have h := div_sum N (fun d => ArithmeticFunction.vonMangoldt d)
  simp_rw [ArithmeticFunction.vonMangoldt_sum] at h
  have hN' : (0:ℝ) < N := by positivity
  apply le_of_mul_le_mul_left _ hN'
  rw [mul_sum]
  have hc : (∑ n ∈ Icc 1 N, log n) ≤ (N:ℝ)*log N := by
    simpa using sum_le_card_nsmul (Icc 1 N) (fun n : ℕ => log n) (log N)
      (fun n hn => log_le_log (by exact_mod_cast (show 0 < n from (mem_Icc.mp hn).1) : (0:ℝ) < n)
        (by exact_mod_cast (mem_Icc.mp hn).2))
  rw [h] at hc
  refine le_trans ?_ (show 2 * (∑ d ∈ Icc 1 N, (↑(N/d):ℝ)*ArithmeticFunction.vonMangoldt d) ≤ N*(2*log N)
    by linarith)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity)
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hpr.pos
  have hpN : 1 ≤ N/p := Nat.div_pos hle hpr.pos
  have hle' : (N:ℝ) ≤ 2*↑(N/p:ℕ)*p := by
    have he := Nat.div_add_mod N p
    have hm := Nat.mod_lt N hpr.pos
    exact_mod_cast (show N ≤ 2*(N/p)*p by nlinarith [Nat.le_mul_of_pos_left p hpN])
  rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hle' (log_natCast_nonneg p)]

def epsProd (P : Finset ℕ) := ∏ p ∈ P, (1 + 1 / (p:ℝ))

lemma eps_expand (P : Finset ℕ) :
    epsProd P = ∑ S ∈ P.powerset, 1/((S.prod id : ℕ) : ℝ) := by
  simp only [epsProd,prod_one_add,one_div,prod_inv_distrib,Nat.cast_prod,id]

lemma eps_pos (P : Finset ℕ) : 0 < epsProd P := prod_pos fun _ _ => by positivity

lemma epslog (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ S ∈ P.powerset, log ((S.prod id : ℕ) : ℝ) / ((S.prod id : ℕ) : ℝ) ≤
      (∑ p ∈ P, log p / p) * epsProd P := by
  induction P using Finset.induction_on with
  | empty => simp [epsProd]
  | insert p P hp ih =>
    have hpp := (hP p (mem_insert_self ..)).pos
    have h' : ∀ q ∈ P, q.Prime := fun q h => hP q (mem_insert_of_mem h)
    have hpl := log_natCast_nonneg p
    have he (S : Finset ℕ) (hS : S ∈ P.powerset) :
        log (((insert p S).prod id : ℕ) : ℝ) / (((insert p S).prod id : ℕ) : ℝ) =
        (1/(p:ℝ)) * (log ((S.prod id : ℕ) : ℝ) / ((S.prod id : ℕ) : ℝ)) +
        log p / p * (1/((S.prod id : ℕ) : ℝ)) := by
      have hs0 : 0 < S.prod id := prod_pos fun q h => (h' q (mem_powerset.mp hS h)).pos
      rw [prod_insert (fun h => hp (mem_powerset.mp hS h)),id_eq,Nat.cast_mul,
        log_mul (by positivity) (by positivity)]
      ring
    have hep : epsProd (insert p P) = (1+1/(p:ℝ))*epsProd P := prod_insert hp
    rw [sum_powerset_insert hp,sum_congr (s₁ := P.powerset) rfl he,sum_add_distrib,
      ← mul_sum, ← mul_sum, ← eps_expand, sum_insert hp, hep]
    have := eps_pos P
    nlinarith only [mul_le_mul_of_nonneg_left (ih h') (show 0 ≤ 1+1/(p:ℝ) by positivity),
      show 0 ≤ (log p / p)*(1/p)*epsProd P by positivity]

lemma eps_le (N : ℕ) (hn : 2 ≤ N) : epsProd (Nat.primesLE N) ≤ 2*(1+4*log N) := by
  let P := Nat.primesLE N
  have hp (p) (h : p ∈ P) := (Nat.mem_primesLE.mp h).2
  have hL := log_pos (by exact_mod_cast (show 1 < N from hn) : (1:ℝ) < N)
  have hlow : subsetMass (levelFamily P (N^4)) (fun p => (p:ℝ)⁻¹) ≤ 1 + 4*log N := by
    let D := levelFamily P (N^4)
    have hs : D.image (fun S => S.prod id) ⊆ Icc 1 (N^4) := by
      intro i hi
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
      exact mem_Icc.mpr ⟨prod_pos fun p h => (hp p (levelFamily_subset _ hs h)).pos,(mem_filter.mp hs).2⟩
    have he := harmonic_le_one_add_log (N^4)
    rw [harmonic_eq_sum_Icc,Nat.cast_pow,log_pow] at he
    push_cast at he
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity).trans he)
    have hi : Set.InjOn (fun S : Finset ℕ => S.prod id) D :=
      (prime_product_inj hp).mono (filter_subset ..)
    rw [sum_image hi]
    simp [D,subsetMass,id,prod_inv_distrib]
  have h := epslog P hp
  have h' := h.trans (mul_le_mul_of_nonneg_right (logMass N) (eps_pos P).le)
  have hall : 4*log N*epsProd P ≤
      4*log N*subsetMass (levelFamily P (N^4)) (fun p => (p:ℝ)⁻¹) +
      ∑ S ∈ P.powerset, log ((S.prod id : ℕ) : ℝ) / ((S.prod id : ℕ) : ℝ) := by
    rw [eps_expand,subsetMass,levelFamily,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun S hS => ?_
    have hs := log_natCast_nonneg (S.prod id)
    split
    · have hex : (∏ p ∈ S, (p:ℝ)⁻¹) = 1 / (↑(S.prod id):ℝ) := by
        simp [prod_inv_distrib,id]
      rw [hex]
      exact le_add_of_nonneg_right (div_nonneg hs (Nat.cast_nonneg _))
    · rename_i hl
      have hlt : (N:ℝ)^4 ≤ (S.prod id:ℕ) := by exact_mod_cast (le_of_not_ge hl)
      have hlog := log_le_log (by positivity) hlt
      rw [log_pow] at hlog
      norm_num only [Nat.cast_ofNat] at hlog
      rw [mul_zero,zero_add,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right hlog (by positivity)
  change epsProd P ≤ _
  apply le_of_mul_le_mul_left _ hL
  nlinarith only [hall,h',mul_le_mul_of_nonneg_left hlow hL.le]
end
end RatioCount

namespace RatioCount
open OMALib.Sieve Finset Real
open scoped Classical
noncomputable section

def M (N : ℕ) : ℝ := 1 + log N
def E (N : ℕ) := ∑ p ∈ Nat.primesLE N, 1/(p:ℝ)

lemma M1 (N) : 1 ≤ M N := le_add_of_nonneg_right (log_natCast_nonneg N)
lemma Mp (N) : 0 < M N := zero_lt_one.trans_le (M1 N)
lemma En (N) : 0 ≤ E N := sum_nonneg fun _ _ => by positivity

lemma Eu {N : ℕ} (hn : 2 ≤ N) : E N ≤ log (M N) + 5 := by
  let P := Nat.primesLE N
  have h : E N ≤ log (epsProd P) + ∑ p ∈ P, 1/(p:ℝ)^2 := by
    unfold epsProd
    rw [log_prod (fun p _ => by positivity),← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    let x := 1/(p:ℝ)
    have hx : 0 ≤ x := by unfold x; positivity
    have h := le_log_one_add_of_nonneg hx
    rw [show 1/(p:ℝ)^2 = (1/(p:ℝ))^2 by rw [div_pow,one_pow]]
    change x ≤ log (1+x) + x^2
    apply le_trans _ (add_le_add_left h _)
    rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    nlinarith [pow_nonneg hx 3]
  have sub : P ⊆ Ioc 0 N := fun p hp =>
    mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩
  have ht := (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by positivity)).trans (reciprocal_square_sum N)
  have hl : log (epsProd P) ≤ log (2^3*M N) :=
    log_le_log (eps_pos P) ((eps_le N hn).trans (by unfold M; linarith))
  rw [log_mul (by norm_num) (Mp N).ne',log_pow] at hl
  push_cast at hl
  linarith [log_two_lt_d9]

lemma El (N : ℕ) : log (M N) ≤ E N + 2 := by
  have h := log_le_squarefree 1 N one_ne_zero (Nat.primesLE N) Subset.rfl
  rw [filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2.not_dvd_one)] at h
  simp only [divisorWeight,Nat.divisors_one,sum_singleton,Nat.cast_one,div_one,mul_one] at h
  have hl : subsetMass (levelFamily (Nat.primesLE N) N) (fun p => (p:ℝ)⁻¹) ≤ exp (E N) := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
    rw [← prod_one_add]
    simp only [E, one_div]
    exact Real.prod_one_add_le_exp_sum _ fun _ => by positivity
  have he : 1 ≤ exp (E N) := one_le_exp (En N)
  rw [← log_exp (E N + 2)]
  apply log_le_log (Mp N)
  rw [exp_add]
  unfold M
  nlinarith [add_one_le_exp 2]

def wt (f : ℕ → ℝ) (s : ℕ) := ∏ p ∈ s.primeFactors, f p
def sqs (N : ℕ) := (Icc 1 N).filter Squarefree

lemma swt {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (N : ℕ) :
    ∑ s ∈ sqs N, wt f s / s ≤ exp (∑ p ∈ Nat.primesLE N, f p / p) := by
  refine le_trans ?_ (Real.prod_one_add_le_exp_sum (Nat.primesLE N) (f := fun p => f p / p)
    (fun p => div_nonneg (hf p) (by positivity)))
  rw [prod_one_add]
  have hi : Set.InjOn Nat.primeFactors (sqs N) := by
    intro a ha b hb he
    rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2,he,
      Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2]
  have hs : (sqs N).image Nat.primeFactors ⊆ (Nat.primesLE N).powerset := by
    intro S hS
    obtain ⟨s,h,rfl⟩ := mem_image.mp hS
    exact mem_powerset.mpr fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans
      (mem_Icc.mp (mem_filter.mp h).1).2,Nat.prime_of_mem_primeFactors hp⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun S _ _ =>
    prod_nonneg fun p _ => div_nonneg (hf p) (by positivity)))
  rw [sum_image hi]
  refine le_of_eq (sum_congr rfl fun s hs => ?_)
  rw [prod_div_distrib,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (mem_filter.mp hs).2]
  rfl

def omegaCut (Y s : ℕ) := (s.primeFactors.filter (· ≤ Y)).card
def load (a : ℝ) (Y s : ℕ) := exp (a * (omegaCut Y s:ℝ))

lemma weighted {N Y : ℕ} (h : Y ≤ N) (a : ℝ) :
    ∑ s ∈ sqs N, load a Y s / s ≤ exp (E N + (exp a - 1)*E Y) := by
  let f (p : ℕ) := if p ≤ Y then exp a else 1
  have hf (p) : 0 ≤ f p := by unfold f; split <;> positivity
  have hw (s) : load a Y s = wt f s := by
    unfold load omegaCut wt f
    rw [← prod_filter,prod_const,← exp_nat_mul,mul_comm]
  simp_rw [hw]
  refine (swt hf N).trans_eq (congrArg exp ?_)
  have he : Nat.primesLE Y = (Nat.primesLE N).filter (· ≤ Y) := by
    ext p
    simp only [Nat.mem_primesLE,mem_filter]; exact ⟨fun h0 => ⟨⟨h0.1.trans h,h0.2⟩,h0.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  unfold E
  rw [he,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  unfold f
  split_ifs <;> ring
end
end RatioCount

namespace RatioCount
open Finset Real Nat
open scoped Classical
noncomputable section

lemma factor_le {N : ℕ} (F : ℕ → ℕ → ℝ) (hF : ∀ a b, 0 ≤ F a b) :
    ∑ n ∈ sqs N, ∑ d ∈ n.divisors, F d (n/d) ≤
      ∑ d ∈ sqs N, ∑ b ∈ sqs N, F d b := by
  let S := (sqs N).sigma fun n => n.divisors
  let f (x : Σ _ : ℕ, ℕ) := (x.2,x.1/x.2)
  have key (x) (hx : x ∈ S) : (f x).1 * (f x).2 = x.1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hx).2)
  have hi : Set.InjOn f S := by
    rintro ⟨n,d⟩ hx ⟨m,e⟩ hy h
    have hh := (key _ hx).symm.trans ((congrArg (fun u : ℕ × ℕ => u.1 * u.2) h).trans (key _ hy))
    change n = m at hh
    have he : d = e := congrArg Prod.fst h
    rw [hh,he]
  have sub : S.image f ⊆ sqs N ×ˢ sqs N := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hn,hs⟩ := mem_filter.mp (mem_sigma.mp hy).1
    have hh : ∀ a, a ∣ y.1 → a ∈ sqs N := by
      intro a ha
      have hsq := hs.squarefree_of_dvd ha
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsq.ne_zero,
        (le_of_dvd (mem_Icc.mp hn).1 ha).trans (mem_Icc.mp hn).2⟩,hsq⟩
    exact mem_product.mpr ⟨hh _ (dvd_of_mul_right_eq _ (key _ hy)),
      hh _ (dvd_of_mul_left_eq _ (key _ hy))⟩
  rw [← sum_product (f := fun x : ℕ × ℕ => F x.1 x.2)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun x _ _ => hF _ _)
  rw [sum_image hi]
  unfold S
  rw [sum_sigma]

lemma load_mul {a b : ℕ} (hs : Squarefree (a*b)) (r : ℝ) (Y : ℕ) :
    load r Y (a*b) = load r Y a * load r Y b := by
  have hc := Nat.coprime_of_squarefree_mul hs
  have h : Disjoint a.primeFactors b.primeFactors := by
    rw [disjoint_left]
    intro p hp hq
    exact (Nat.prime_of_mem_primeFactors hp).ne_one
      (Nat.eq_one_of_dvd_coprimes hc (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq))
  unfold load omegaCut
  rw [hc.primeFactors_mul,filter_union,card_union_of_disjoint (h.mono (filter_subset ..) (filter_subset ..)),
    Nat.cast_add,mul_add,exp_add]

lemma avgDiv (N : ℕ) (F : ℕ → ℝ) (hf : ∀ d, 0 ≤ F d)
    (r : ℝ) (Y : ℕ → ℕ) (hY : ∀ d ∈ sqs N, Y d ≤ N) :
    ∑ s ∈ sqs N, (∑ e ∈ s.divisors, F e * load r (Y e) s) / s ≤
    ∑ e ∈ sqs N, (F e * load r (Y e) e / e) * exp (E N + (exp r-1)*E (Y e)) := by
  let G (e d : ℕ) := F e * load r (Y e) e / e * (load r (Y e) d / d)
  have hg (e d) : 0 ≤ G e d := by have := hf e; unfold G load; positivity
  refine le_trans ?_ ((factor_le (N := N) G hg).trans ?_)
  · apply le_of_eq
    refine sum_congr rfl fun s hs => ?_
    rw [sum_div]
    refine sum_congr rfl fun e he => ?_
    have heq := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)
    have hsq : Squarefree (e*(s/e)) := by rw [heq]; exact (mem_filter.mp hs).2
    have hm := load_mul hsq r (Y e)
    rw [heq] at hm
    dsimp [G]
    rw [hm,_root_.div_mul_div_comm,← Nat.cast_mul,heq,mul_assoc]
  · refine sum_le_sum fun e he => ?_
    unfold G
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (weighted (hY _ he) r) (by have := hf e; unfold load; positivity)
end
end RatioCount

namespace RatioCount
open Finset Real
open scoped Classical
noncomputable section

def boost (p s : ℕ) := exp ((omegaCut p s:ℝ) / 10 - 0.12 * E p)
def penalty (s : ℕ) := ∑ p ∈ s.primeFactors, boost p s
def discount (e : ℕ) := exp (0.35 * E e - 0.7 * (e.primeFactors.card:ℝ))
def atten (e s : ℕ) := exp (0.84 * E e) * load (-0.7) e s
def discountedSum (s : ℕ) := ∑ e ∈ s.divisors, activity e * atten e s

lemma Em : Monotone E := by
  intro i j h
  exact sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono h) fun _ _ _ => by positivity

lemma normal_bound (s e : ℕ) : boost e s ≤ 1 + penalty s := by
  let S := s.primeFactors.filter (· ≤ e)
  have hp : 0 ≤ penalty s := sum_nonneg fun _ _ => (exp_pos _).le
  by_cases he : S.Nonempty
  · let p := S.max' he
    obtain ⟨hps,hpe⟩ := mem_filter.mp (show p ∈ S from max'_mem S he)
    have heq : omegaCut p s = omegaCut e s := by
      unfold omegaCut
      congr 1
      ext q
      exact ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans hpe⟩,
        fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,le_max' S q h⟩⟩
    have hh : boost p s ≤ penalty s :=
      single_le_sum (f := fun q => boost q s) (fun _ _ => (exp_pos _).le) hps
    refine le_trans ?_ (hh.trans (by linarith))
    unfold boost
    rw [heq]
    exact exp_le_exp.mpr (by linarith [Em hpe])
  · have heq : omegaCut e s = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
    refine le_trans ?_ (le_add_of_nonneg_right hp)
    unfold boost
    rw [heq,exp_le_one_iff]
    simp
    linarith [En e]

lemma activity_payment (s : ℕ) :
    ∑ e ∈ s.divisors, activity e ≤ (1+penalty s)^7 * discountedSum s := by
  unfold discountedSum
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  have h := pow_le_pow_left₀ (show 0 ≤ boost e s from (exp_pos _).le) (normal_bound s e) 7
  have he : boost e s ^ 7 * atten e s = 1 := by
    unfold boost atten load
    rw [← exp_nat_mul, ← exp_add, ← exp_add]
    push_cast; ring_nf; exact exp_zero
  have hp : 0 ≤ activity e * atten e s := by unfold activity atten load; positivity
  exact le_trans (by rw [mul_left_comm,he,mul_one]) (mul_le_mul_of_nonneg_right h hp)

lemma avg_activity (N : ℕ) :
    ∑ s ∈ sqs N, discountedSum s / s ≤
    exp (E N) * (∑ e ∈ sqs N, activity e * discount e / e) := by
  have h := avgDiv N (fun e => activity e * exp (0.84 * E e))
    (fun e => by unfold activity; positivity) (-0.7) id
    (fun e he => (mem_Icc.mp (mem_filter.mp he).1).2)
  simp only [id_eq,mul_assoc] at h
  refine h.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun e he => ?_
  have heq : omegaCut e e = e.primeFactors.card := by
    unfold omegaCut
    rw [filter_true_of_mem (fun p hp => Nat.le_of_mem_primeFactors hp)]
  have he1 : exp (-0.7) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp (by linarith [log_two_lt_d9])
  unfold load discount
  rw [heq]
  simp only [div_eq_mul_inv,← exp_add]
  calc
    _ = activity e * (e:ℝ)⁻¹ *
        exp (0.84*E e + -0.7 * (e.primeFactors.card:ℝ) + (E N + (exp (-0.7) - 1)*E e)) := by
          simp only [exp_add]; ring
    _ ≤ activity e * (e:ℝ)⁻¹ * exp (E N + (0.35*E e - 0.7 * (e.primeFactors.card:ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by unfold activity; positivity)
          rw [exp_le_exp]; nlinarith [En e]
    _ = _ := by rw [exp_add]; ring

lemma e_increment (N : ℕ) :
    E (N+1) = E N + (if (N+1).Prime then 1/((N:ℝ)+1) else 0) := by
  unfold E
  by_cases h : (N+1).Prime
  · have he : Nat.primesLE (N+1) = insert (N+1) (Nat.primesLE N) := by
      ext p; simp only [Nat.mem_primesLE,mem_insert]
      rcases eq_or_ne p (N+1) with rfl|hn <;> simp_all <;> omega
    rw [he,sum_insert (by simp [Nat.mem_primesLE]),if_pos h]
    push_cast; ring
  · have he : Nat.primesLE (N+1) = Nat.primesLE N := by
      ext p; simp only [Nat.mem_primesLE]
      by_cases hp : p = N+1 <;> simp_all <;> omega
    rw [he,if_neg h,add_zero]

lemma bounded_hazard (N : ℕ) :
    (∑ d ∈ Icc 1 N, if d.Prime then exp (-0.005*E d) / d else 0)
      + 200*exp (-0.005*E N) ≤ 200 := by
  induction N with
  | zero => simp [E]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    by_cases h : (n+1).Prime
    · rw [if_pos h]
      have hm := mul_le_mul_of_nonneg_right (add_one_le_exp (0.005/((n:ℝ)+1)))
        (exp_pos (-0.005*E (n+1))).le
      rw [← exp_add,show 0.005/((n:ℝ)+1)+ -0.005*E (n+1) = -0.005*E n by
        rw [e_increment,if_pos h]; ring] at hm
      push_cast; simp only [div_eq_mul_inv] at hm ih ⊢; linarith
    · rw [if_neg h,e_increment,if_neg h,add_zero,add_zero]
      exact ih
end
end RatioCount

namespace RatioCount
open Finset Real
open scoped Classical
noncomputable section

lemma exp_small : exp 0.1 ≤ 1.115 := by
  have h := exp_bound_div_one_sub_of_interval (show (0:ℝ) ≤ 0.1 by norm_num) (by norm_num)
  linarith

lemma avgPenalty (N : ℕ) :
    ∑ s ∈ sqs N, penalty s / s ≤ 400 * exp (E N) := by
  let F (e : ℕ) := if e.Prime then exp (-0.12*E e) else 0
  have hf (e) : 0 ≤ F e := by unfold F; split <;> positivity
  have hh (s : ℕ) : penalty s = ∑ e ∈ s.divisors, F e * load 0.1 e s := by
    have h : s.primeFactors = s.divisors.filter Nat.Prime := by
      ext p; simp only [Nat.mem_primeFactors,mem_filter,Nat.mem_divisors]; tauto
    unfold penalty
    rw [h,sum_filter]
    refine sum_congr rfl fun e _ => ?_
    unfold F boost load
    split
    · rw [← exp_add]; congr 1; ring
    · ring
  simp_rw [hh]
  refine (avgDiv N F hf 0.1 id (fun e he => (mem_Icc.mp (mem_filter.mp he).1).2)).trans ?_
  have hh' := (le_of_add_le_of_nonneg_left (bounded_hazard N) (by positivity))
  have sub : sqs N ⊆ Icc 1 N := filter_subset .. 
  have hl := (sum_le_sum_of_subset_of_nonneg sub (f := fun d =>
      if d.Prime then exp (-0.005*E d) / d else 0) (fun d _ _ => by split <;> positivity)).trans hh'
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*exp (E N) by positivity)).trans_eq
    (by ring))
  rw [mul_sum]
  refine sum_le_sum fun e he => ?_
  unfold F load
  by_cases h : e.Prime
  · have hone : omegaCut e e = 1 := by simp [omegaCut,h.primeFactors,filter_singleton]
    simp only [if_pos h,id_eq,hone,Nat.cast_one,mul_one]
    have hv : exp (-0.12*E e) * exp (E N+(exp 0.1-1)*E e) ≤ exp (E N)*exp (-0.005*E e) := by
      rw [← exp_add,← exp_add,exp_le_exp]
      nlinarith [En e,exp_small]
    calc
      _ = exp 0.1 * (exp (-0.12*E e) * exp (E N+(exp 0.1-1)*E e)) / e := by ring
      _ ≤ 2 * (exp (E N)*exp (-0.005*E e)) / e := by
        gcongr; linarith [exp_small]
      _ = _ := by ring
  · simp [h]

def damping (d : ℕ) := exp (-0.66 * (d.primeFactors.card:ℝ))

lemma damp_pos (e) : 0 < damping e := exp_pos _

lemma avgDamp (N : ℕ) :
    ∑ a ∈ sqs N, T a ^ 2 * damping a / a ≤ Z^2 * exp (0.53 * E N) := by
  let F (e : ℕ) := 1 / (e:ℝ)^((1:ℝ)/2)
  have hf (e) : 0 ≤ F e := by unfold F; positivity
  have hz := zero_le_one.trans Zpos
  have ha := avgDiv N F hf (-0.66) (fun _ => N) (fun _ _ => le_rfl)
  have hload (a) (h : a ∈ sqs N) : load (-0.66) N a = damping a := by
    unfold load damping omegaCut
    rw [filter_true_of_mem (fun p hp => (Nat.le_of_mem_primeFactors hp).trans
      (mem_Icc.mp (mem_filter.mp h).1).2)]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ha hz).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [← sum_mul,hload a ha,← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Tsq a) (damp_pos a).le)
      (by positivity)
  · have he : exp (-0.66) ≤ 0.53 := by
      have h : exp 0.04 ≤ 1/0.96 := by
        exact (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 0.04) (by norm_num)).trans (by norm_num)
      rw [show (-0.66:ℝ) = 0.04 - 0.7 by norm_num,exp_sub,div_le_iff₀ (by positivity)]
      have he : (2:ℝ) ≤ exp 0.7 := by rw [← log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)]; linarith [log_two_lt_d9]
      linarith
    rw [sq,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hz
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Zbound (sqs N)) (exp_pos _).le)
    rw [sum_mul]
    refine sum_le_sum fun e he' => ?_
    have hp : (0:ℝ) < e := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp he').1).1
    apply mul_le_mul _ (exp_le_exp.mpr (by nlinarith [En N])) (by positivity) (by positivity)
    have hl : load (-0.66) N e ≤ 1 := exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
    refine (div_le_div_of_nonneg_right (mul_le_of_le_one_right (hf e) hl) hp.le).trans_eq ?_
    unfold F
    rw [show (3:ℝ)/2 = 1/2+1 by norm_num,rpow_add hp,rpow_one]
    ring
end
end RatioCount

namespace RatioCount
open Finset Real
open scoped Classical
noncomputable section

lemma harmonicM (N : ℕ) : ∑ i ∈ Icc 1 N, 1 / (i:ℝ) ≤ M N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [M,one_div] using h

lemma abel {f : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n : ℕ, ∑ i ∈ Icc 1 n, f i ≤ C*n) (N : ℕ) :
    ∑ i ∈ Icc 1 N, f i / i ≤ C*M N := by
  have hh (n : ℕ) : (∑ i ∈ Icc 1 n, f i / i) + (C*n - ∑ i ∈ Icc 1 n, f i) / (n+1:ℝ) ≤
      C*∑ i ∈ Icc 1 n, 1/(i:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := div_le_div_of_nonneg_left (sub_nonneg.mpr (h (n+1)))
        (by positivity : (0:ℝ) < (n:ℝ)+1) (by push_cast; linarith : (n:ℝ)+1 ≤ ↑(n+1:ℕ)+1)
      refine (add_le_add le_rfl h1).trans ?_
      simp only [sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.cast_add,Nat.cast_one]
      simp only [div_eq_mul_inv] at ih ⊢
      linarith
  exact (le_of_add_le_of_nonneg_left (hh N)
    (div_nonneg (sub_nonneg.mpr (h N)) (by positivity))).trans
    (mul_le_mul_of_nonneg_left (harmonicM N) hc)

lemma abelT (N : ℕ) : ∑ i ∈ Icc 1 N, T i ^ 2 / i ≤ Z^2 * M N :=
  abel (sq_nonneg Z) avgT N

def duo (b i : ℕ) : ℝ := if i.Prime ∧ (b*i+1).Prime then log i ^ 2 else 0
lemma duo_nn (b i : ℕ) : 0 ≤ duo b i := by unfold duo; split <;> positivity

lemma duoSum {b : ℕ} (hb : 0 < b) (N : ℕ) :
    ∑ i ∈ Icc 1 N, duo b i / i ≤ 10000*T b ^ 2*M N := by
  apply abel (by positivity)
  intro x
  have hp := pair_bound (x := x) (a := 1) (s := 0) (by simp) hb
  simp only [pairs,one_mul,add_zero,zero_mul,tsub_zero,mul_one] at hp
  unfold duo
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ (log x ^ 2) (fun i hi => ?_)).trans (by
    rw [nsmul_eq_mul]; exact hp.trans_eq (by ring))
  have h := mem_Icc.mp (mem_filter.mp hi).1
  exact pow_le_pow_left₀ (log_natCast_nonneg i)
    (log_le_log (Nat.cast_pos.mpr h.1) (Nat.cast_le.mpr h.2)) 2
end
end RatioCount

namespace RatioCount
open Finset Real
open scoped Classical
noncomputable section

lemma split_power {e q k : ℕ} (hs : Squarefree e) (hp : q.Prime) (hk : 0 < k)
    (hc : e ∣ (q^k).totient) :
    (∃ b, 0 < b ∧ q = e*b+1) ∨
      (∃ f g : ℕ, 0 < f ∧ 0 < g ∧ e = q*f ∧ q = f*g+1 ∧ 2 ≤ k) := by
  have hq := hp.one_lt
  by_cases hb : e ∣ q-1
  · obtain ⟨b,hb⟩ := hb
    exact Or.inl ⟨b,Nat.pos_of_mul_pos_left (by omega : 0 < e*b),by omega⟩
  have hk' : 2 ≤ k := by
    by_contra! ht
    rw [show k = 1 by omega,pow_one,Nat.totient_prime hp] at hc
    contradiction
  rw [Nat.totient_prime_pow hp hk] at hc
  obtain ⟨x,f,hx,hf,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hc
  have hd := ((hs.squarefree_of_dvd (dvd_mul_right x f)).dvd_pow_iff_dvd
    (by omega : k-1 ≠ 0)).mp hx
  rcases (Nat.dvd_prime hp).mp hd with he|he
  · simp [he,hf] at hb
  obtain ⟨g,hg⟩ := hf
  have hp' : 0 < f*g := by omega
  exact Or.inr ⟨f,g,Nat.pos_of_mul_pos_right hp',Nat.pos_of_mul_pos_left hp',by rw [he],
    by omega,hk'⟩

def chainWt (e : ℕ) : ℝ :=
  ∑ f ∈ e.divisors, if 1 < e/f ∧ f ∣ (e/f)-1 then M e ^ 2 / ((e/f:ℕ):ℝ)^2 else 0

lemma chain_nn (e) : 0 ≤ chainWt e := sum_nonneg fun f _ => by
  have := Mp e; split <;> positivity

lemma chain_lower {q f g : ℕ} (hf : 0 < f) (hg : 0 < g) (hq : q = f*g+1) :
    M (q*f) ^ 2 / (q:ℝ)^2 ≤ chainWt (q*f) := by
  have hp : 0 < q := by omega
  have hd : f ∣ q-1 := ⟨g,by omega⟩
  unfold chainWt
  refine le_trans ?_ (single_le_sum (f := fun i : ℕ =>
    if 1 < q*f/i ∧ i ∣ q*f/i-1 then M (q*f) ^ 2 / (↑(q*f/i:ℕ):ℝ)^2 else 0)
      (fun i _ => by have := Mp (q*f); split <;> positivity)
      (Nat.mem_divisors.mpr ⟨dvd_mul_left f q,by positivity⟩))
  have h1 : 1 < q := by have := Nat.mul_pos hf hg; omega
  rw [Nat.mul_div_cancel _ hf,if_pos (And.intro h1 hd)]

end
end RatioCount

namespace RatioCount
open Finset Real
open scoped Classical
noncomputable section

lemma grid (S : Finset ℕ) (D : ℕ → Finset ℕ) (A B : Finset ℕ)
    (u v : ℕ → ℕ → ℕ) (F G : ℕ → ℕ → ℝ)
    (hf : ∀ e d, 0 ≤ F e d)
    (sub : ∀ e ∈ S, ∀ d ∈ D e, ∃ a ∈ A, ∃ b ∈ B, u a b = e ∧ v a b = d)
    (h : ∀ a ∈ A, ∀ b ∈ B, F (u a b) (v a b) ≤ G a b) :
    (∑ e ∈ S, ∑ d ∈ D e, F e d) ≤ ∑ a ∈ A, ∑ b ∈ B, G a b := by
  let f : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun x => ⟨u x.1 x.2,v x.1 x.2⟩
  have hs : S.sigma D ⊆ (A ×ˢ B).image f := by
    rintro ⟨e,d⟩ hm
    obtain ⟨a,ha,b,hb,hu,hv⟩ := sub _ (mem_sigma.mp hm).1 _ (mem_sigma.mp hm).2
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,by simp [f,hu,hv]⟩
  have ht := (sum_le_sum_of_subset_of_nonneg hs (f := fun x => F x.1 x.2)
    (fun x _ _ => hf _ _)).trans (sum_image_le_of_nonneg fun x _ => hf _ _)
  rw [sum_sigma,sum_product] at ht
  exact ht.trans (sum_le_sum fun a ha => sum_le_sum fun b hb => h a ha b hb)

lemma chain_size {f g : ℕ} (hf : 0 < f) (hg : 0 < g) :
    M ((f*g+1)*f) ^ 2 / (↑(f*g+1:ℕ):ℝ)^2 ≤
      100 * (1 / (f:ℝ)^((3:ℝ)/2)) * (1 / (g:ℝ)^((3:ℝ)/2)) := by
  let q := f*g+1
  have hl : f ≤ q := (Nat.le_mul_of_pos_right _ hg).trans (Nat.le_succ _)
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq0 := zero_lt_one.trans_le hq
  have hr0 : M (q*f) ≤ 10*(q:ℝ)^((1:ℝ)/4) := by
    have h := log_le_log (by positivity : (0:ℝ) < f) (Nat.cast_le.mpr hl)
    have he := log_le_rpow_div hq0.le (by norm_num : (0:ℝ) < 1/4)
    have he' := one_le_rpow hq (by norm_num : (0:ℝ) ≤ 1/4)
    unfold M
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linarith
  have hr := pow_le_pow_left₀ (Mp _).le hr0 2
  rw [mul_pow, ← rpow_mul_natCast hq0.le,show (1:ℝ)/4*↑(2:ℕ)=1/2 by norm_num,
    show (10:ℝ)^2=100 by norm_num] at hr
  calc
    _ ≤ 100*(q:ℝ)^((1:ℝ)/2) / (q:ℝ)^2 := div_le_div_of_nonneg_right hr (sq_nonneg _)
    _ = 100 / (q:ℝ)^((3:ℝ)/2) := by
      rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc,← rpow_add hq0,
        show (1:ℝ)/2+3/2=2 by norm_num,rpow_two]
    _ ≤ 100 / ((f:ℝ)*g)^((3:ℝ)/2) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      apply rpow_le_rpow (by positivity) _ (by norm_num)
      exact_mod_cast Nat.le_succ (f*g)
    _ = _ := by rw [mul_rpow (by positivity) (by positivity)]; ring

lemma chain_sum (N : ℕ) : ∑ e ∈ Icc 1 N, chainWt e ≤ 100*Z^2 := by
  let I := Icc 1 N
  let D (e : ℕ) := e.divisors.filter fun f => 1 < e/f ∧ f ∣ e/f-1
  let F (e f : ℕ) := M e ^ 2 / (↑(e/f:ℕ):ℝ)^2
  let W (a : ℕ) := 1 / (a:ℝ)^((3:ℝ)/2)
  have eq (e) : chainWt e = ∑ f ∈ D e, F e f := by unfold chainWt D F; rw [sum_filter]
  simp_rw [eq]
  refine (grid I D I I (fun f g => (f*g+1)*f) (fun f _ => f)
    F (fun f g => 100*W f*W g) (fun e _ => by have := Mp e; unfold F; positivity) ?_ ?_).trans ?_
  · intro e he f h
    obtain ⟨hd,hq2,hf⟩ := mem_filter.mp h
    have hf0 := Nat.pos_of_mem_divisors hd
    have hfe := Nat.dvd_of_mem_divisors hd
    have heq := Nat.div_mul_cancel hfe
    have hqp := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp he).1 hfe) hf0
    obtain ⟨g,hg⟩ := hf
    have hz : g ≠ 0 := by intro h; subst g; simp at hg; omega
    have heg : f*g+1 = e/f := by omega
    have hg' := Nat.le_mul_of_pos_left g hf0
    have hd' := Nat.div_le_self e f
    have hn := (mem_Icc.mp he).2
    refine ⟨f,mem_Icc.mpr ⟨hf0,(Nat.le_of_dvd (mem_Icc.mp he).1 hfe).trans hn⟩,g,
      mem_Icc.mpr (by omega),by rw [heg,heq],rfl⟩
  · intro f hf g hg
    unfold F
    rw [Nat.mul_div_cancel _ (mem_Icc.mp hf).1]
    exact chain_size (mem_Icc.mp hf).1 (mem_Icc.mp hg).1
  · simp only [← mul_sum,← sum_mul]
    rw [sq,← mul_assoc]
    have hp : 0 ≤ ∑ i ∈ I, W i := sum_nonneg fun _ _ => by unfold W; positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Zbound I) (by norm_num)) (Zbound I)
      hp (by have := Zpos; positivity)
end
end RatioCount

namespace RatioCount
open Finset Real
open scoped Classical
noncomputable section

def fee (b e p : ℕ) := damping (e/p) / (↑(e/p:ℕ):ℝ) * (duo (e/p*b) p / p)
def row (B e : ℕ) := ∑ b ∈ Icc 1 B, (∑ p ∈ e.primeFactors, fee b e p) / b

lemma fee_nn (b e p) : 0 ≤ fee b e p := by
  have := damp_pos (e/p)
  have := duo_nn (e/p*b) p
  unfold fee; positivity

lemma row_nn (B e) : 0 ≤ row B e :=
  sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => fee_nn ..) (by positivity)

lemma Tprod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : T (a*b)^2 ≤ T a^2*T b^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (zero_le_one.trans (oneT (Nat.mul_pos ha hb))) (Tmul ha hb) _

lemma fees {X b : ℕ} (hb : 0 < b) :
    ∑ e ∈ sqs X, ∑ p ∈ e.primeFactors, fee b e p ≤
      10000 * M X * (Z^2 * exp (0.53 * E X)) * T b ^ 2 := by
  refine (grid (sqs X) Nat.primeFactors (sqs X) (Icc 1 X)
    (fun a p => p*a) (fun _ p => p) (fee b)
    (fun a p => damping a/a * (duo (a*b) p / p)) (fee_nn b) ?_ ?_).trans ?_
  · intro e he p hp
    obtain ⟨h,hs⟩ := mem_filter.mp he
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hh := hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)
    have hl := (mem_Icc.mp h).2
    exact ⟨e/p,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hh.ne_zero,
      (Nat.div_le_self _ _).trans hl⟩,hh⟩,p,mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
        (Nat.le_of_mem_primeFactors hp).trans hl⟩,Nat.mul_div_cancel' hd,rfl⟩
  · intro a ha p hp
    unfold fee
    rw [Nat.mul_div_cancel_left _ (mem_Icc.mp hp).1]
  · have hm := Mp X
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (avgDamp X) (by positivity)) (sq_nonneg (T b)))
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun a ha => ?_
    have ha' := (mem_Icc.mp (mem_filter.mp ha).1).1
    have hd := damp_pos a
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (duoSum (Nat.mul_pos ha' hb) X) (by positivity)).trans ?_
    calc
      _ ≤ damping a/a * (10000 * (T a^2 * T b^2)*M X) := by gcongr; exact Tprod ha' hb
      _ = _ := by ring

lemma rows (B X : ℕ) :
    ∑ e ∈ sqs X, row B e ≤ 10000 * M X * (Z^2 * exp (0.53 * E X)) * (Z^2 * M B) := by
  unfold row
  rw [sum_comm]
  have := Mp X
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (abelT B) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun b hb => ?_
  rw [← sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (fees (mem_Icc.mp hb).1) (by positivity)

lemma log_factor {e : ℕ} (hs : Squarefree e) :
    log e = ∑ p ∈ e.primeFactors, log p := by
  have h := congrArg (fun x : ℕ => log x) (Nat.prod_primeFactors_of_squarefree hs)
  simp only [Nat.cast_prod] at h
  exact h.symm.trans (log_prod fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

lemma omega_less {a e : ℕ} (hd : a ∣ e) (he : e ≠ 0) :
    exp (-0.7*(e.primeFactors.card:ℝ)) * e.primeFactors.card ≤ 25 * damping a := by
  have hm : (a.primeFactors.card:ℝ) ≤ e.primeFactors.card :=
    Nat.cast_le.mpr (card_le_card (Nat.primeFactors_mono hd he))
  let t := (e.primeFactors.card:ℝ)
  calc
    _ ≤ exp (-0.7*t) * (25*exp (0.04*t)) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      linarith [add_one_le_exp (0.04*t)]
    _ = 25 * exp (-0.66*t) := by rw [mul_left_comm,← exp_add]; ring_nf
    _ ≤ _ := by unfold damping; apply mul_le_mul_of_nonneg_left _ (by norm_num)
                rw [exp_le_exp]; unfold t; linarith

lemma row_lb {e b B : ℕ} (hs : Squarefree e) (hb : b ∈ Icc 1 B) (hq : (e*b+1).Prime) :
    exp (-0.7*(e.primeFactors.card:ℝ)) * log e ^ 2 / e / b ≤ 25 * row B e := by
  unfold row
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum (f := fun b : ℕ =>
      (∑ p ∈ e.primeFactors, fee b e p) / b)
    (fun b _ => div_nonneg (sum_nonneg fun _ _ => fee_nn ..) (Nat.cast_nonneg b)) hb) (by norm_num))
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg b)
  rw [log_factor hs]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq
    (exp_pos _).le) (Nat.cast_nonneg e)).trans ?_
  rw [← mul_assoc,mul_sum,sum_div,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hd := Nat.dvd_of_mem_primeFactors hp
  have heq := Nat.div_mul_cancel hd
  have hh : (e/p*b*p+1).Prime := by rw [mul_right_comm,heq]; exact hq
  unfold fee duo
  rw [if_pos ⟨Nat.prime_of_mem_primeFactors hp,hh⟩,div_mul_div_comm,← Nat.cast_mul,heq,
    ← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (omega_less (Nat.div_dvd_of_dvd hd) hs.ne_zero) (sq_nonneg _)) (Nat.cast_nonneg _)
end
end RatioCount

namespace RatioCount
open Finset Real
open scoped Classical
noncomputable section

def level (e : ℕ) := ⌊E e⌋₊
def cap (k : ℕ) := ⌊exp (2*(k:ℝ)+2)⌋₊
def bill (k e : ℕ) := exp (-1.65*(k:ℝ)+12) * (1/(e:ℝ)+225*row (cap k) e)

lemma bill_nn (k e) : 0 ≤ bill k e := by have := row_nn (cap k) e; unfold bill; positivity

lemma top_level (e) : E e < (level e : ℝ)+1 := Nat.lt_floor_add_one _
lemma low_level (e) : (level e : ℝ) ≤ E e := Nat.floor_le (En _)

lemma log_low {e k : ℕ} (he : 2 ≤ e) (hl : (k:ℝ) ≤ E e) :
    exp (k-5:ℝ) ≤ 3*log e := by
  have hp := log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast he : (2:ℝ) ≤ e)
  have hm := exp_le_exp.mpr (show (k:ℝ)-5 ≤ log (M e) by linarith [Eu he])
  rw [exp_log (Mp _)] at hm
  unfold M at hm
  linarith [log_two_gt_d9]

lemma bill_small {e b k : ℕ} (hs : Squarefree e) (he : 2 ≤ e)
    (hl : (k:ℝ) ≤ E e) (hu : E e < (k:ℝ)+1)
    (hb : b ∈ Icc 1 (cap k)) (hq : (e*b+1).Prime) :
    discount e / (e:ℝ) / b ≤ bill k e := by
  let D := exp (-0.7*(e.primeFactors.card:ℝ))
  have hd : 0 < D := exp_pos _
  have h1 : exp (0.35*E e) ≤ exp (-1.65*(k:ℝ)+12) * (9 * log e ^ 2) := by
    calc
      _ ≤ exp (-1.65*(k:ℝ)+12) * exp (k-5:ℝ)^2 := by
        rw [sq,← exp_add,← exp_add,exp_le_exp]; linarith
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        nlinarith [pow_le_pow_left₀ (exp_pos _).le (log_low he hl) 2]
  have ht := row_lb hs hb hq
  unfold bill discount
  rw [sub_eq_add_neg,exp_add,← neg_mul]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 hd.le) (Nat.cast_nonneg e)) (Nat.cast_nonneg b)).trans ?_
  calc
    _ = exp (-1.65*(k:ℝ)+12) * (9*(D * log e ^ 2/e/b)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      unfold D
      linarith only [ht,show (0:ℝ) ≤ 1/e by positivity]

lemma bill_prime {e b : ℕ} (hs : Squarefree e) (he : 2 ≤ e) (hb : 0 < b)
    (hq : (e*b+1).Prime) : discount e / (e:ℝ) / b ≤ bill (level e) e := by
  by_cases h : b ≤ cap (level e)
  · exact bill_small hs he (low_level e) (top_level e) (mem_Icc.mpr ⟨hb,h⟩) hq
  have hu := top_level e
  have hl : exp (2*(level e:ℝ)+2) ≤ b := le_of_lt (Nat.lt_of_floor_lt (lt_of_not_ge h))
  have hd : discount e ≤ exp (-1.65*(level e:ℝ)+12) * b := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (exp_pos _).le)
    rw [discount,← exp_add,exp_le_exp]
    linarith [Nat.cast_nonneg (α := ℝ) e.primeFactors.card]
  unfold bill
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 225) (row_nn _ _))) (exp_pos _).le)
  rw [div_right_comm,mul_one_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : (0:ℝ) < b)).mpr hd) (by positivity)

lemma cost_bound {e : ℕ} (hs : Squarefree e) :
    activity e * discount e / e ≤ bill (level e) e + exp 5 * chainWt e := by
  have hep := Nat.pos_of_ne_zero hs.ne_zero
  have hr : (0:ℝ) < e := by positivity
  have hn := bill_nn (level e) e
  have hh := chain_nn e
  have hd : 0 < discount e := exp_pos _
  have heq : activity e * discount e / e = discount e / cost e := by
    unfold activity; field_simp
  rw [heq]
  by_cases hc : cost e = 0
  · rw [hc,Nat.cast_zero,div_zero]; positivity
  by_cases he : e = 1
  · subst e
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le hh))
    have h0 : E 1 = 0 := by simp [E]
    have h1 : (1:ℝ) ≤ cost 1 := by exact_mod_cast Nat.pos_of_ne_zero hc
    have h2 : discount 1 ≤ 1 := by simp [discount,h0]
    have h3 := row_nn (cap (level 1)) 1
    unfold bill
    refine (div_le_one_of_le₀ (h2.trans h1) (by positivity)).trans ?_
    apply one_le_mul_of_one_le_of_one_le
    · apply one_le_exp; simp [level,h0]
    · simp only [Nat.cast_one,div_one]; linarith
  have he2 : 2 ≤ e := by omega
  let S := {r : ℕ | ∃ q k : ℕ, q.Prime ∧ 0 < k ∧ r = q^k ∧ e ∣ r.totient}
  have hS : S.Nonempty := by
    by_contra h
    apply hc
    change sInf S = 0
    rw [Set.not_nonempty_iff_eq_empty.mp h,Nat.sInf_empty]
  obtain ⟨q,k,hq,hk,heq',hdiv⟩ : cost e ∈ S := Nat.sInf_mem hS
  rw [heq'] at hdiv ⊢
  rcases split_power hs hq hk hdiv with ⟨b,hb,h⟩|⟨f,g,hf,hg,h,hg',hk'⟩
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le hh))
    refine le_trans ?_ (bill_prime hs he2 hb (by rw [← h]; exact hq))
    rw [div_div]
    exact div_le_div_of_nonneg_left hd.le (by positivity) (by
      exact_mod_cast (show e*b ≤ q by omega).trans (Nat.le_self_pow hk.ne' q))
  · refine le_trans ?_ (le_add_of_nonneg_left hn)
    have hu : discount e ≤ exp 5 * M e := by
      have h := Eu he2
      have hl := En e
      rw [← exp_log (Mp e),← exp_add,discount,exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) e.primeFactors.card]
    have hq0 := hq.pos
    have hl : (q:ℝ)^2 ≤ ↑(q^k:ℕ) := by exact_mod_cast Nat.pow_le_pow_right hq0 hk'
    refine (div_le_div₀ (mul_nonneg (exp_pos _).le (Mp e).le) hu (by positivity : (0:ℝ)<(q:ℝ)^2) hl).trans ?_
    rw [mul_div_assoc,h]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact le_trans (div_le_div_of_nonneg_right (le_self_pow₀ (M1 _) (by decide : 2 ≠ 0))
      (sq_nonneg _)) (chain_lower hf hg hg')
end
end RatioCount

namespace RatioCount
open Finset Real
open scoped Classical
noncomputable section

lemma cap_M (k : ℕ) : M (cap k) ≤ 50*exp (0.05*(k:ℝ)) := by
  have h : log (cap k) ≤ 2*(k:ℝ)+2 := by
    by_cases hz : cap k = 0
    · rw [hz,Nat.cast_zero,log_zero]; positivity
    have hu := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
      (show (cap k:ℝ) ≤ exp (2*(k:ℝ)+2) from Nat.floor_le (exp_pos _).le)
    rwa [log_exp] at hu
  unfold M
  linarith [add_one_le_exp (0.05*(k:ℝ)),Nat.cast_nonneg (α := ℝ) k]

def billC := exp 15 + 112500000 * Z^4 * exp 16
lemma billCp : 0 < billC := by unfold billC; positivity

lemma exp_level (k : ℕ) :
    exp (-1.65*(k:ℝ)+12) * (exp ((k:ℝ)+3) +
      225 * (10000 * exp ((k:ℝ)+3) * (Z^2 * exp (0.53 * (k+1:ℝ))) *
        (Z^2 * (50*exp (0.05*(k:ℝ)))))) ≤ billC * exp (-0.07*(k:ℝ)) := by
  rw [mul_add,billC,add_mul]
  apply add_le_add
  · rw [← exp_add,← exp_add,exp_le_exp]; linarith [Nat.cast_nonneg (α := ℝ) k]
  · calc
      _ = 112500000 * Z^4 * (exp (-1.65*(k:ℝ)+12) * exp ((k:ℝ)+3) *
            exp (0.53 * (k+1:ℝ)) * exp (0.05*(k:ℝ))) := by ring
      _ ≤ _ := by
        rw [mul_assoc (112500000 * Z^4)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simp only [← exp_add,exp_le_exp]; linarith

lemma bill_band (N k : ℕ) :
    ∑ e ∈ (sqs N).filter (fun e => level e = k), bill (level e) e ≤
      billC * exp (-0.07*(k:ℝ)) := by
  let S := (sqs N).filter (fun e => level e = k)
  by_cases h : S.Nonempty
  · let X := S.max' h
    obtain ⟨_,hx⟩ := mem_filter.mp (show X ∈ S from max'_mem S h)
    have hu := top_level X
    rw [hx] at hu
    have hl : M X ≤ exp ((k:ℝ)+3) :=
      (log_le_iff_le_exp (Mp _)).mp (by linarith [El X])
    have sub : S ⊆ sqs X := by
      intro e he
      obtain ⟨he',_⟩ := mem_filter.mp he
      obtain ⟨h1,h2⟩ := mem_filter.mp he'
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h1).1,le_max' _ _ he⟩,h2⟩
    have hb : ∑ e ∈ S, bill (level e) e = ∑ e ∈ S, bill k e :=
      sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
    rw [hb]
    refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => bill_nn k i)).trans ?_
    unfold bill
    rw [← mul_sum,sum_add_distrib,← mul_sum]
    refine le_trans ?_ (exp_level k)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply add_le_add
    · exact (sum_le_sum_of_subset_of_nonneg (show sqs X ⊆ Icc 1 X from filter_subset ..)
        fun _ _ _ => by positivity).trans ((harmonicM X).trans hl)
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have := Mp X
      have := Mp (cap k)
      refine (rows (cap k) X).trans ?_
      gcongr
      exact cap_M k
  · have := billCp
    change (∑ e ∈ S, bill (level e) e) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty]; positivity

lemma uniformDiscount : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
    (∑ e ∈ sqs N, activity e * discount e / e) ≤ C := by
  let f (k : ℕ) := exp (-0.07*(k:ℝ))
  have hf : Summable f := by
    have hh := summable_geometric_of_lt_one (exp_pos (-0.07)).le
      (exp_lt_one_iff.mpr (by norm_num : (-0.07:ℝ) < 0))
    simp_rw [← exp_nat_mul] at hh
    simpa [f,mul_comm] using hh
  have hp : 0 ≤ ∑' k, f k := tsum_nonneg fun _ => (exp_pos _).le
  have hz := Zpos
  have := billCp
  refine ⟨billC * (∑' k, f k) + exp 5 * (100*Z^2),by positivity,fun N => ?_⟩
  refine (sum_le_sum (s := sqs N) fun e he => cost_bound (mem_filter.mp he).2).trans ?_
  rw [sum_add_distrib,← mul_sum]
  apply add_le_add
  · have h : ∀ e ∈ sqs N, level e ∈ (sqs N).image level := fun _ he => mem_image_of_mem _ he
    rw [← sum_fiberwise_of_maps_to h]
    refine (sum_le_sum fun k _ => bill_band N k).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun _ _ => (exp_pos _).le)) billCp.le
  · exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
      (show sqs N ⊆ Icc 1 N from filter_subset ..) (fun e _ _ => chain_nn e)).trans
        (chain_sum N)) (exp_pos _).le

def burden (s : ℕ) := T s^2 + penalty s + discountedSum s
lemma pen_nn (s) : 0 ≤ penalty s := sum_nonneg fun _ _ => (exp_pos _).le
lemma disc_nn (s) : 0 ≤ discountedSum s := sum_nonneg fun _ _ => by
  unfold activity atten load; positivity
lemma burden_nn (s) : 0 ≤ burden s := add_nonneg (add_nonneg (sq_nonneg _) (pen_nn s)) (disc_nn s)

lemma uniformBurden : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    (∑ s ∈ sqs N, burden s/s) ≤ C*M N := by
  obtain ⟨C,hc,h⟩ := uniformDiscount
  refine ⟨Z^2+(400+C)*exp 5,by positivity,fun N hn => ?_⟩
  have he := exp_le_exp.mpr (Eu hn)
  rw [exp_add,exp_log (Mp N)] at he
  have ht := (sum_le_sum_of_subset_of_nonneg (show sqs N ⊆ Icc 1 N from filter_subset ..)
      (f := fun s => T s ^ 2 / s) fun _ _ _ => by positivity).trans (abelT N)
  have ha := (avg_activity N).trans (mul_le_mul_of_nonneg_left (h N) (exp_pos _).le)
  simp only [burden,add_div,sum_add_distrib]
  linarith only [ht,avgPenalty N,ha,he,mul_le_mul_of_nonneg_left he hc.le]

lemma burden_bounds {s : ℕ} {B : ℝ} (hs : Squarefree s) (hb : burden s ≤ B) :
    T s^2 ≤ B ∧ ∑ d ∈ s.divisors, ratio d ≤ exp ((1+B)^7 * B) := by
  unfold burden at hb
  have h1 := pen_nn s
  have h2 := disc_nn s
  have h3 := sq_nonneg (T s)
  refine ⟨by linarith,(packet_sum hs).trans (exp_le_exp.mpr ((activity_payment s).trans ?_))⟩
  have hp : penalty s ≤ B := by linarith
  have hd : discountedSum s ≤ B := by linarith
  have := h2.trans hd
  gcongr
end
end RatioCount
namespace RatioCount
open Finset Real Erdos456
open scoped Classical
noncomputable section

lemma Tdvd {a b : ℕ} (hab : a ∣ b) (hb : 0 < b) : T a^2 ≤ T b^2 := by
  have ha := Nat.pos_of_dvd_of_pos hab hb
  apply pow_le_pow_left₀ (zero_le_one.trans (oneT ha))
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hi).trans hab,hb.ne'⟩)
    (fun _ _ _ => by positivity)

lemma ratio_nn (d) : 0 ≤ ratio d := by unfold ratio; positivity

lemma duoBound {b : ℕ} (hb : 0 < b) (X : ℕ) :
    ∑ i ∈ Icc 1 X, duo b i ≤ 10000*X*T b^2 := by
  have hp := pair_bound (x := X) (a := 1) (s := 0) (by simp) hb
  simp only [pairs,one_mul,add_zero,zero_mul,tsub_zero,mul_one] at hp
  unfold duo
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ (log X ^ 2) (fun i hi => ?_)).trans (by
    rw [nsmul_eq_mul]; exact hp)
  have h := mem_Icc.mp (mem_filter.mp hi).1
  exact pow_le_pow_left₀ (log_natCast_nonneg i)
    (log_le_log (Nat.cast_pos.mpr h.1) (Nat.cast_le.mpr h.2)) 2

end
end RatioCount

-- 将正交筛分别用于一个和三个被排除的剩余类。
namespace OMALib.Sieve
noncomputable def H1 (p : ℕ) : ℝ := (1+0*(p:ℝ)⁻¹)*(1/(p:ℝ))
noncomputable def G1 (d z : ℕ) :=
  subsetMass (levelFamily (keep d z) z) H1

theorem sieve1 (d x z : ℕ) (A : Finset ℕ) (hz : 2 ≤ z) (hx : A ⊆ range (x+1))
    (ha : ∀ p ∈ keep d z, ∃ B : Finset ℕ, B ⊆ range p ∧ B.card = 1 ∧
      ∀ n ∈ A, n % p ∉ B) :
    (A.card:ℝ)*G1 d z ≤ x+1+(z:ℝ)^6 := by
  let Q := keep d z
  have hQ (p) (hp : p ∈ Q) := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  choose! B hB hb avoid' using ha
  let H := H1
  have sl (p) (hp : p ∈ Q) (a b : ℝ) :
      ∑ r ∈ range p, (if r%p ∈ B p then a else b) = 1*a + ((p:ℝ)-1)*b := by
    have eq : (range p).filter (fun r => r ∈ B p) = B p :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr (hB p hp))
    calc _ = ∑ r ∈ range p, ((if r ∈ B p then a-b else 0)+b) := by
                 refine sum_congr rfl fun r hr => ?_
                 rw [Nat.mod_eq_of_lt (mem_range.mp hr)]
                 split_ifs <;> ring
         _ = _ := by rw [sum_add_distrib,← sum_filter,eq]; simp [hb p hp]; ring
  let scale (p : ℕ) := 1+0*(p:ℝ)⁻¹
  let F (p n : ℕ) := if n%p ∈ B p then H p-scale p else H p
  have hH (p : ℕ) : 0 ≤ H p := by dsimp [H,H1]; positivity
  have hF (p) (hp : p ∈ Q) (n) : |F p n| ≤ p := by
    have h : (2:ℝ) ≤ p := by exact_mod_cast (hQ p hp).two_le
    have h' : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by simpa [hb p hp] using card_le_card (hB p hp))
    have hp0 : (0:ℝ) < p := by linarith
    dsimp only [F,scale,H,H1]
    split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> field_simp <;> nlinarith [sq_nonneg ((p:ℝ)-1),mul_nonneg hp0.le (sq_nonneg ((p:ℝ)-1))]
  have moments (p) (hp : p ∈ Q) :
      (∑ r ∈ range p,F p r) = 0 ∧ (∑ r ∈ range p,F p r * F p r) ≤ p*H p := by
    have hp0 : (0:ℝ) < p := by exact_mod_cast (hQ p hp).pos
    have e : (p:ℝ)*H p = scale p*1 := by dsimp [scale,H,H1]; field_simp
    have le : scale p - H p ≤ 1 := by
      dsimp only [scale,H,H1]; field_simp <;> nlinarith
    constructor
    · dsimp only [F]; rw [sl p hp]; linarith
    · have sq (r) : F p r*F p r = if r%p ∈ B p then (H p-scale p)^2 else (H p)^2 := by
        dsimp only [F]; split_ifs <;> ring
      simp_rw [sq,sl p hp]
      nlinarith only [congrArg (· * H p) e,congrArg (· * scale p) e,
        mul_le_mul_of_nonneg_left le (mul_nonneg hp0.le (hH p))]
  have avoid (n) (hn : n ∈ A) (p) (hp : p ∈ Q) : F p n = H p := if_neg (avoid' p hp n hn)
  let N := x+1
  let D := levelFamily Q z
  let G := ∑ S ∈ D,∏ p ∈ S,H p
  suffices h : (A.card:ℝ)*G ≤ N+(z:ℝ)^6 by simpa only [G,D,H,Q,N,G1,subsetMass,Nat.cast_add,Nat.cast_one] using h
  have hper (p n) : F p n = F p (n%p) := by
    simp only [F,Nat.mod_mod]
  let w (S : Finset ℕ) (n : ℕ) := ∏ p ∈ S,F p n
  let v (S : Finset ℕ) := ∏ p ∈ S,H p
  have hsub (S) (hS : S ∈ D) : S ⊆ Q := levelFamily_subset _ hS
  have hv (S) (_ : S ∈ D) : 0 ≤ v S := prod_nonneg fun p _ => hH p
  have bound (S) (hS : S ∈ D) : (∏ p ∈ S,p) ≤ z := (mem_filter.mp hS).2
  have hG : 1 ≤ G := by simpa only [G,v,prod_empty] using single_le_sum hv (show ∅ ∈ D by simp [D,levelFamily]; omega)
  have habs (S) (hS : S ∈ D) (n) : |w S n| ≤ z := by
    dsimp only [w]; rw [abs_prod]
    exact (prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp => hF p (hsub S hS hp) n)).trans
      (by rw [← Nat.cast_prod]; exact_mod_cast bound S hS)
  have pair (S) (hS : S ∈ D) (T) (hT : T ∈ D) :
      ∑ n ∈ range N,w S n*w T n ≤ N*(if S=T then v S else 0)+(z:ℝ)^4 := by
    let m := ∏ p ∈ S ∪ T,p
    have hu : S ∪ T ⊆ Q := union_subset (hsub S hS) (hsub T hT)
    have hm : 0 < m := prod_pos fun p hp => (hQ p (hu hp)).pos
    have hmle : m ≤ z*z := (prime_product_union_le S T (fun p hp => (hQ p (hsub S hS hp)).pos)).trans
      (Nat.mul_le_mul (bound S hS) (bound T hT))
    have period (U : Finset ℕ) (hU : U ⊆ S ∪ T) (n) : w U n = w U (n%m) :=
      prod_congr rfl fun p hp => by rw [hper p n,hper p (n%m),Nat.mod_mod_of_dvd n (show p ∣ m from dvd_prod_of_mem id (hU hp))]
    have full := orthogonal_pair S T (fun p hp => hQ p (hu hp)) F H hper
      (fun p hp => (moments p (hu hp)).1) (fun p hp => (moments p (hu hp)).2)
    have h := sum_period_le (fun n => w S n*w T n) m N hm (if S=T then v S else 0) ((z:ℝ)^2)
      (fun n => by rw [period S subset_union_left n,period T subset_union_right n])
      (by simpa only [m,Nat.cast_prod] using full)
      (by split_ifs <;> first | exact hv S hS | positivity) (sq_nonneg _)
      (fun n => (le_abs_self _).trans (by rw [abs_mul,sq]; exact mul_le_mul (habs S hS n) (habs T hT n) (abs_nonneg _) (by positivity)))
    refine h.trans (add_le_add_right ?_ _)
    nlinarith only [mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ z*z by exact_mod_cast hmle) (sq_nonneg (z:ℝ))]
  have upper : (A.card:ℝ)*G^2 ≤ ∑ n ∈ range N,(∑ S ∈ D,w S n)^2 := by
    calc _ = ∑ n ∈ A,(∑ S ∈ D,w S n)^2 := by
              rw [← nsmul_eq_mul,← sum_const]
              refine sum_congr rfl fun n hn => congrArg (·^2) (sum_congr rfl fun S hS =>
                prod_congr rfl fun p hp => (avoid n hn p (hsub S hS hp)).symm)
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => sq_nonneg _)
  conv_rhs at upper =>
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    arg 2; ext S; rw [sum_comm]
  have est := upper.trans (sum_le_sum fun S hS => sum_le_sum fun T hT => pair T hT S hS)
  simp_rw [sum_add_distrib,← mul_sum] at est
  simp only [sum_ite_eq',sum_const,nsmul_eq_mul] at est
  have diag : ∑ S ∈ D, (if S ∈ D then v S else 0) = G := sum_congr rfl fun S hS => if_pos hS
  have hc : (D.card:ℝ) ≤ z := by exact_mod_cast card_levelFamily_le hQ z
  have hmain : (A.card:ℝ)*G^2 ≤ N*G + (z:ℝ)^6 := by
    rw [diag] at est
    refine est.trans (add_le_add_right ?_ _)
    calc _ ≤ (z:ℝ)*(z*z^4) := mul_le_mul hc (mul_le_mul_of_nonneg_right hc (by positivity)) (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)
         _ = _ := by ring
  apply le_of_mul_le_mul_right _ (by linarith : 0 < G)
  nlinarith only [hmain,mul_le_mul_of_nonneg_left hG (pow_nonneg (Nat.cast_nonneg (α := ℝ) z) 6)]

noncomputable def H3 (p : ℕ) : ℝ := (1+2*(p:ℝ)⁻¹)*(3/(p:ℝ))
noncomputable def G3 (d z : ℕ) :=
  subsetMass (levelFamily (keep d z) z) H3

theorem sieve3 (d x z : ℕ) (A : Finset ℕ) (hz : 2 ≤ z) (hx : A ⊆ range (x+1))
    (ha : ∀ p ∈ keep d z, ∃ B : Finset ℕ, B ⊆ range p ∧ B.card = 3 ∧
      ∀ n ∈ A, n % p ∉ B) :
    (A.card:ℝ)*G3 d z ≤ x+1+(z:ℝ)^6 := by
  let Q := keep d z
  have hQ (p) (hp : p ∈ Q) := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  choose! B hB hb avoid' using ha
  let H := H3
  have sl (p) (hp : p ∈ Q) (a b : ℝ) :
      ∑ r ∈ range p, (if r%p ∈ B p then a else b) = 3*a + ((p:ℝ)-3)*b := by
    have eq : (range p).filter (fun r => r ∈ B p) = B p :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr (hB p hp))
    calc _ = ∑ r ∈ range p, ((if r ∈ B p then a-b else 0)+b) := by
                 refine sum_congr rfl fun r hr => ?_
                 rw [Nat.mod_eq_of_lt (mem_range.mp hr)]
                 split_ifs <;> ring
         _ = _ := by rw [sum_add_distrib,← sum_filter,eq]; simp [hb p hp]; ring
  let scale (p : ℕ) := 1+2*(p:ℝ)⁻¹
  let F (p n : ℕ) := if n%p ∈ B p then H p-scale p else H p
  have hH (p : ℕ) : 0 ≤ H p := by dsimp [H,H3]; positivity
  have hF (p) (hp : p ∈ Q) (n) : |F p n| ≤ p := by
    have h : (2:ℝ) ≤ p := by exact_mod_cast (hQ p hp).two_le
    have h' : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by simpa [hb p hp] using card_le_card (hB p hp))
    have hp0 : (0:ℝ) < p := by linarith
    dsimp only [F,scale,H,H3]
    split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> field_simp <;> nlinarith [sq_nonneg ((p:ℝ)-3),mul_nonneg hp0.le (sq_nonneg ((p:ℝ)-3))]
  have moments (p) (hp : p ∈ Q) :
      (∑ r ∈ range p,F p r) = 0 ∧ (∑ r ∈ range p,F p r * F p r) ≤ p*H p := by
    have hp0 : (0:ℝ) < p := by exact_mod_cast (hQ p hp).pos
    have e : (p:ℝ)*H p = scale p*3 := by dsimp [scale,H,H3]; field_simp
    have le : scale p - H p ≤ 1 := by
      dsimp only [scale,H,H3]; field_simp <;> nlinarith
    constructor
    · dsimp only [F]; rw [sl p hp]; linarith
    · have sq (r) : F p r*F p r = if r%p ∈ B p then (H p-scale p)^2 else (H p)^2 := by
        dsimp only [F]; split_ifs <;> ring
      simp_rw [sq,sl p hp]
      nlinarith only [congrArg (· * H p) e,congrArg (· * scale p) e,
        mul_le_mul_of_nonneg_left le (mul_nonneg hp0.le (hH p))]
  have avoid (n) (hn : n ∈ A) (p) (hp : p ∈ Q) : F p n = H p := if_neg (avoid' p hp n hn)
  let N := x+1
  let D := levelFamily Q z
  let G := ∑ S ∈ D,∏ p ∈ S,H p
  suffices h : (A.card:ℝ)*G ≤ N+(z:ℝ)^6 by simpa only [G,D,H,Q,N,G3,subsetMass,Nat.cast_add,Nat.cast_one] using h
  have hper (p n) : F p n = F p (n%p) := by
    simp only [F,Nat.mod_mod]
  let w (S : Finset ℕ) (n : ℕ) := ∏ p ∈ S,F p n
  let v (S : Finset ℕ) := ∏ p ∈ S,H p
  have hsub (S) (hS : S ∈ D) : S ⊆ Q := levelFamily_subset _ hS
  have hv (S) (_ : S ∈ D) : 0 ≤ v S := prod_nonneg fun p _ => hH p
  have bound (S) (hS : S ∈ D) : (∏ p ∈ S,p) ≤ z := (mem_filter.mp hS).2
  have hG : 1 ≤ G := by simpa only [G,v,prod_empty] using single_le_sum hv (show ∅ ∈ D by simp [D,levelFamily]; omega)
  have habs (S) (hS : S ∈ D) (n) : |w S n| ≤ z := by
    dsimp only [w]; rw [abs_prod]
    exact (prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp => hF p (hsub S hS hp) n)).trans
      (by rw [← Nat.cast_prod]; exact_mod_cast bound S hS)
  have pair (S) (hS : S ∈ D) (T) (hT : T ∈ D) :
      ∑ n ∈ range N,w S n*w T n ≤ N*(if S=T then v S else 0)+(z:ℝ)^4 := by
    let m := ∏ p ∈ S ∪ T,p
    have hu : S ∪ T ⊆ Q := union_subset (hsub S hS) (hsub T hT)
    have hm : 0 < m := prod_pos fun p hp => (hQ p (hu hp)).pos
    have hmle : m ≤ z*z := (prime_product_union_le S T (fun p hp => (hQ p (hsub S hS hp)).pos)).trans
      (Nat.mul_le_mul (bound S hS) (bound T hT))
    have period (U : Finset ℕ) (hU : U ⊆ S ∪ T) (n) : w U n = w U (n%m) :=
      prod_congr rfl fun p hp => by rw [hper p n,hper p (n%m),Nat.mod_mod_of_dvd n (show p ∣ m from dvd_prod_of_mem id (hU hp))]
    have full := orthogonal_pair S T (fun p hp => hQ p (hu hp)) F H hper
      (fun p hp => (moments p (hu hp)).1) (fun p hp => (moments p (hu hp)).2)
    have h := sum_period_le (fun n => w S n*w T n) m N hm (if S=T then v S else 0) ((z:ℝ)^2)
      (fun n => by rw [period S subset_union_left n,period T subset_union_right n])
      (by simpa only [m,Nat.cast_prod] using full)
      (by split_ifs <;> first | exact hv S hS | positivity) (sq_nonneg _)
      (fun n => (le_abs_self _).trans (by rw [abs_mul,sq]; exact mul_le_mul (habs S hS n) (habs T hT n) (abs_nonneg _) (by positivity)))
    refine h.trans (add_le_add_right ?_ _)
    nlinarith only [mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ z*z by exact_mod_cast hmle) (sq_nonneg (z:ℝ))]
  have upper : (A.card:ℝ)*G^2 ≤ ∑ n ∈ range N,(∑ S ∈ D,w S n)^2 := by
    calc _ = ∑ n ∈ A,(∑ S ∈ D,w S n)^2 := by
              rw [← nsmul_eq_mul,← sum_const]
              refine sum_congr rfl fun n hn => congrArg (·^2) (sum_congr rfl fun S hS =>
                prod_congr rfl fun p hp => (avoid n hn p (hsub S hS hp)).symm)
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => sq_nonneg _)
  conv_rhs at upper =>
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    arg 2; ext S; rw [sum_comm]
  have est := upper.trans (sum_le_sum fun S hS => sum_le_sum fun T hT => pair T hT S hS)
  simp_rw [sum_add_distrib,← mul_sum] at est
  simp only [sum_ite_eq',sum_const,nsmul_eq_mul] at est
  have diag : ∑ S ∈ D, (if S ∈ D then v S else 0) = G := sum_congr rfl fun S hS => if_pos hS
  have hc : (D.card:ℝ) ≤ z := by exact_mod_cast card_levelFamily_le hQ z
  have hmain : (A.card:ℝ)*G^2 ≤ N*G + (z:ℝ)^6 := by
    rw [diag] at est
    refine est.trans (add_le_add_right ?_ _)
    calc _ ≤ (z:ℝ)*(z*z^4) := mul_le_mul hc (mul_le_mul_of_nonneg_right hc (by positivity)) (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)
         _ = _ := by ring
  apply le_of_mul_le_mul_right _ (by linarith : 0 < G)
  nlinarith only [hmain,mul_le_mul_of_nonneg_left hG (pow_nonneg (Nat.cast_nonneg (α := ℝ) z) 6)]

end OMALib.Sieve
namespace RatioCount
open OMALib.Sieve Finset Real Filter Erdos456
open scoped Classical Topology
noncomputable section

-- 把三个素因子集合按并集分组，给出三维筛所需的三次对数下界。
set_option maxHeartbeats 1600000 in
lemma mass_join {Q : Finset ℕ} (hq : ∀ p ∈ Q, Nat.Prime p) (x y : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) :
    subsetMass (levelFamily Q x) f * subsetMass (levelFamily Q y) g ≤
    subsetMass (levelFamily Q (x*y)) (fun p => f p+g p+f p*g p) := by
  rw [mass_rectangle,mass_union Q (levelFamily Q (x*y)) (filter_subset ..) f g]
  apply sum_le_sum_of_subset_of_nonneg _ (fun st _ _ => mul_nonneg
    (prod_nonneg fun _ _ => hf _) (prod_nonneg fun _ _ => hg _))
  rintro ⟨S,T⟩ hst
  obtain ⟨hs,ht⟩ := mem_product.mp hst
  have hS := levelFamily_subset S hs
  have hT := levelFamily_subset T ht
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hS,mem_powerset.mpr hT⟩,
    mem_filter.mpr ⟨mem_powerset.mpr (union_subset hS hT),
      (prime_product_union_le S T (fun p hp => (hq p (hS hp)).pos)).trans
        (Nat.mul_le_mul (mem_filter.mp hs).2 (mem_filter.mp ht).2)⟩⟩

set_option maxHeartbeats 1600000 in
lemma norm3 (d Y : ℕ) (hd : 0 < d) :
    log Y ^ 3 ≤ 8 * G3 d (Y^3) * T d ^ 3 := by
  let Q := keep d (Y^3)
  let f (p : ℕ) := (p:ℝ)⁻¹
  have hq (p) (hp : p ∈ Q) := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hf (p) : 0 ≤ f p := by dsimp [f]; positivity
  have hv : log Y ≤ 2*subsetMass (levelFamily Q Y) f*T d :=
    log_le_squarefree d Y hd.ne' (Nat.primesLE (Y^3)) (Nat.primesLE_mono (Nat.le_self_pow (by decide) _))
  have hm : 0 ≤ subsetMass (levelFamily Q Y) f :=
    sum_nonneg fun _ _ => prod_nonneg fun _ _ => hf _
  have hb : subsetMass (levelFamily Q Y) f ^ 3 ≤ G3 d (Y^3) := by
    rw [pow_succ,sq]
    refine (mul_le_mul_of_nonneg_right (mass_join hq Y Y f f hf hf) hm).trans ?_
    refine (mass_join hq (Y*Y) Y _ f (fun p => by dsimp [f]; positivity) hf).trans ?_
    unfold G3
    rw [show Y*Y*Y=Y^3 by ring]
    refine sum_le_sum fun S hS => prod_le_prod (fun p _ => by dsimp [f]; positivity) ?_
    intro p hp
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast (hq p (levelFamily_subset S hS hp)).one_le
    have hx := inv_le_one_of_one_le₀ hp'
    dsimp only [H3,f]
    rw [div_eq_mul_inv]
    nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg (p:ℝ)⁻¹),sq_nonneg (p:ℝ)⁻¹]
  have ht := weight_nonneg d
  nlinarith only [pow_le_pow_left₀ (log_natCast_nonneg _) hv 3,
    mul_le_mul_of_nonneg_right hb (pow_nonneg ht 3)]

lemma norm1 (d Y : ℕ) (hd : 0 < d) :
    log Y ^ 1 ≤ 2 * G1 d (Y^1) * T d ^ 1 := by
  simpa [G1,show H1 = fun p : ℕ => (p:ℝ)⁻¹ by funext p; simp [H1,one_div],keep,one_div] using
    log_le_squarefree d Y hd.ne' (Nat.primesLE Y) (Subset.rfl)

set_option maxHeartbeats 1600000 in
lemma avoidRoot {a p n : ℕ} [Fact p.Prime] (hp : Nat.Prime p) (ha : (a : ZMod p) ≠ 0)
    (hn : p < n) (hq : (a*n+1).Prime) :
    n % p ≠ (-(1:ZMod p) / a).val := by
  intro he
  rw [← ZMod.val_natCast,(ZMod.val_injective p).eq_iff] at he
  have hdiv : p ∣ a*n+1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,he,Nat.cast_one]
    field_simp; ring
  have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdiv
  have := Nat.le_mul_of_pos_left n (show 0 < a by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ha)
  omega

def tri (a b x : ℕ) := (Icc 1 x).filter fun n => n.Prime ∧ (a*n+1).Prime ∧ (b*n+1).Prime
def singleP (a x : ℕ) := (Icc 1 x).filter fun n => (a*n+1).Prime

set_option maxHeartbeats 1600000 in
lemma threeRoots {a b p : ℕ} (h : b < a) (hp : p.Prime)
    (hnd : ¬ p ∣ a*b*(a-b)) :
    ∃ B : Finset ℕ, B ⊆ range p ∧ B.card = 3 ∧
    ∀ n, p < n → n.Prime → (a*n+1).Prime → (b*n+1).Prime → n % p ∉ B := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h.le] at hnd
  simp only [mul_eq_zero,not_or] at hnd
  obtain ⟨⟨ha,hb⟩,hd⟩ := hnd
  let u := -(1:ZMod p) / a
  let v := -(1:ZMod p) / b
  have ne : u.val ≠ v.val := by
    rw [ne_eq,(ZMod.val_injective p).eq_iff]
    intro he
    apply hd
    dsimp [u,v] at he
    field_simp at he
    linear_combination he
  have hu : u.val ≠ 0 := by simp [u,ha]
  have hv : v.val ≠ 0 := by simp [v,hb]
  refine ⟨{u.val,v.val,0}, by simp [insert_subset_iff,ZMod.val_lt,hp.pos], by simp [ne,hu,hv], ?_⟩
  intro n hn h0 h1 h2 hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with he|he|he
  · exact avoidRoot hp ha hn h1 he
  · exact avoidRoot hp hb hn h2 he
  · exact hn.ne ((Nat.prime_dvd_prime_iff_eq hp h0).mp (Nat.dvd_of_mod_eq_zero he))
set_option maxHeartbeats 1600000 in
lemma single_bound {a x : ℕ} (ha : 0 < a) :
    ((singleP a x).card:ℝ) * log x ^ 1 ≤
    2000000 * x * T (a) ^ 1 := by
  let d := a
  have hd : 0 < d := ha
  have ht : 1 ≤ T d ^ 1 := one_le_pow₀ (oneT hd)
  change _ ≤ 2000000 * x * T d ^ 1
  have base : ((singleP a x).card:ℝ) ≤ x := by
    exact_mod_cast (card_le_card (filter_subset _ (Icc 1 x))).trans (by simp)
  by_cases small : x < 2^6
  · have hl : log x ≤ 6 := by
      by_cases hz : x = 0
      · simp [hz]
      have h := log_le_log (by positivity : (0:ℝ) < x)
        (by exact_mod_cast small.le : (x:ℝ) ≤ 2^6)
      rw [log_pow] at h
      push_cast at h
      linarith [log_two_lt_d9]
    exact (mul_le_mul base (by exact (pow_le_pow_left₀ (log_natCast_nonneg x) hl 1).trans (by norm_num) : log x ^ 1 ≤ 2000000)
      (pow_nonneg (log_natCast_nonneg _) _) (by positivity)).trans (by nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) x)])
  have hx := le_of_not_gt small
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (by omega : 1 ≤ x) (by decide : 1 < (2:ℕ)^6)
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun e => by subst k; simp at hk'; omega
  let Y := 2^k
  have hy : 2 ≤ Y := Nat.le_self_pow hk0.ne' 2
  have hyx : Y^6 ≤ x := by simpa only [Y,← pow_mul,mul_comm] using hk
  have hxy : x ≤ Y^12 := by
    apply hk'.le.trans
    rw [← pow_mul,show Y = 2^k from rfl,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : log x ^ 1 ≤ 12 * log Y ^ 1 := by
    have h := log_le_log (by positivity : (0:ℝ) < x) (by exact_mod_cast hxy : (x:ℝ) ≤ Y^12)
    rw [log_pow] at h
    push_cast at h
    nlinarith [pow_le_pow_left₀ (log_natCast_nonneg x) h 1]
  let A := (singleP a x).filter (Y^1 < ·)
  have hs : (A.card:ℝ)*G1 d (Y^1) ≤ 3*x := by
    have hs := sieve1 d x (Y^1) A (hy.trans (Nat.le_self_pow (by decide) _))
      (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp
        (mem_filter.mp hn).1).1).2)) (by
          intro p hp
          obtain ⟨hpy,hp'⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
          have hnd : ¬ p ∣ a := (mem_filter.mp hp).2
          haveI : Fact p.Prime := ⟨hp'⟩
          rw [← ZMod.natCast_eq_zero_iff] at hnd
          refine ⟨{(-(1:ZMod p) / a).val},by simp [ZMod.val_lt],by simp,fun n hn => ?_⟩
          obtain ⟨⟨_,h1⟩,h3⟩ := And.imp_left mem_filter.mp (mem_filter.mp hn)
          exact fun he => avoidRoot hp' hnd (hpy.trans_lt h3) h1 (mem_singleton.mp he))
    rw [Nat.cast_pow, ← pow_mul (Y:ℝ)] at hs
    have he : (Y:ℝ)^6 ≤ x := by exact_mod_cast hyx
    have : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
    norm_num at hs ⊢
    linarith
  have hc : ((singleP a x).card:ℝ) ≤ A.card + (Y:ℝ)^1 := by
    have hsub : singleP a x ⊆ A ∪ Icc 1 (Y^1) := by
      intro n hn
      by_cases hn' : Y^1 < n
      · exact mem_union_left _ (mem_filter.mpr ⟨hn,hn'⟩)
      · exact mem_union_right _ (mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,le_of_not_gt hn'⟩)
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans (by simp))
  have hy4 : (Y:ℝ)^2 ≤ x := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < Y) (by decide : 2 ≤ 6)).trans hyx
  have hylog : log Y ≤ (Y:ℝ) := log_le_self (by positivity)
  have hsmall : (Y:ℝ)^1 * log Y ^ 1 ≤ x :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg Y) hylog 1)
      (by positivity : (0:ℝ) ≤ (Y:ℝ)^1)).trans (by nlinarith)
  have hbig := mul_le_mul_of_nonneg_left (norm1 d Y hd) (Nat.cast_nonneg (α := ℝ) A.card)
  nlinarith only [mul_le_mul hc hl (pow_nonneg (log_natCast_nonneg _) _) (by positivity),hbig,hsmall,
    mul_le_mul_of_nonneg_right hs (pow_nonneg (weight_nonneg d) 1),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) x),Nat.cast_nonneg (α := ℝ) x]
set_option maxHeartbeats 1600000 in
lemma tri_bound {a b x : ℕ} (ha : b < a) (hb : 0 < b) :
    ((tri a b x).card:ℝ) * log x ^ 3 ≤
    2000000 * x * T (a*b*(a-b)) ^ 3 := by
  let d := a*b*(a-b)
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (by omega) hb) (Nat.sub_pos_of_lt ha)
  have ht : 1 ≤ T d ^ 3 := one_le_pow₀ (oneT hd)
  change _ ≤ 2000000 * x * T d ^ 3
  have base : ((tri a b x).card:ℝ) ≤ x := by
    exact_mod_cast (card_le_card (filter_subset _ (Icc 1 x))).trans (by simp)
  by_cases small : x < 2^18
  · have hl : log x ≤ 18 := by
      by_cases hz : x = 0
      · simp [hz]
      have h := log_le_log (by positivity : (0:ℝ) < x)
        (by exact_mod_cast small.le : (x:ℝ) ≤ 2^18)
      rw [log_pow] at h
      push_cast at h
      linarith [log_two_lt_d9]
    exact (mul_le_mul base (by exact (pow_le_pow_left₀ (log_natCast_nonneg x) hl 3).trans (by norm_num) : log x ^ 3 ≤ 2000000)
      (pow_nonneg (log_natCast_nonneg _) _) (by positivity)).trans (by nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) x)])
  have hx := le_of_not_gt small
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (by omega : 1 ≤ x) (by decide : 1 < (2:ℕ)^18)
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun e => by subst k; simp at hk'; omega
  let Y := 2^k
  have hy : 2 ≤ Y := Nat.le_self_pow hk0.ne' 2
  have hyx : Y^18 ≤ x := by simpa only [Y,← pow_mul,mul_comm] using hk
  have hxy : x ≤ Y^36 := by
    apply hk'.le.trans
    rw [← pow_mul,show Y = 2^k from rfl,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : log x ^ 3 ≤ 46656 * log Y ^ 3 := by
    have h := log_le_log (by positivity : (0:ℝ) < x) (by exact_mod_cast hxy : (x:ℝ) ≤ Y^36)
    rw [log_pow] at h
    push_cast at h
    nlinarith [pow_le_pow_left₀ (log_natCast_nonneg x) h 3]
  let A := (tri a b x).filter (Y^3 < ·)
  have hs : (A.card:ℝ)*G3 d (Y^3) ≤ 3*x := by
    have hs := sieve3 d x (Y^3) A (hy.trans (Nat.le_self_pow (by decide) _))
      (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp
        (mem_filter.mp hn).1).1).2)) (by
          intro p hp
          obtain ⟨hpy,hp'⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
          have hnd : ¬ p ∣ a*b*(a-b) := (mem_filter.mp hp).2
          obtain ⟨B,hB,hb',havoid⟩ := threeRoots ha hp' hnd
          refine ⟨B,hB,hb',fun n hn => ?_⟩
          obtain ⟨⟨_,h0,h1,h2⟩,h3⟩ := And.imp_left mem_filter.mp (mem_filter.mp hn)
          exact havoid n (hpy.trans_lt h3) h0 h1 h2)
    rw [Nat.cast_pow, ← pow_mul (Y:ℝ)] at hs
    have he : (Y:ℝ)^18 ≤ x := by exact_mod_cast hyx
    have : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
    norm_num at hs ⊢
    linarith
  have hc : ((tri a b x).card:ℝ) ≤ A.card + (Y:ℝ)^3 := by
    have hsub : tri a b x ⊆ A ∪ Icc 1 (Y^3) := by
      intro n hn
      by_cases hn' : Y^3 < n
      · exact mem_union_left _ (mem_filter.mpr ⟨hn,hn'⟩)
      · exact mem_union_right _ (mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,le_of_not_gt hn'⟩)
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans (by simp))
  have hy4 : (Y:ℝ)^6 ≤ x := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < Y) (by decide : 6 ≤ 18)).trans hyx
  have hylog : log Y ≤ (Y:ℝ) := log_le_self (by positivity)
  have hsmall : (Y:ℝ)^3 * log Y ^ 3 ≤ x :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg Y) hylog 3)
      (by positivity : (0:ℝ) ≤ (Y:ℝ)^3)).trans (by nlinarith)
  have hbig := mul_le_mul_of_nonneg_left (norm3 d Y hd) (Nat.cast_nonneg (α := ℝ) A.card)
  nlinarith only [mul_le_mul hc hl (pow_nonneg (log_natCast_nonneg _) _) (by positivity),hbig,hsmall,
    mul_le_mul_of_nonneg_right hs (pow_nonneg (weight_nonneg d) 3),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) x),Nat.cast_nonneg (α := ℝ) x]

-- 用素因子倒数平方根之和控制筛权的三次方。大于 h 的素因子只贡献有界因子。
def halfW (p : ℕ) := 1 / (p:ℝ)^((1:ℝ)/2)
def V (s : ℕ) := ∑ p ∈ s.primeFactors, halfW p
lemma half_nn (p) : 0 ≤ halfW p := by unfold halfW; positivity
lemma Vnn (n) : 0 ≤ V n := sum_nonneg fun _ _ => half_nn _

set_option maxHeartbeats 1600000 in
lemma Vsum (N : ℕ) : ∑ i ∈ Icc 1 N, V i ≤ Z * N := by
  have ht (n : ℕ) : V n ≤ ∑ d ∈ n.divisors, halfW d :=
    sum_le_sum_of_subset_of_nonneg (fun _ h => Nat.mem_divisors.mpr
      ⟨Nat.dvd_of_mem_primeFactors h,(Nat.mem_primeFactors.mp h).2.2⟩) (fun _ _ _ => half_nn _)
  refine (sum_le_sum (fun i _ => ht i)).trans ?_
  rw [div_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Zbound (Icc 1 N)) (Nat.cast_nonneg N))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hi0 : (0:ℝ) < i := Nat.cast_pos.mpr (mem_Icc.mp hi).1
  refine (mul_le_mul_of_nonneg_right (Nat.cast_div_le (α := ℝ)) (half_nn _)).trans ?_
  rw [halfW,show (3:ℝ)/2=1+1/2 by norm_num,rpow_add hi0,rpow_one]
  exact le_of_eq (by ring)

set_option maxHeartbeats 1600000 in
lemma Texp {n : ℕ} (hn : 0 < n) :
    T n ≤ 2 * exp (∑ p ∈ n.primeFactors, 1/(p:ℝ)) := by
  let F := fun x : ℕ × Finset ℕ => x.1^2 * x.2.prod id
  have h : n.divisors ⊆ (Ioc 0 n ×ˢ n.primeFactors.powerset).image F := by
    intro i hi
    obtain ⟨a,b,he,hs⟩ := Nat.sq_mul_squarefree i
    have hd := Nat.dvd_of_mem_divisors hi
    have h0 := Nat.pos_of_mem_divisors hi
    have ha : a ∣ n := (dvd_of_mul_left_eq _ he).trans hd
    have hb : 0 < b := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at he; omega
    have hbn : b ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) b).trans
      (Nat.le_of_dvd hn ((dvd_of_mul_right_eq _ he).trans hd))
    refine mem_image.mpr ⟨(b,a.primeFactors),mem_product.mpr ⟨mem_Ioc.mpr ⟨hb,hbn⟩,
      mem_powerset.mpr (Nat.primeFactors_mono ha hn.ne')⟩,?_⟩
    simpa [F,id,Nat.prod_primeFactors_of_squarefree hs] using he
  refine (sum_le_sum_of_subset_of_nonneg h (f := fun i : ℕ => 1/(i:ℝ)) fun _ _ _ => by positivity).trans ?_
  refine (sum_image_le_of_nonneg fun _ _ => by positivity).trans ?_
  have he : epsProd n.primeFactors ≤ exp (∑ p ∈ n.primeFactors,1/(p:ℝ)) :=
    Real.prod_one_add_le_exp_sum _ fun _ => by positivity
  refine le_trans ?_ (mul_le_mul (reciprocal_square_sum n) he (eps_pos _).le (by norm_num))
  rw [eps_expand,sum_mul]
  exact le_of_eq (by simp [F,sum_product,mul_sum,one_div,mul_comm])

def VC := 3*exp 15*7^3
lemma vcp : 0 < VC := by unfold VC; positivity

set_option maxHeartbeats 1600000 in
lemma exp_step (p : ℕ) (hp : p.Prime) :
    exp (3 * E p) * (3/p) ≤ VC * halfW p := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0:ℝ) < p := zero_lt_one.trans_le hp1
  have h : M p ≤ 7*(p:ℝ)^((1:ℝ)/6) := by
    unfold M
    linarith [log_le_rpow_div hp0.le (by norm_num : (0:ℝ) < 1/6),
      one_le_rpow hp1 (by norm_num : (0:ℝ) ≤ 1/6)]
  have he : exp (3*E p) ≤ exp 15 * (7*(p:ℝ)^((1:ℝ)/6))^3 := by
    refine (exp_le_exp.mpr (show 3*E p ≤ 15+3*log (M p) by linarith [Eu hp.two_le])).trans ?_
    rw [exp_add,show (3:ℝ) = ↑(3:ℕ) by norm_num,exp_nat_mul,exp_log (Mp p)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Mp _).le h 3) (exp_pos _).le
  refine (mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 3/p)).trans ?_
  rw [mul_pow, ← rpow_mul_natCast hp0.le,show (1:ℝ)/6*↑(3:ℕ)=1/2 by norm_num,VC,halfW]
  have hh : (p:ℝ)^((1:ℝ)/2) * (p:ℝ)^((1:ℝ)/2) = p := by
    rw [← rpow_add hp0,show (1:ℝ)/2+1/2=1 by norm_num,rpow_one]
  apply le_of_eq
  field_simp
  nlinarith only [hh]

set_option maxHeartbeats 1600000 in
lemma exp_V (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    exp (3 * ∑ p ∈ S, 1/(p:ℝ)) ≤ 1 + VC * ∑ p ∈ S, halfW p := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hl ih =>
    have hp := hs p (mem_insert_self ..)
    have hpS : p ∉ S := fun h => (hl p h).false
    have hsub : insert p S ⊆ Nat.primesLE p := by
      intro i hi
      refine Nat.mem_primesLE.mpr ⟨?_,hs i hi⟩
      rcases mem_insert.mp hi with rfl|hi
      · exact le_rfl
      exact (hl i hi).le
    let u := 3 * ∑ i ∈ insert p S, 1/(i:ℝ)
    have hu : u ≤ 3 * E p := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
    have ha := (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu)
      (show (0:ℝ) ≤ 3/p by positivity)).trans (exp_step p hp)
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-(3/(p:ℝ)))) (exp_pos u).le
    rw [← exp_add,show u + -(3/(p:ℝ)) = 3*∑ i ∈ S, 1/(i:ℝ) by
      unfold u; rw [sum_insert hpS]; ring] at hh
    rw [sum_insert hpS (f := halfW)]
    change exp u ≤ _
    linarith only [hh,ha,ih (fun i hi => hs i (mem_insert_of_mem hi))]

def Vc := (2*exp 1)^3 * (1+VC)
lemma Vcp : 0 < Vc := by have := vcp; unfold Vc; positivity

set_option maxHeartbeats 1600000 in
lemma T_cube {n h : ℕ} (hn : 0 < n) (hh : 1 < h) (hl : log n ≤ h * log h) :
    T n ^ 3 ≤ Vc * (1 + ∑ p ∈ n.primeFactors.filter (· ≤ h), halfW p) := by
  let S := n.primeFactors.filter (· ≤ h)
  let R := n.primeFactors.filter (fun p => ¬p ≤ h)
  have h0 : (0:ℝ) < h := by positivity
  have hlog : 0 < log h := log_pos (by exact_mod_cast hh)
  have hsum : ∑ p ∈ R, log p ≤ log n := by
    have eq := log_prod (s := R) (f := fun p : ℕ => (p:ℝ))
      (fun p hp => (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero))
    rw [← eq, ← Nat.cast_prod]
    have hp0 : 0 < ∏ p ∈ R, p := prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
    exact log_le_log (Nat.cast_pos.mpr hp0) (Nat.cast_le.mpr (Nat.le_of_dvd hn
      ((prod_dvd_prod_of_subset _ _ _ (show R ⊆ n.primeFactors from filter_subset ..)).trans
        (Nat.prod_primeFactors_dvd n))))
  have hr : ∑ p ∈ R, 1/(p:ℝ) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (mul_pos h0 hlog)
    rw [mul_sum,mul_one]
    refine le_trans (sum_le_sum ?_) (hsum.trans hl)
    intro p hp
    have hle : (h:ℝ) ≤ p := Nat.cast_le.mpr (le_of_not_ge (mem_filter.mp hp).2)
    have hp0 := h0.trans_le hle
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hp0,mul_comm (log _)]
    exact mul_le_mul hle (log_le_log h0 hle) hlog.le hp0.le
  have hh' : T n ≤ 2*exp 1 * exp (∑ p ∈ S, 1/(p:ℝ)) := by
    refine (Texp hn).trans ?_
    rw [mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    rw [← sum_filter_add_sum_filter_not n.primeFactors (· ≤ h),add_comm]
    exact add_le_add_left hr _
  refine (pow_le_pow_left₀ (weight_nonneg n) hh' 3).trans ?_
  rw [mul_pow,← exp_nat_mul, Vc, mul_assoc]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (exp_V S (fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).trans ?_
  have hv : 0 ≤ ∑ p ∈ S, halfW p := sum_nonneg fun _ _ => half_nn _
  change _ ≤ (1+VC) * (1+∑ p ∈ S, halfW p)
  nlinarith only [hv,vcp]

-- 对于不整除 s 的素数 p，条件 p ∣ a*s-c 只选出 a 的一个剩余类。
set_option maxHeartbeats 1600000 in
lemma residue_count {h p s c : ℕ} (hp : p.Prime) (hle : p ≤ h) (hnd : ¬p ∣ s)
    (U : Finset ℕ) (hu : ∀ a ∈ U, a ≤ 2*h ∧ c ≤ a*s ∧ p ∣ a*s-c) :
    (U.card:ℝ) ≤ 3*h/(p:ℝ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h0 := hp.pos
  have hn : (s:ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have he (a) (ha : a ∈ U) : (a:ZMod p)*s = c := by
    obtain ⟨_,hl,hd⟩ := hu a ha
    rwa [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hl,Nat.cast_mul,sub_eq_zero] at hd
  have hi : Set.InjOn (fun a => a/p) U := by
    intro a ha b hb hab
    have e := (ZMod.natCast_eq_natCast_iff' a b p).mp (mul_right_cancel₀ hn
      ((he a ha).trans (he b hb).symm))
    change a/p = b/p at hab
    rw [← Nat.div_add_mod a p,hab,e,Nat.div_add_mod]
  have hsub : U.image (· / p) ⊆ range (2*h/p+1) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hu a ha).1))
  have hc := card_le_card hsub
  rw [card_image_of_injOn hi,card_range] at hc
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right p hc).trans (by rw [add_mul,one_mul]; have := Nat.div_mul_le_self (2*h) p; omega : (2*h/p+1)*p ≤ 3*h)

def shiftSet (h s c a : ℕ) :=
  (Nat.primesLE h).filter fun p => ¬ p ∣ s ∧ c ≤ a*s ∧ p ∣ a*s-c

set_option maxHeartbeats 1600000 in
lemma shift_sum (h s c : ℕ) (A : Finset ℕ) (ha : A ⊆ Icc 1 (2*h)) :
    ∑ a ∈ A, ∑ p ∈ shiftSet h s c a, halfW p ≤ 3*h*Z := by
  unfold shiftSet
  simp only [sum_filter]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Zbound (Nat.primesLE h)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
  by_cases hnd : p ∣ s
  · simp [hnd]; positivity
  simp only [hnd,not_false_eq_true,true_and,← sum_filter,sum_const,nsmul_eq_mul]
  have hh := residue_count (s := s) (c := c) hpr hle hnd
    (A.filter fun a => c ≤ a*s ∧ p ∣ a*s-c)
    (fun a h => ⟨(mem_Icc.mp (ha (mem_filter.mp h).1)).2,(mem_filter.mp h).2⟩)
  refine (mul_le_mul_of_nonneg_right hh (half_nn _)).trans ?_
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hpr.pos
  rw [halfW,show (3:ℝ)/2=1+1/2 by norm_num,rpow_add hp0,rpow_one]
  exact le_of_eq (by ring)

def disc (s c a : ℕ) := a*s*c*(a*s-c)

set_option maxHeartbeats 1600000 in
lemma v_disc {a s t b h : ℕ} (hs : 0 < s) (hb : 0 < b) (ht : t ∣ s)
    (ha : 0 < a) (hl : t*b < a*s) :
    (∑ p ∈ (disc s (t*b) a).primeFactors.filter (· ≤ h), halfW p) ≤
      V a + V s + V b + ∑ p ∈ shiftSet h s (t*b) a, halfW p := by
  have hu : (disc s (t*b) a).primeFactors.filter (· ≤ h) ⊆
      a.primeFactors ∪ s.primeFactors ∪ b.primeFactors ∪ shiftSet h s (t*b) a := by
    intro p hp
    obtain ⟨hp,hph⟩ := mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases hd : p ∣ s
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (hpr.mem_primeFactors hd hs.ne')))
    have h := Nat.dvd_of_mem_primeFactors hp
    simp only [disc,hpr.dvd_mul] at h
    rcases h with ((hd'|hd')|(hd'|hd'))|hd'
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (hpr.mem_primeFactors hd' ha.ne')))
    · contradiction
    · exact (hd (hd'.trans ht)).elim
    · exact mem_union_left _ (mem_union_right _ (hpr.mem_primeFactors hd' hb.ne'))
    · exact mem_union_right _ (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hph,hpr⟩,hd,hl.le,hd'⟩)
  have hU (A B : Finset ℕ) : ∑ p ∈ A ∪ B, halfW p ≤ (∑ p ∈ A, halfW p) + ∑ p ∈ B, halfW p :=
    (le_add_of_nonneg_right (sum_nonneg (s := A ∩ B) (fun i _ => half_nn i))).trans_eq sum_union_inter
  exact (sum_le_sum_of_subset_of_nonneg hu fun i _ _ => half_nn i).trans
    ((hU _ _).trans (add_le_add_left ((hU _ _).trans (add_le_add_left (hU _ _) _)) _))

def DC (R : ℝ) := Vc * (2*(1+R)+5*Z+2)
lemma dc_pos {R : ℝ} (hr : 0 ≤ R) : 0 < DC R := by
  have hv := Vcp; have hz : 0 < Z := zero_lt_one.trans_le Zpos; unfold DC; positivity

set_option maxHeartbeats 1600000 in
lemma disc_sum {s t b h : ℕ} {R : ℝ} (hs : 0 < s) (hb : 0 < b) (ht : t ∣ s)
    (hh : 1 < h) (hl : 3 * log (↑(2*h*s:ℕ)) ≤ h * log h) (hr : V s ≤ R)
    (A : Finset ℕ) (ha : A ⊆ Icc 1 (2*h)) (hc : ∀ a ∈ A, t*b < a*s) :
    ∑ a ∈ A, T (disc s (t*b) a)^3 ≤ DC R * h * (1+V b) := by
  have hR := (Vnn _).trans hr
  have hz : 0 < Z := zero_lt_one.trans_le Zpos
  have hv := Vnn b
  have hv' := Vcp
  have hu (a) (hai : a ∈ A) : T (disc s (t*b) a)^3 ≤ Vc *
      ((1+R+V b) + V a + ∑ p ∈ shiftSet h s (t*b) a, halfW p) := by
    obtain ⟨hap,hau⟩ := mem_Icc.mp (ha hai)
    have hta := hc a hai
    have ht0 := Nat.pos_of_dvd_of_pos ht hs
    have hd : 0 < disc s (t*b) a := Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt hta)
    have hlog : log (disc s (t*b) a) ≤ h * log h := by
      have h1 := Nat.mul_le_mul_right s hau
      have e : disc s (t*b) a ≤ (2*h*s)^3 := by
        rw [disc,pow_succ,sq]
        exact Nat.mul_le_mul (Nat.mul_le_mul h1 (hta.le.trans h1)) ((Nat.sub_le _ _).trans h1)
      have he := log_le_log (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr e)
      rw [Nat.cast_pow,log_pow] at he
      norm_num only [Nat.cast_ofNat] at he
      exact he.trans hl
    refine (T_cube hd hh hlog).trans (mul_le_mul_of_nonneg_left ?_ hv'.le)
    linarith only [v_disc (h := h) hs hb ht hap hta,hr]
  refine (sum_le_sum hu).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hca : (A.card:ℝ) ≤ 2*h := by exact_mod_cast (card_le_card ha).trans (by simp)
  have h1 := mul_le_mul_of_nonneg_right hca (by positivity : 0 ≤ 1+R+V b)
  have h2 := (sum_le_sum_of_subset_of_nonneg ha (fun i _ _ => Vnn i)).trans (Vsum (2*h))
  push_cast at h2
  unfold DC
  rw [mul_assoc Vc,mul_assoc Vc]
  apply mul_le_mul_of_nonneg_left _ hv'.le
  nlinarith only [h1,h2,shift_sum h s (t*b) A ha,
    mul_nonneg (show 0 ≤ (2*(1+R)+5*Z)*(h:ℝ) by positivity) hv,Nat.cast_nonneg (α := ℝ) h]

-- 写 s = b²a，其中 a 无平方因子。额外的 √b 权重仍对 b 给出可求和的上界。
def roots (s : ℕ) := (Icc 1 s).filter fun b => b^2 ∣ s ∧ Squarefree (s/b^2)
def wtRoot (s b : ℕ) := √(b:ℝ) * (1 + burden (s/b^2))
def G (s : ℕ) := 1 + V s + ∑ b ∈ roots s, wtRoot s b
lemma wr_nn (s b) : 0 ≤ wtRoot s b := by have := burden_nn (s/b^2); unfold wtRoot; positivity
lemma Gv (s) : 1+V s ≤ G s := le_add_of_nonneg_right (sum_nonneg fun _ _ => wr_nn ..)
lemma Gp (s) : 0 < G s := (add_pos_of_pos_of_nonneg one_pos (Vnn s)).trans_le (Gv s)

set_option maxHeartbeats 1600000 in
lemma avgG : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    (∑ s ∈ Icc 1 N, G s/s) ≤ C*M N := by
  obtain ⟨C,hc,h⟩ := uniformBurden
  have hz : 0 < Z := zero_lt_one.trans_le Zpos
  refine ⟨1+Z+Z*(1+C),by positivity,fun N hn => ?_⟩
  let F (s b : ℕ) := wtRoot s b / s
  let H (b a : ℕ) := 1 / (b:ℝ)^((3:ℝ)/2) * ((1+burden a)/a)
  have hw : (∑ s ∈ Icc 1 N, ∑ b ∈ roots s, F s b) ≤ Z*((1+C)*M N) := by
    refine (grid (Icc 1 N) roots (Icc 1 N) (sqs N) (fun b a => b^2*a)
      (fun b _ => b) F H (fun s b => div_nonneg (wr_nn ..) (Nat.cast_nonneg _)) ?_ ?_).trans ?_
    · intro s hs b hb
      obtain ⟨h0,h1⟩ := mem_Icc.mp hs
      obtain ⟨h2,hd,hq⟩ := mem_filter.mp hb
      exact ⟨b,mem_Icc.mpr ⟨(mem_Icc.mp h2).1,(mem_Icc.mp h2).2.trans h1⟩,
        s/b^2,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hq.ne_zero,
          (Nat.div_le_self _ _).trans h1⟩,hq⟩,Nat.mul_div_cancel' hd,rfl⟩
    · intro b hb a ha
      have hb0 := (mem_Icc.mp hb).1
      have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb0
      have ha0 := (mem_Icc.mp (mem_filter.mp ha).1).1
      unfold F H wtRoot
      rw [Nat.mul_div_cancel_left _ (by positivity : 0 < b^2),Nat.cast_mul,Nat.cast_pow,
        sqrt_eq_rpow]
      apply le_of_eq
      field_simp
      have he : (b:ℝ)^((1:ℝ)/2)*(b:ℝ)^((3:ℝ)/2)=(b:ℝ)^2 := by
        rw [← rpow_add hb',show (1:ℝ)/2+3/2=2 by norm_num,rpow_two]
      ring_nf at he ⊢
      rw [he]
    · unfold H
      simp_rw [← mul_sum]
      rw [← sum_mul]
      have hh : ∑ a ∈ sqs N, (1+burden a)/a ≤ (1+C)*M N := by
        simp only [add_div,sum_add_distrib,add_mul,one_mul]
        exact add_le_add ((sum_le_sum_of_subset_of_nonneg (filter_subset ..)
          (fun i _ _ => by positivity)).trans (harmonicM N)) (h N hn)
      exact mul_le_mul (Zbound _) hh (sum_nonneg fun i _ => by have := burden_nn i; positivity) hz.le
  unfold F at hw
  unfold G
  simp only [add_div,Finset.sum_div,sum_add_distrib]
  linarith only [hw,abel hz.le Vsum N,harmonicM N]

def Rcost (B : ℝ) := B^8 * exp ((1+B)^7*B)
lemma rcp {B : ℝ} (hb : 0 < B) : 0 < Rcost B := by unfold Rcost; positivity

set_option maxHeartbeats 1600000 in
lemma Rsum {s : ℕ} (hs : 0 < s) {B : ℝ} (hB : G s ≤ B) :
    ∑ d ∈ s.divisors, ratio d ≤ Rcost B := by
  obtain ⟨a,b,he,hsq⟩ := Nat.sq_mul_squarefree s
  have hb : 0 < b := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at he; omega
  have ha := Nat.pos_of_ne_zero hsq.ne_zero
  have hd : b^2 ∣ s := dvd_of_mul_right_eq _ he
  have hbs := (Nat.le_self_pow (by decide : 2 ≠ 0) b).trans (Nat.le_of_dvd hs hd)
  have he' : s/b^2 = a := by rw [← he,Nat.mul_div_cancel_left _ (by positivity : 0 < b^2)]
  have hu : wtRoot s b ≤ B := by
    have hm : b ∈ roots s := mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,hbs⟩,hd,by rwa [he']⟩
    exact (single_le_sum (f := wtRoot s) (fun _ _ => wr_nn ..) hm).trans
      ((le_add_of_nonneg_left (add_nonneg zero_le_one (Vnn s))).trans hB)
  rw [wtRoot,he'] at hu
  have hh : (1:ℝ) ≤ √(b:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hb)
  have hn := burden_nn a
  have hba : burden a ≤ B := by nlinarith
  have hbb : √(b:ℝ) ≤ B := by nlinarith
  have hbp : (b:ℝ) ≤ B^2 := by
    simpa using pow_le_pow_left₀ (sqrt_nonneg _) hbb 2
  have hsub : s.divisors ⊆ (Icc 1 (b^2) ×ˢ a.divisors).image (fun x => x.1*x.2) := by
    intro d hd
    have hd' := Nat.dvd_of_mem_divisors hd
    rw [← he] at hd'
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd'
    have h0 : 0 < b^2 := by positivity
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hu h0,
      Nat.le_of_dvd h0 hu⟩,Nat.mem_divisors.mpr ⟨hv,ha.ne'⟩⟩,rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => ratio_nn i)).trans ?_
  refine (sum_image_le_of_nonneg (fun _ _ => ratio_nn _)).trans ?_
  rw [sum_product]
  have hrow (u) (hu : u ∈ Icc 1 (b^2)) :
      ∑ v ∈ a.divisors, ratio (u*v) ≤ (b:ℝ)^2 * exp ((1+B)^7*B) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (burden_bounds hsq hba).2 (sq_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    have hv0 := Nat.pos_of_mem_divisors hv
    have hm := (cover_spec hv0).1
    obtain ⟨hp,hc⟩ := cover_spec (Nat.mul_pos (mem_Icc.mp hu).1 hv0)
    have hmv : m v ≤ m (u*v) := Nat.sInf_le ⟨hp,(dvd_mul_left v u).trans hc⟩
    unfold ratio
    rw [Nat.cast_mul,← mul_div_assoc]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hu).2)
      (Nat.cast_nonneg _)) (by positivity) (Nat.cast_le.mpr hmv)
  refine (sum_le_card_nsmul _ _ _ hrow).trans ?_
  rw [nsmul_eq_mul,Nat.card_Icc]
  simp only [Nat.add_sub_cancel,Nat.cast_pow,Rcost]
  convert mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hbp 4)
    (exp_pos ((1+B)^7*B)).le using 1 <;> ring

set_option maxHeartbeats 1600000 in
lemma bad_bound {s : ℕ} {R : ℝ} (hs : 0 < s) (hr : 0 < R) (hg : R^3 < G s) :
    T s ^ 2 ≤ (Vc+1)/R * G s := by
  have hv := Vcp
  have hp := Gp s
  have ht := oneT hs
  have h : T s ^ 3 ≤ Vc * G s := by
    have he := Texp hs
    refine (pow_le_pow_left₀ (weight_nonneg s) he 3).trans ?_
    rw [mul_pow,← exp_nat_mul]
    push_cast
    have hh := exp_V s.primeFactors fun p h => Nat.prime_of_mem_primeFactors h
    have h1 : 1+VC*V s ≤ (1+VC)*G s := by
      have := vcp
      nlinarith only [Vnn s,vcp,mul_le_mul_of_nonneg_left (Gv s) (show 0 ≤ 1+VC by positivity)]
    rw [Vc,mul_assoc]
    have h2 : (2:ℝ) ≤ 2*exp 1 := by linarith [one_le_exp (show (0:ℝ) ≤ 1 by norm_num)]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) h2 3)
      (hh.trans h1) (exp_pos _).le (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hr]
  rcases le_total R (T s) with h1|h1
  · nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (T s)),h,hp]
  · nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_nonneg _) h1 2) hr.le,
      hg,mul_pos hv hp]
def loss (n : ℕ) := ∑ e ∈ n.divisors, (e:ℝ)*chainWt e

lemma loss_nn (n) : 0 ≤ loss n :=
  sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (chain_nn e)

lemma total_loss (N : ℕ) : ∑ n ∈ Icc 1 N, loss n ≤ N*(100*Z^2) := by
  unfold loss
  rw [div_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (chain_sum N) (Nat.cast_nonneg N))
  rw [mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self N e) (chain_nn e)


-- 平方因子、素数幂和过小的 n 共同产生的误差有有界均值。
def squareLog (n : ℕ) := ∑ b ∈ (Icc 1 n).filter (fun i => i^2 ∣ n), log b
lemma squareLog_nn (n) : 0 ≤ squareLog n := sum_nonneg fun b _ => log_natCast_nonneg b
lemma squareLog_ge {n b : ℕ} (hn : 0 < n) (hd : b^2 ∣ n) : log b ≤ squareLog n := by
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h,hn.ne'] at hd)
  exact single_le_sum (f := fun i : ℕ => log i) (fun i _ => log_natCast_nonneg i)
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,(Nat.le_self_pow (by decide : 2 ≠ 0) b).trans
      (Nat.le_of_dvd hn hd)⟩,hd⟩ : b ∈ (Icc 1 n).filter fun i => i^2 ∣ n)

set_option maxHeartbeats 1600000 in
lemma sqLog_sum (N : ℕ) : ∑ n ∈ Icc 1 N, squareLog n ≤ 2*Z*N := by
  have he (n) (hn : n ∈ Icc 1 N) :
      squareLog n = ∑ b ∈ Icc 1 N, if b^2 ∣ n then log b else 0 := by
    rw [← sum_filter]
    unfold squareLog
    congr 1
    ext i
    simp only [mem_filter,mem_Icc]
    have hi (hi : i^2 ∣ n) := (Nat.le_self_pow (by decide : 2 ≠ 0) i).trans
      (Nat.le_of_dvd (mem_Icc.mp hn).1 hi)
    have := (mem_Icc.mp hn).2
    constructor <;> rintro ⟨⟨h1,h2⟩,h3⟩ <;> exact ⟨⟨h1,by have := hi h3; omega⟩,h3⟩
  rw [sum_congr rfl he,sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Zbound (Icc 1 N)) (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg N))
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun b hb => ?_
  have e : (Icc 1 N).filter (b^2 ∣ ·) = (range (N+1)).filter fun k => k ≠ 0 ∧ b^2 ∣ k := by
    ext k; simp only [mem_filter,mem_Icc,mem_range]; omega
  rw [← sum_filter,e,sum_const,Nat.card_multiples',nsmul_eq_mul]
  have h0 : (0:ℝ) < b := Nat.cast_pos.mpr (mem_Icc.mp hb).1
  refine (mul_le_mul (Nat.cast_div_le (α := ℝ)) (log_le_rpow_div h0.le
    (by norm_num : (0:ℝ) < 1/2)) (log_natCast_nonneg _) (by positivity)).trans ?_
  rw [Nat.cast_pow]
  have h : (b:ℝ)^((1:ℝ)/2)*(b:ℝ)^((3:ℝ)/2)=(b:ℝ)^2 := by
    rw [← rpow_add h0,show (1:ℝ)/2+3/2=2 by norm_num,rpow_two]
  apply le_of_eq
  field_simp
  linear_combination (N:ℝ)*h

set_option maxHeartbeats 1600000 in
lemma logGap (N : ℕ) : ∑ n ∈ Icc 1 N, (log N-log n) ≤ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),sub_self,add_zero]
    by_cases hn : n = 0
    · simp [hn]
    have h0 : (0:ℝ) < n := by positivity
    have hl := log_le_sub_one_of_pos (show 0 < (↑(n+1:ℕ):ℝ)/n by positivity)
    rw [log_div (by positivity) (by positivity),le_sub_iff_add_le,le_div_iff₀ h0] at hl
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at ih ⊢
    push_cast at hl ⊢
    linarith

def noise (N n : ℕ) := (log N-log n) + squareLog n + loss n
lemma noise_sum (N : ℕ) : ∑ n ∈ Icc 1 N, noise N n ≤ (1+2*Z+100*Z^2)*N := by
  simp only [noise,sum_add_distrib]
  linarith only [logGap N, sqLog_sum N,total_loss N]

lemma noise_parts {n N : ℕ} (hn : n ∈ Icc 1 N) :
    0 ≤ noise N n ∧ log N-log n ≤ noise N n ∧ squareLog n ≤ noise N n ∧ loss n ≤ noise N n := by
  obtain ⟨h0,h1⟩ := mem_Icc.mp hn
  have := log_le_log (Nat.cast_pos.mpr h0) (Nat.cast_le.mpr h1)
  have h := squareLog_nn n
  have h' := loss_nn n
  unfold noise
  constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

-- 若覆盖中负责 P 的素数幂的底数 q 不满足 e ∣ q-1，则 q² ∣ n 或 noise 很大。
set_option maxHeartbeats 1600000 in
lemma split_large {e q k : ℕ} (hs : ¬ q^2 ∣ e) (hp : q.Prime) (hk : 0 < k)
    (hc : e ∣ (q^k).totient) :
    (∃ b, 0 < b ∧ q = e*b+1) ∨
      (∃ f g : ℕ, 0 < f ∧ 0 < g ∧ e = q*f ∧ q = f*g+1 ∧ 2 ≤ k) := by
  have hq := hp.one_lt
  by_cases hb : e ∣ q-1
  · obtain ⟨b,hb⟩ := hb
    exact Or.inl ⟨b,Nat.pos_of_mul_pos_left (by omega : 0 < e*b),by omega⟩
  have hk' : 2 ≤ k := by
    by_contra! ht
    rw [show k = 1 by omega,pow_one,Nat.totient_prime hp] at hc
    contradiction
  rw [Nat.totient_prime_pow hp hk] at hc
  obtain ⟨x,f,hx,hf,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hc
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hx
  have hj : j < 2 := lt_of_not_ge fun h => hs (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
  interval_cases j
  · simp [hf] at hb
  obtain ⟨g,hg⟩ := hf
  have hp' : 0 < f*g := by omega
  exact Or.inr ⟨f,g,Nat.pos_of_mul_pos_right hp',Nat.pos_of_mul_pos_left hp',by rw [pow_one],
    by omega,hk'⟩

set_option maxHeartbeats 1600000 in
lemma force_linear {n N q k P e d a : ℕ} {A : ℝ} (hn : n ∈ Icc 1 N)
    (ha : 0 < A) (hnoise : 4*noise N n < A) (ha' : (a:ℝ) ≤ 2*A)
    (hp : P.Prime) (hl : A ≤ log P) (hpe : P ∣ e) (he : n = e*d)
    (hq : q.Prime) (hk : 0 < k) (hd : e ∣ (q^k).totient)
    (hsize : q^k * m d ≤ a*n) : ∃ b, 0 < b ∧ q = e*b+1 := by
  have hn0 := (mem_Icc.mp hn).1
  have he0 := Nat.pos_of_mul_pos_right (show 0 < e*d by rwa [← he])
  have hd0 := Nat.pos_of_mul_pos_left (show 0 < e*d by rwa [← he])
  have hqp : P ≤ q := by
    have h := hpe.trans hd
    rw [Nat.totient_prime_pow hq hk] at h
    rcases hp.dvd_mul.mp h with h|h
    · exact Nat.le_of_dvd hq.pos (hp.dvd_of_dvd_pow h)
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) h).trans (Nat.sub_le ..)
  have hlog := hl.trans (log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hqp))
  obtain ⟨_,_,hSq,hLo⟩ := noise_parts hn
  have hnd : ¬ q^2 ∣ e := by
    intro h
    have h' := squareLog_ge hn0 (h.trans (dvd_of_mul_right_eq _ he.symm))
    linarith
  rcases split_large hnd hq hk hd with h|⟨f,g,hf,hg,hf',hg',hk'⟩
  · exact h
  exfalso
  have hdm : d ≤ m d := (Nat.le_of_dvd (Nat.totient_pos.mpr (cover_spec hd0).1)
    (cover_spec hd0).2).trans (Nat.totient_le _)
  have hq2 : q^2 ≤ a*e := by
    apply Nat.le_of_mul_le_mul_right _ hd0
    rw [mul_assoc,← he]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right hq.pos hk') hdm).trans hsize
  have hLe : A ≤ M e := by
    have h := hl.trans (log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr (Nat.le_of_dvd he0 hpe)))
    unfold M; linarith
  have hL : M e ^ 2 ≤ (a:ℝ)*loss n := by
    have he' : e ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_of_mul_right_eq _ he.symm,(show 0 < n from hn0).ne'⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun e : ℕ => (e:ℝ)*chainWt e)
      (fun e _ => mul_nonneg (Nat.cast_nonneg _) (chain_nn e)) he') (Nat.cast_nonneg a))
    rw [← mul_assoc]
    have hh : M e^2 / (q:ℝ)^2 ≤ chainWt e := by rw [hf']; exact chain_lower hf hg hg'
    refine le_trans ?_ (mul_le_mul (by exact_mod_cast hq2 : (q:ℝ)^2 ≤ a*(e:ℝ)) hh
      (by positivity) (by positivity))
    have := hq.pos
    rw [mul_div_cancel₀ _ (by positivity : (q:ℝ)^2 ≠ 0)]
  have hh := hL.trans (mul_le_mul ha' hLo (loss_nn _) (by positivity))
  nlinarith only [hh,pow_le_pow_left₀ ha.le hLe 2,mul_lt_mul_of_pos_left hnoise ha,
    sq_pos_of_pos ha]

def spanB (h d : ℕ) := Icc 1 ⌊2*(h:ℝ)*ratio d⌋₊
set_option maxHeartbeats 1600000 in
lemma extract_hit {n N h P a : ℕ} {A : ℝ} (hn : n ∈ Icc 1 N) (ha : 0 < A)
    (hh : (h:ℝ) ≤ A) (hnoise : 4*noise N n < A) (hm : m n < p n)
    (hp : P ∈ n.primeFactors) (hl : A ≤ log P) (hai : a ≤ 2*h) (hpr : (a*n+1).Prime) :
    ∃ d ∈ (n/P).divisors, ∃ b ∈ spanB h d,
      (n/P/d)*b < a*(n/P) ∧ ((n/P/d*b)*P+1).Prime := by
  have hn0 := (mem_Icc.mp hn).1
  have hpn : p n ≤ a*n+1 := Nat.sInf_le ⟨hpr,
    ((Nat.modEq_iff_dvd' hpr.pos).mpr (by simpa using dvd_mul_left n a)).symm⟩
  have har : (a:ℝ) ≤ 2*h := by exact_mod_cast hai
  have hP := Nat.prime_of_mem_primeFactors hp
  have hP0 := hP.pos
  obtain ⟨hm0,hmc⟩ := cover_spec hn0
  obtain ⟨e,d,q,k,c,he,hpe,hq,hk,hdiv,heq,hcd⟩ := peel hn0 hP
    (Nat.dvd_of_mem_primeFactors hp) hm0 hmc
  have hc : 0 < c := Nat.pos_of_mul_pos_left (show 0 < q^k*c by rwa [heq])
  have hmd : m d ≤ c := Nat.sInf_le ⟨hc,hcd⟩
  have hqk : q^k*m d ≤ a*n := (Nat.mul_le_mul_left _ hmd).trans (by omega)
  obtain ⟨b,hb,hq'⟩ := force_linear hn ha hnoise (show (a:ℝ) ≤ 2*A by linarith)
    hP hl hpe he hq hk hdiv hqk
  have hd0 := Nat.pos_of_mul_pos_left (show 0 < e*d by rwa [← he])
  have he0 := Nat.pos_of_mul_pos_right (show 0 < e*d by rwa [← he])
  have hmd0 := (cover_spec hd0).1
  have hle : q*m d ≤ a*n := (Nat.mul_le_mul_right _ (Nat.le_self_pow hk.ne' _)).trans hqk
  have hlb : b*m d ≤ a*d := by
    apply Nat.le_of_mul_le_mul_left _ he0
    rw [← mul_assoc,mul_left_comm e a,← he]
    exact (Nat.mul_le_mul_right _ (by omega : e*b ≤ q)).trans hle
  have hBR : (b:ℝ) ≤ 2*h*ratio d := by
    rw [ratio,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact le_trans (by exact_mod_cast hlb : (b:ℝ)*m d ≤ a*(d:ℝ))
      (mul_le_mul_of_nonneg_right har (by positivity))
  have hqa : q ≤ a*n := (Nat.le_mul_of_pos_right _ hmd0).trans hle
  obtain ⟨t,ht⟩ := hpe
  have ht0 := Nat.pos_of_mul_pos_left (show 0 < P*t by rwa [← ht])
  have hn' : n = P*(t*d) := by rw [he,ht,mul_assoc]
  rw [hn',Nat.mul_div_cancel_left _ hP0]
  refine ⟨d,Nat.mem_divisors.mpr ⟨dvd_mul_left ..,by positivity⟩,b,
    mem_Icc.mpr ⟨hb,Nat.le_floor hBR⟩,?_,?_⟩
  · rw [Nat.mul_div_cancel _ hd0]
    suffices P*(t*b) < P*(a*(t*d)) from Nat.lt_of_mul_lt_mul_left this
    rw [← mul_assoc,← ht,mul_left_comm P a,← hn']
    omega
  · rw [Nat.mul_div_cancel _ hd0,show t*b*P+1=q by rw [hq',ht]; ring]; exact hq

-- 对固定 s 和 d，依次对 P、a、b 求和。只对负担 G 较小的 s 使用三维筛。
lemma Bsub (h : ℕ) : B h ⊆ Icc 1 (2*h) := by
  intro a ha
  obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp ha).1
  exact mem_Icc.mpr ⟨by omega,h2⟩
lemma Bcard (h : ℕ) : ((B h).card:ℝ) ≤ 2*h := by
  exact_mod_cast (card_le_card (Bsub h)).trans (by simp)

def mults (h s c : ℕ) := (B h).filter fun a => c < a*s

def trio (u v i : ℕ) : ℝ :=
  if i.Prime ∧ (u*i+1).Prime ∧ (v*i+1).Prime then log i ^ 3 else 0

lemma trio_nn (u v i) : 0 ≤ trio u v i := by
  unfold trio; split; exact pow_nonneg (log_natCast_nonneg _) _; exact le_rfl

lemma trio_sum {u v : ℕ} (hu : v < u) (hv : 0 < v) (X : ℕ) :
    ∑ i ∈ Icc 1 X, trio u v i ≤ 2000000 * X * T (u*v*(u-v)) ^ 3 := by
  unfold trio
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ (log X ^ 3) (fun i hi => ?_)).trans (by
    rw [nsmul_eq_mul]; exact tri_bound hu hv)
  have h := mem_Icc.mp (mem_filter.mp hi).1
  exact pow_le_pow_left₀ (log_natCast_nonneg i)
    (log_le_log (Nat.cast_pos.mpr h.1) (Nat.cast_le.mpr h.2)) 3

def races (h s P : ℕ) := ∑ d ∈ s.divisors, ∑ b ∈ spanB h d,
  ∑ a ∈ mults h s (s/d*b), trio (a*s) (s/d*b) P

lemma races_nn (h s P) : 0 ≤ races h s P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => trio_nn ..

def TC (R : ℝ) := 4000000 * DC R * (1+Z) * Rcost R
lemma tcp {R : ℝ} (hr : 0 < R) : 0 < TC R := by
  have hd := dc_pos hr.le
  have hz : 0 < Z := zero_lt_one.trans_le Zpos
  have hc := rcp hr
  unfold TC
  positivity

set_option maxHeartbeats 1600000 in
lemma races_sum {R : ℝ} {s h : ℕ} (hs : 0 < s) (hh : 1 < h)
    (hl : 3 * log (↑(2*h*s:ℕ)) ≤ h * log h) (hg : G s ≤ R) (X : ℕ) :
    ∑ P ∈ Icc 1 X, races h s P ≤ TC R * h^2 * X := by
  have hr := (Gp _).trans_le hg
  have hv : V s ≤ R := (le_add_of_nonneg_left zero_le_one).trans ((Gv _).trans hg)
  have hdc := dc_pos hr.le
  have hz : 0 < Z := zero_lt_one.trans_le Zpos
  let K := 2000000 * (X:ℝ) * (DC R * h)
  have hk : 0 ≤ K := by unfold K; positivity
  unfold races
  rw [sum_comm]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (Rsum hs hg)
    (show 0 ≤ K*((1+Z)*(2*h)) by positivity)).trans_eq (by unfold K TC; ring))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hsd := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)
  have ht := Nat.pos_of_dvd_of_pos hsd hs
  have hr' := ratio_nn d
  rw [sum_comm]
  have hb : (∑ b ∈ spanB h d, (1+V b)) ≤ (1+Z)*(2*h*ratio d) := by
    unfold spanB
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel]
    refine (add_le_add le_rfl (Vsum _)).trans ?_
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hb hk).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun b hb => ?_
  have hb0 := (mem_Icc.mp hb).1
  rw [sum_comm]
  have sub := (filter_subset (fun a => s/d*b < a*s) (B h)).trans (Bsub h)
  have est := disc_sum hs hb0 hsd hh hl hv (mults h s (s/d*b)) sub (fun a ha => (mem_filter.mp ha).2)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left est
    (show 0 ≤ 2000000*(X:ℝ) by positivity)).trans_eq (by unfold K; ring))
  rw [mul_sum]
  exact sum_le_sum fun a ha => trio_sum (mem_filter.mp ha).2 (Nat.mul_pos ht hb0) X

def doubles (h s P : ℕ) := ∑ a ∈ B h, duo (a*s) P
lemma doubles_nn (h s P) : 0 ≤ doubles h s P := sum_nonneg fun _ _ => duo_nn ..

set_option maxHeartbeats 1600000 in
lemma doubles_sum {s : ℕ} (hs : 0 < s) (h X : ℕ) :
    ∑ P ∈ Icc 1 X, doubles h s P ≤ 80000 * Z^2 * h * T s^2 * X := by
  unfold doubles
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ (10000*X*(4*Z^2 * T s^2)) ?_).trans ?_
  · intro a ha
    have ha0 := (mem_Icc.mp (Bsub _ ha)).1
    refine (duoBound (Nat.mul_pos ha0 hs) _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (Tprod ha0 hs).trans (mul_le_mul_of_nonneg_right (mem_filter.mp ha).2 (sq_nonneg _))
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Bcard h) (by positivity)).trans_eq (by ring)

def billP (A R : ℝ) (h s P : ℕ) :=
  if G s ≤ R^3 then races h s P / A^3 else doubles h s P / A^2

lemma billP_nn {A : ℝ} (ha : 0 < A) (R h s P) : 0 ≤ billP A R h s P := by
  unfold billP; split
  · exact div_nonneg (races_nn ..) (by positivity)
  exact div_nonneg (doubles_nn ..) (by positivity)

def BC := 80000*Z^2*(Vc+1)
lemma bcp : 0 < BC := by
  have hz : 0 < Z := zero_lt_one.trans_le Zpos
  have := Vcp; unfold BC; positivity

set_option maxHeartbeats 1600000 in
lemma billP_sum {A R : ℝ} {s h : ℕ} (ha : 0 < A) (hr : 0 < R) (hs : 0 < s) (hh : 1 < h)
    (hl : 3 * log (↑(2*h*s:ℕ)) ≤ h * log h) (X : ℕ) :
    ∑ P ∈ Nat.primesLE X, billP A R h s P ≤
      (TC (R^3)*h^2/A^3 + BC/R*h/A^2 * G s)*X := by
  have ht := tcp (pow_pos hr 3)
  have hc := bcp
  have hg := Gp s
  have sub : Nat.primesLE X ⊆ Icc 1 X := fun p hp =>
    mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => billP_nn ha ..)).trans ?_
  unfold billP
  rw [add_mul]
  by_cases hu : G s ≤ R^3
  · simp only [if_pos hu,← sum_div]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact (div_le_div_of_nonneg_right (races_sum hs hh hl hu X) (by positivity)).trans_eq (by ring)
  · simp only [if_neg hu,← sum_div]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have he := (doubles_sum hs h X).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bad_bound hs hr (lt_of_not_ge hu))
        (by positivity : 0 ≤ 80000*Z^2*h)) (Nat.cast_nonneg X))
    exact (div_le_div_of_nonneg_right he (by positivity)).trans_eq (by unfold BC; ring)

-- 每个具有大素因子 P 的非例外 n 都可以按 n = P*s 计入下面的和。
def tally (A R : ℝ) (h n : ℕ) := ∑ P ∈ n.primeFactors, billP A R h (n/P) P
lemma tally_nn {A : ℝ} (ha : 0 < A) (R h n) : 0 ≤ tally A R h n :=
  sum_nonneg fun _ _ => billP_nn ha ..

lemma hits_nn (h n) : 0 ≤ hits h n := sum_nonneg fun _ _ => (hit01 ..).1

set_option maxHeartbeats 1600000 in
lemma pay_large {n N h P : ℕ} {A : ℝ} (R : ℝ) (hn : n ∈ Icc 1 N) (ha : 0 < A)
    (hh : (h:ℝ) ≤ A) (hnoise : 4*noise N n < A) (hm : m n < p n)
    (hp : P ∈ n.primeFactors) (hl : A ≤ log P) :
    hits h n ≤ tally A R h n := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have he : n/P * P = n := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
  refine le_trans ?_ (single_le_sum (f := fun i => billP A R h (n/i) i)
    (fun _ _ => billP_nn ha ..) hp)
  unfold billP
  split
  · rw [le_div_iff₀ (by positivity),hits,sum_mul,races]
    simp only [mults,sum_filter]
    simp_rw [sum_comm (s := spanB h _) (t := B h)]
    rw [sum_comm (s := (n/P).divisors)]
    refine sum_le_sum fun a ha' => ?_
    have nn (d b : ℕ) : 0 ≤ (if n/P/d*b < a*(n/P) then trio (a*(n/P)) (n/P/d*b) P else 0) :=
      by split; exact trio_nn ..; exact le_rfl
    unfold hit
    split
    · rename_i hq
      obtain ⟨d,hd,b,hb,hc,hb'⟩ := extract_hit hn ha hh hnoise hm hp hl
        (mem_Icc.mp (Bsub _ ha')).2 hq
      refine le_trans ?_ (single_le_sum (fun d _ => sum_nonneg fun b _ => nn d b) hd)
      refine le_trans ?_ (single_le_sum (fun b _ => nn d b) hb)
      rw [if_pos hc,trio,if_pos ⟨hpr,by rw [mul_assoc,he]; exact hq,hb'⟩,one_mul]
      exact pow_le_pow_left₀ ha.le hl 3
    · rw [zero_mul]; exact sum_nonneg fun d _ => sum_nonneg fun b _ => nn d b
  · rw [le_div_iff₀ (by positivity),hits,sum_mul,doubles]
    refine sum_le_sum fun a _ => ?_
    unfold hit
    split
    · rename_i hq
      rw [one_mul,duo,if_pos ⟨hpr,by rw [mul_assoc,he]; exact hq⟩]
      exact pow_le_pow_left₀ ha.le hl 2
    rw [zero_mul]; exact duo_nn ..

set_option maxHeartbeats 1600000 in
lemma tally_switch {A : ℝ} (ha : 0 < A) (r : ℝ) (h N : ℕ) :
    ∑ n ∈ Icc 1 N, tally A r h n ≤
      ∑ s ∈ Icc 1 N, ∑ p ∈ Nat.primesLE (N/s), billP A r h s p := by
  let S := (Icc 1 N).sigma Nat.primeFactors
  let R := (Icc 1 N).sigma (fun s => Nat.primesLE (N/s))
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.1/x.2,x.2⟩
  have key (x) (h : x ∈ S) : (f x).2 * (f x).1 = x.1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (mem_sigma.mp h).2)
  have hi : Set.InjOn f S := by
    rintro ⟨n,p⟩ hn ⟨m,q⟩ hm h
    have hh := (key _ hn).symm.trans ((congrArg (fun x : Σ _ : ℕ, ℕ => x.2*x.1) h).trans (key _ hm))
    change n = m at hh
    have he : p = q := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) h
    rw [hh,he]
  have sub : S.image f ⊆ R := by
    intro x hx
    obtain ⟨⟨n,p⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨hn,hp⟩ := mem_sigma.mp h
    have he := key _ h
    have hu := (mem_Icc.mp hn).2
    have hl := Nat.div_pos (Nat.le_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hp).pos
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hl,(Nat.div_le_self _ _).trans hu⟩,
      Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le hl).mpr (he.le.trans hu),Nat.prime_of_mem_primeFactors hp⟩⟩
  have h := sum_le_sum_of_subset_of_nonneg sub (f := fun x => billP A r h x.1 x.2)
    fun _ _ _ => billP_nn ha .. 
  rw [sum_image hi] at h
  unfold S R at h
  rw [sum_sigma,sum_sigma] at h
  exact h

set_option maxHeartbeats 1600000 in
lemma tally_bound {A R C : ℝ} {N h : ℕ} (ha : 0 < A) (hr : 0 < R) (hh : 1 < h)
    (hl : 3 * log (↑(2*h*N:ℕ)) ≤ h * log h)
    (hc : (∑ s ∈ Icc 1 N, G s/s) ≤ C*M N) :
    ∑ n ∈ Icc 1 N, tally A R h n ≤
      (TC (R^3)*h^2/A^3 + BC/R*h/A^2 * C)*N*M N := by
  have ht := tcp (pow_pos hr 3)
  have hb := bcp
  refine (tally_switch ha _ _ _).trans ?_
  refine le_trans ?_ ((add_le_add
    (mul_le_mul_of_nonneg_left (harmonicM N) (show 0 ≤ TC (R^3)*h^2/A^3 * N by positivity))
    (mul_le_mul_of_nonneg_left hc (show 0 ≤ BC/R*h/A^2*(N:ℝ) by positivity))).trans_eq (by ring))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hp,hu⟩ := mem_Icc.mp hs
  have hg := Gp s
  have hls : 3 * log (↑(2*h*s:ℕ)) ≤ h * log h := by
    refine le_trans (mul_le_mul_of_nonneg_left (log_le_log ?_ ?_) (by norm_num)) hl
    · positivity
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ hu)
  refine (billP_sum ha hr hp hh hls _).trans ?_
  exact (mul_le_mul_of_nonneg_left (Nat.cast_div_le (α := ℝ)) (by positivity)).trans_eq (by ring)

-- 小素因子按 log P 加权，余因子上的一维筛给出另一个对数因子。
def chargeS (A : ℝ) (h s P : ℕ) :=
  if log P ≤ A then log P * (log s * hits h (P*s)) else 0

lemma chargeS_nn (A h s P) : 0 ≤ chargeS A h s P := by
  unfold chargeS; split
  · exact mul_nonneg (log_natCast_nonneg _) (mul_nonneg (log_natCast_nonneg _) (hits_nn ..))
  exact le_rfl

def light (A : ℝ) (h n : ℕ) := ∑ P ∈ n.primeFactors, chargeS A h (n/P) P

lemma light_nn (A h n) : 0 ≤ light A h n := sum_nonneg fun _ _ => chargeS_nn ..

set_option maxHeartbeats 1600000 in
lemma light_switch (A : ℝ) (h N : ℕ) :
    ∑ n ∈ Icc 1 N, light A h n ≤
      ∑ p ∈ Nat.primesLE N, ∑ s ∈ Icc 1 (N/p), chargeS A h s p := by
  let S := (Icc 1 N).sigma Nat.primeFactors
  let R := (Nat.primesLE N).sigma (fun p => Icc 1 (N/p))
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.2,x.1/x.2⟩
  have key (x) (hx : x ∈ S) : (f x).1 * (f x).2 = x.1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (mem_sigma.mp hx).2)
  have hi : Set.InjOn f S := by
    rintro ⟨n,p⟩ hn ⟨m,q⟩ hm e
    have hh := (key _ hn).symm.trans ((congrArg (fun x : Σ _ : ℕ, ℕ => x.1*x.2) e).trans (key _ hm))
    change n = m at hh
    have he : p = q := congrArg (fun x : Σ _ : ℕ, ℕ => x.1) e
    rw [hh,he]
  have sub : S.image f ⊆ R := by
    intro x hx
    obtain ⟨⟨n,p⟩,hxx,rfl⟩ := mem_image.mp hx
    obtain ⟨hn,hp⟩ := mem_sigma.mp hxx
    have hu := (mem_Icc.mp hn).2
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.le_of_mem_primeFactors hp
    exact mem_sigma.mpr ⟨Nat.mem_primesLE.mpr ⟨hpn.trans hu,hpr⟩,
      mem_Icc.mpr ⟨Nat.div_pos hpn hpr.pos,Nat.div_le_div_right hu⟩⟩
  have he := sum_le_sum_of_subset_of_nonneg sub (f := fun x => chargeS A h x.2 x.1)
    fun _ _ _ => chargeS_nn ..
  rw [sum_image hi] at he
  unfold S R at he
  rw [sum_sigma,sum_sigma] at he
  exact he

lemma sumSingle {a : ℕ} (ha : 0 < a) (X : ℕ) :
    ∑ i ∈ Icc 1 X, log i * hit a i ≤ 2000000 * X * T a := by
  have hp := single_bound (x := X) ha
  rw [pow_one,pow_one] at hp
  unfold hit
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  refine (sum_le_card_nsmul _ _ (log X) (fun i hi => ?_)).trans (by
    rw [nsmul_eq_mul]; exact hp)
  have h := mem_Icc.mp (mem_filter.mp hi).1
  exact log_le_log (Nat.cast_pos.mpr h.1) (Nat.cast_le.mpr h.2)

set_option maxHeartbeats 1600000 in
lemma hitsSingle {P : ℕ} (hp : P.Prime) (h X : ℕ) :
    ∑ s ∈ Icc 1 X, log s * hits h (P*s) ≤ 16000000 * Z * h * X := by
  have hz : 0 < Z := zero_lt_one.trans_le Zpos
  have htp : T P ≤ 2 := by
    rw [T,divisorWeight,hp.divisors,sum_insert (by simp [hp.ne_one.symm]),sum_singleton]
    have hle : (1:ℝ) ≤ P := by exact_mod_cast hp.one_le
    norm_num
    linarith [inv_le_one_of_one_le₀ hle]
  unfold hits
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ (2000000*X*(2*Z*2)) ?_).trans ?_
  · intro a ha
    have ha0 := (mem_Icc.mp (Bsub _ ha)).1
    have hta : T a ≤ 2*Z := by nlinarith [(mem_filter.mp ha).2]
    have he (s) : hit a (P*s) = hit (a*P) s := by unfold hit; rw [mul_assoc]
    simp_rw [he]
    refine (sumSingle (Nat.mul_pos ha0 hp.pos) _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (Tmul ha0 hp.pos).trans (mul_le_mul hta htp (weight_nonneg _) (by positivity))
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Bcard h) (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 1600000 in
lemma light_sum {A : ℝ} (ha : 0 < A) (N h : ℕ) :
    ∑ n ∈ Icc 1 N, light A h n ≤ 32000000 * Z * h * N * A := by
  let Y := ⌊exp A⌋₊
  have hz : 0 < Z := zero_lt_one.trans_le Zpos
  have hl : log Y ≤ A := by
    have h : 1 ≤ Y := Nat.le_floor (by simpa using one_le_exp ha.le)
    exact (log_le_iff_le_exp (Nat.cast_pos.mpr h)).mpr (Nat.floor_le (exp_pos _).le)
  refine (light_switch A h N).trans ?_
  have hsub : (Nat.primesLE N).filter (fun p : ℕ => log p ≤ A) ⊆ Nat.primesLE Y := by
    intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    have hpr := (Nat.mem_primesLE.mp hm).2
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ((log_le_iff_le_exp
      (Nat.cast_pos.mpr hpr.pos)).mp he),hpr⟩
  have hh := (sum_le_sum_of_subset_of_nonneg hsub (f := fun p : ℕ => log p/p)
    (fun i _ _ => div_nonneg (log_natCast_nonneg _) (by positivity))).trans (logMass Y)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hl (by norm_num)))
    (show 0 ≤ 16000000*Z*h*N by positivity)).trans_eq (by ring))
  rw [mul_sum,sum_filter]
  refine sum_le_sum fun P hp => ?_
  unfold chargeS
  by_cases hP : log P ≤ A
  · simp only [if_pos hP,← mul_sum]
    have hr := hitsSingle (Nat.mem_primesLE.mp hp).2 h (N/P)
    have hr' := hr.trans (mul_le_mul_of_nonneg_left (Nat.cast_div_le (α := ℝ)) (by positivity))
    exact (mul_le_mul_of_nonneg_left hr' (log_natCast_nonneg _)).trans_eq (by ring)
  simp [hP]

-- 若所有素因子都小，则平方自由部分的对数质量足以覆盖该 n 的全部计数。
set_option maxHeartbeats 1600000 in
lemma pay_small {n N h : ℕ} {A : ℝ} (hn : n ∈ Icc 1 N) (ha : 0 < A)
    (hl : 8*A ≤ log N) (hnoise : 4*noise N n < A)
    (hsmall : ∀ P ∈ n.primeFactors, log P < A) :
    hits h n ≤ 4 * light A h n / (log N)^2 := by
  have h0 := (mem_Icc.mp hn).1
  have hL : 0 < log N := by linarith
  obtain ⟨_,hg,hs,_⟩ := noise_parts hn
  obtain ⟨s,b,he,hq⟩ := Nat.sq_mul_squarefree n
  have hb : 0 < b := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at he; omega
  have hs0 := Nat.pos_of_ne_zero hq.ne_zero
  have hsub := Nat.primeFactors_mono (dvd_of_mul_left_eq _ he) (show n ≠ 0 by omega)
  have hls : log N / 2 ≤ log s := by
    have hln : log n = 2 * log b + log s := by
      rw [← he,Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow]
      norm_num
    have hh := squareLog_ge (show 0 < n from h0) (dvd_of_mul_right_eq _ he)
    linarith
  have hup := hits_nn h n
  have hlow : (log N / 2) * hits h n * log s ≤ light A h n := by
    rw [log_factor hq,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun P _ _ => chargeS_nn A h (n/P) P))
    refine sum_le_sum fun P hp => ?_
    have hp' := hsub hp
    have hP := (Nat.prime_of_mem_primeFactors hp').pos
    have hd := Nat.dvd_of_mem_primeFactors hp'
    have hnp := Nat.div_pos (Nat.le_of_mem_primeFactors hp') hP
    have heq : P*(n/P) = n := Nat.mul_div_cancel' hd
    have he' : log P + log (↑(n/P:ℕ)) = log n := by
      rw [← log_mul (by positivity) (by positivity),← Nat.cast_mul,heq]
    have hA := hsmall P hp'
    have hgt : log N/2 ≤ log (↑(n/P:ℕ)) := by linarith
    rw [chargeS,if_pos hA.le,heq,mul_comm _ (log P)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgt hup) (log_natCast_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hlow,mul_le_mul_of_nonneg_left hls (by positivity : 0 ≤ log N/2*hits h n)]

def excluded (N : ℕ) (A : ℝ) :=
  (Icc 1 N).filter fun n => ¬ m n < p n ∨ A ≤ 4*noise N n

set_option maxHeartbeats 1600000 in
lemma regular_bound {A : ℝ} {N h : ℕ} (R : ℝ) (ha : 0 < A)
    (hh : (h:ℝ) ≤ A) (hl : 8*A ≤ log N) :
    total N h ≤ (∑ n ∈ excluded N A, hits h n) +
      (∑ n ∈ Icc 1 N, tally A R h n) + 4 * (∑ n ∈ Icc 1 N, light A h n) / (log N)^2 := by
  unfold total excluded
  rw [sum_filter,mul_sum,Finset.sum_div,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have ht := tally_nn ha R h n
  have hs := light_nn A h n
  split
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right ht) (by positivity)
  rename_i hx
  obtain ⟨hm,hno⟩ := not_or.mp hx
  rw [zero_add]
  by_cases h : ∃ P ∈ n.primeFactors, A ≤ log P
  · obtain ⟨P,hp,hL⟩ := h
    exact le_add_of_le_of_nonneg (pay_large R hn ha hh (lt_of_not_ge hno) (not_not.mp hm) hp hL)
      (by positivity)
  push Not at h
  exact le_add_of_nonneg_of_le ht (pay_small hn ha hl (lt_of_not_ge hno) h)

set_option maxHeartbeats 1600000 in
lemma few_excluded (hd : type_of% @Erdos456.erdos_456.parts.i) (ε D : ℝ)
    (he : 0 < ε) (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, ∀ A : ℝ, log N ≤ D*A → ((excluded N A).card:ℝ) ≤ ε*N := by
  let C := 1+2*Z+100*Z^2
  have he1 := hd.eventually (lt_mem_nhds (show 1-ε/4 < (1:ℝ) by linarith))
  have hlg := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_gt_atTop (D*(8*C/ε)))
  have hone := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).eventually
    (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))
  filter_upwards [he1,hlg,hone,eventually_gt_atTop 0] with N hc hl h1 hn
  intro A hA
  have hn' : (0:ℝ) < N := by positivity
  change 1-ε/4 < (Nat.count (fun n => m n < p n) N:ℝ)/N at hc
  change D*(8*C/ε) < log N at hl
  change 1/(N:ℝ) < ε/4 at h1
  rw [lt_div_iff₀ hn'] at hc
  rw [div_lt_iff₀ hn'] at h1
  let U := (Icc 1 N).filter fun n => ¬ m n < p n
  let S := (range N).filter fun n => m n < p n
  let W := (Icc 1 N).filter fun n => A ≤ 4*noise N n
  have hdis : Disjoint U S := disjoint_left.mpr fun n hu hs =>
    (mem_filter.mp hu).2 (mem_filter.mp hs).2
  have hu : U.card + S.card ≤ N+1 := by
    rw [← card_union_of_disjoint hdis,← card_range (N+1)]
    apply card_le_card
    intro n hx
    rcases mem_union.mp hx with hx|hx
    · exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hx).1).2)
    exact mem_range.mpr ((mem_range.mp (mem_filter.mp hx).1).trans (Nat.lt_succ_self _))
  have huc : (U.card:ℝ) + S.card ≤ N+1 := by exact_mod_cast hu
  rw [Nat.count_eq_card_filter_range] at hc
  change (1-ε/4)*N < (S.card:ℝ) at hc
  have hw : (W.card:ℝ)*A ≤ 4*(C*N) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (fun n hx => (mem_filter.mp hx).2)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun i hi _ => (noise_parts hi).1)).trans (noise_sum N)) (by norm_num)
  have hca := lt_of_mul_lt_mul_left (hl.trans_le hA) hD.le
  rw [div_lt_iff₀ he] at hca
  have hz : 0 < Z := zero_lt_one.trans_le Zpos
  have hcp : 0 < C := by unfold C; positivity
  have hap : 0 < A := pos_of_mul_pos_left (lt_trans (by positivity) hca) he.le
  have hw' : (W.card:ℝ) ≤ ε/2*N := by
    apply le_of_mul_le_mul_right _ hap
    linarith only [hw,mul_lt_mul_of_pos_right hca hn']
  have hsub : excluded N A ⊆ U ∪ W := by
    intro n hx
    obtain ⟨hi,h|h⟩ := mem_filter.mp hx
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  have hcard : ((excluded N A).card:ℝ) ≤ U.card + (W.card:ℝ) :=
    by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith only [hcard,huc,hw',hc,h1]

-- 二阶矩保证基数很小的例外集合无法贡献一半的数对。
set_option maxHeartbeats 1600000 in
lemma excluded_cost {A U : ℝ} {N h : ℕ} (hu : 0 < U) (hn : 0 < N)
    (hh : (h:ℝ) ≤ log N)
    (hc : ((excluded N A).card:ℝ) ≤ (1/(16*U*(1+U*(1280000*Z^6))))*N)
    (ht : (N:ℝ) ≤ U*total N h) :
    (∑ n ∈ excluded N A, hits h n) < total N h / 2 := by
  have hn' : (0:ℝ) < N := by positivity
  have hp : 0 < total N h := pos_of_mul_pos_right (hn'.trans_le ht) hu.le
  have hs : (∑ n ∈ excluded N A, hits h n)^2 ≤
      ((excluded N A).card:ℝ) * (total N h + 1280000*Z^6*N) :=
    sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)).trans
        (diag N h hh)) (by positivity))
  have hl := hc.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have hr := add_le_add_right (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 1280000*Z^6 by positivity)) (total N h)
  have he : (∑ n ∈ excluded N A, hits h n)^2 ≤ (total N h)^2 / 16 := by
    refine hs.trans ((mul_le_mul hl hr (by positivity) (by positivity)).trans_eq ?_)
    field_simp
  nlinarith only [he,hp,sq_pos_of_pos hp]

-- 将各项与数对总数的下界 N/(384*D*J) 直接比较。
set_option maxHeartbeats 1600000 in
lemma small_est {D J H L N W : ℝ}
    (hd : 0 < D) (hj : 0 < J) (hh : 0 < H) (hn : 0 < N)
    (hD : 10000 * 128000000 * Z ≤ D)
    (hl : D * (J*H) ≤ L) (hw : W ≤ 32000000 * Z * H * N * (J*H)) :
    384*(D*J)*(4*W / L^2) ≤ N/8 := by
  have hz : 0 < Z := zero_lt_one.trans_le Zpos
  have h1 := mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 4)
  refine (mul_le_mul_of_nonneg_left
    (div_le_div₀ (by positivity) h1 (pow_pos (by positivity : 0 < D*(J*H)) 2)
      (pow_le_pow_left₀ (by positivity) hl 2)) (by positivity : 0 ≤ 384*(D*J))).trans ?_
  field_simp
  linarith only [hD,hz]

set_option maxHeartbeats 1600000 in
lemma large_est {D J H R C N L Y : ℝ}
    (hd : 0 < D) (hj : 0 < J) (hh : 0 < H) (hr : 0 < R) (hc : 0 < C) (hn : 0 < N)
    (hR : 70000*D^2*BC*C ≤ R) (hJ : 70000*D^2*TC (R^3) ≤ J)
    (hu : L ≤ 7*D*(J*H))
    (hy : Y ≤ (TC (R^3)*H^2/(J*H)^3 + BC/R*H/(J*H)^2 * C)*N*L) :
    384*(D*J)*Y ≤ N/8 := by
  have ht := tcp (pow_pos hr 3)
  have hb := bcp
  refine (mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
    (show 0 ≤ 384*(D*J) by positivity)).trans ?_
  have h1 : 2688*D^2*TC (R^3)/J ≤ 1/16 := by
    rw [div_le_iff₀ hj]; linarith only [hJ,hj]
  have h2 : 2688*D^2*BC*C/R ≤ 1/16 := by
    rw [div_le_iff₀ hr]; linarith only [hR,hr]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (add_le_add h1 h2) hn.le).trans_eq (by ring))
  apply le_of_eq
  field_simp
  <;> ring

set_option maxHeartbeats 1600000 in
lemma impossible {D J R C : ℝ} {N h : ℕ} (hd : 8 ≤ D) (hj : 1 ≤ J)
    (hr : 0 < R) (hc : 0 < C) (hn : 2 ≤ N) (hh : 1 < h)
    (hD : 10000*128000000*Z ≤ D) (hR : 70000*D^2*BC*C ≤ R)
    (hJ : 70000*D^2*TC (R^3) ≤ J)
    (hl : D*(J*h) ≤ log N) (hu : log N ≤ 6*D*(J*h))
    (hdisc : 3*log (↑(2*h*N:ℕ)) ≤ h*log h)
    (hg : (∑ s ∈ Icc 1 N, G s/s) ≤ C*M N)
    (he : ((excluded N (J*h)).card:ℝ) ≤
      (1/(16*(384*(D*J))*(1+(384*(D*J))*(1280000*Z^6))))*N)
    (ht : (N:ℝ) ≤ 384*(D*J)*total N h) : False := by
  have hd' : 0 < D := by linarith
  have hj' : 0 < J := by linarith
  have hn' : (0:ℝ) < N := by positivity
  have hh' : (0:ℝ) < h := by positivity
  have ha := mul_pos hj' hh'
  have ha' : (h:ℝ) ≤ J*h := le_mul_of_one_le_left hh'.le hj
  have hLa : 8*(J*h) ≤ log N := (mul_le_mul_of_nonneg_right hd ha.le).trans hl
  have hL : (h:ℝ) ≤ log N := by linarith
  have hex := excluded_cost (by positivity : 0 < 384*(D*J)) (by omega : 0 < N) hL he ht
  have hx := regular_bound (h := h) R ha ha' hLa
  have hlo := small_est hd' hj' hh' hn' hD hl (light_sum ha N h)
  have hm : M N ≤ 7*D*(J*h) := by
    have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh.le
    unfold M
    linarith only [hu,mul_le_mul_of_nonneg_right hd ha.le,h1,ha']
  have hhi := large_est hd' hj' hh' hr hc hn' hR hJ hm (tally_bound ha hr hh hdisc hg)
  have hp : 0 < 384*(D*J) := by positivity
  linarith only [ht,hn',hlo,hhi,mul_le_mul_of_nonneg_left hx hp.le,mul_lt_mul_of_pos_left hex hp]

-- 取 X = 2^(6*K*h)，N = ⌊X/h⌋。对每个 a 使用模 a 的素数计数下界。
def APinput : Prop := ∀ᶠ X : ℕ in atTop, ∀ Q d : ℕ, ∀ L : ℝ,
    2 ≤ Q → X = Q^6 → 1 ≤ L → 1000*L ≤ Q → log ((X:ℝ)*Q) ≤ L →
    1 ≤ d → d ≤ Q → (d:ℝ) ≤ log X → (X:ℝ) ≤ (P X d).card*d*(8*L)

set_option maxHeartbeats 1600000 in
lemma from_fibers (X N h K : ℕ) (hh : 1 ≤ h)
    (hX : N*h ≤ X) (hX' : X / h ≤ N)
    (hap : ∀ a ∈ B h, (X:ℝ) ≤ (P X a).card * a * (8 * (12*(K*h:ℝ)))) :
    (N:ℝ) ≤ 384*K * total N h := by
  have hXr : (N:ℝ)*h ≤ X := by exact_mod_cast hX
  have hrows (a) (ha : a ∈ B h) : (N:ℝ) ≤ (∑ n ∈ Icc 1 N,hit a n) * (192*(K*h:ℝ)) := by
    obtain ⟨ha1,ha2⟩ := mem_Ioc.mp (mem_filter.mp ha).1
    have ha' : (a:ℝ) ≤ 2*h := by exact_mod_cast ha2
    have cov : P X a ⊆ ((Icc 1 N).filter fun n => (a*n+1).Prime).image (fun n => a*n+1) := by
      intro q hq
      obtain ⟨hq1,hpr,b,hb⟩ := mem_filter.mp hq
      have he : a*b+1=q := by have := hpr.one_lt; omega
      have hp : 1 ≤ b := Nat.pos_of_mul_pos_left (show 0 < a*b by rw [← hb]; exact Nat.sub_pos_of_lt hpr.one_lt)
      have hbb : b ≤ X/h := by
        rw [Nat.le_div_iff_mul_le hh,mul_comm]
        exact (Nat.mul_le_mul_right b ha1.le).trans (by have := (mem_Icc.mp hq1).2; omega)
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hbb.trans hX'⟩,he.symm ▸ hpr⟩,he⟩
    have hcard : ((P X a).card:ℝ) ≤ ∑ n ∈ Icc 1 N,hit a n := by
      unfold hit
      rw [sum_boole]
      exact_mod_cast (card_le_card cov).trans card_image_le
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < h by positivity)
    refine (hXr.trans (hap a ha)).trans ?_
    have he := mul_le_mul_of_nonneg_right (mul_le_mul hcard ha' (by positivity)
      ((Nat.cast_nonneg _).trans hcard)) (show (0:ℝ) ≤ 8*(12*(K*h:ℝ)) by positivity)
    convert he using 1
    ring
  have hsum := sum_le_sum hrows
  rw [sum_const,nsmul_eq_mul,← sum_mul,sum_comm] at hsum
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < h by positivity)
  unfold total hits
  nlinarith only [hsum,mul_le_mul_of_nonneg_right (Bsize h) (Nat.cast_nonneg (α := ℝ) N)]
lemma scale (j : ℕ) (hj : 20 ≤ j) : 12000*j ≤ (2:ℕ)^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

set_option maxHeartbeats 1600000 in
lemma many (he : APinput) (K : ℕ) (hk : 1 ≤ K) (L : ℕ) :
    ∃ N h : ℕ, L ≤ N ∧ 2 ≤ N ∧ 1 < h ∧
      (K:ℝ)*h ≤ log N ∧ log N ≤ 6*((K:ℝ)*h) ∧
      3*log (↑(2*h*N:ℕ)) ≤ h*log h ∧
      (N:ℝ) ≤ 384*K * total N h := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  obtain ⟨h,hh,hlg⟩ := ((eventually_ge_atTop (L+M+20)).and
    ((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop (36*(K:ℝ))))).exists
  change 36*(K:ℝ) ≤ log h at hlg
  let j := K*h
  have hjh : h ≤ j := Nat.le_mul_of_pos_left h hk
  have hj : 20 ≤ j := by omega
  let Q := (2:ℕ)^j
  let X := Q^6
  let N := X/h
  have hq : 12000*j ≤ Q := scale j hj
  have hQ : 2 ≤ Q := by omega
  have hN : Q^2 ≤ N := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < h)]
    exact (Nat.mul_le_mul_left _ (show h ≤ Q by omega)).trans
      (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by decide))
  have hqN := (Nat.le_self_pow (by decide : 2 ≠ 0) Q).trans hN
  have hqX : Q ≤ X := Nat.le_self_pow (by decide) Q
  have hlog : log (Q:ℝ) = j*log 2 := by rw [show Q = 2^j from rfl,Nat.cast_pow,log_pow]; norm_num
  have hxlog : log (X:ℝ) = 6*(j*log 2) := by rw [show X = Q^6 from rfl,Nat.cast_pow,log_pow,hlog]; norm_num
  have hn_eq : N = X/h := rfl
  have hx_eq : X = Q^6 := rfl
  have hj_eq : (j:ℝ) = K*(h:ℝ) := by simp [j]
  clear_value N X Q j
  have hL : (j:ℝ) ≤ log N := by
    have hle := log_le_log (by positivity : (0:ℝ) < (Q:ℝ)^2) (by exact_mod_cast hN : (Q:ℝ)^2 ≤ N)
    rw [log_pow,hlog] at hle
    push_cast at hle
    linarith only [hle,Nat.cast_nonneg (α := ℝ) j,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)]
  have hXu : log X ≤ 6*(j:ℝ) := by
    linarith only [hxlog,Nat.cast_nonneg (α := ℝ) j,
      mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) j)]
  have hNX : N*h ≤ X := by rw [hn_eq]; exact Nat.div_mul_le_self X h
  refine ⟨N,h,by omega,by omega,by omega,by rwa [← hj_eq],?_,?_,?_⟩
  · rw [← hj_eq]
    exact (log_le_log (Nat.cast_pos.mpr (by omega : 0 < N))
      (Nat.cast_le.mpr (by rw [hn_eq]; exact Nat.div_le_self X h))).trans hXu
  · have hle : 2*h*N ≤ X^2 := by
      rw [mul_assoc,mul_comm h N,sq]
      exact Nat.mul_le_mul (by omega) hNX
    have hpos : 0 < h := by omega
    have npos : 0 < N := by omega
    have hb := log_le_log (by positivity : (0:ℝ) < ↑(2*h*N:ℕ)) (Nat.cast_le.mpr hle)
    rw [Nat.cast_pow,log_pow] at hb
    norm_num only [Nat.cast_ofNat] at hb
    linarith only [hb,hXu,hj_eq,mul_le_mul_of_nonneg_right hlg (Nat.cast_nonneg (α := ℝ) h)]
  apply from_fibers X N h K (by omega) hNX hn_eq.ge
  intro a ha
  obtain ⟨ha1,ha2⟩ := mem_Ioc.mp (mem_filter.mp ha).1
  have hr : (20:ℝ) ≤ j := by exact_mod_cast hj
  have hq' : (12000:ℝ)*j ≤ Q := by exact_mod_cast hq
  rw [← hj_eq]
  refine hM X (by omega) Q a _ hQ hx_eq (by linarith only [hr]) (by linarith only [hq']) ?_ (by omega) (by omega) ?_
  · have hx : 0 < X := by omega
    rw [log_mul (by positivity) (by positivity), hxlog,hlog]
    linarith only [Nat.cast_nonneg (α := ℝ) j,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) j)]
  · have he' : (a:ℝ) ≤ 2*j := by exact_mod_cast (by omega : a ≤ 2*j)
    rw [hxlog]
    linarith only [he',Nat.cast_nonneg (α := ℝ) j,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)]

-- 依次选择 D、R 和 J。各参数固定后才令 h 增大。
set_option maxHeartbeats 1600000 in
theorem contradiction_of_density (hap : APinput) : ¬ (type_of% @Erdos456.erdos_456.parts.i) := by
  intro hd
  obtain ⟨C,hc,hg⟩ := avgG
  obtain ⟨D,hD⟩ := exists_nat_gt (8 + 10000*128000000*Z)
  have hz : 0 < Z := zero_lt_one.trans_le Zpos
  have hd8 : (8:ℝ) ≤ D := by linarith
  have hd0 : (0:ℝ) < D := by linarith
  have hbc := bcp
  let R := 1+70000*(D:ℝ)^2*BC*C
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt (1+70000*(D:ℝ)^2*TC (R^3))
  have htc := tcp (pow_pos hr 3)
  have hj1 : (1:ℝ) ≤ J := by
    have hn : 0 ≤ 70000*(D:ℝ)^2*TC (R^3) := by positivity
    linarith
  have hj0 : (0:ℝ) < J := by linarith
  let U := 384*((D:ℝ)*J)
  have hu : 0 < U := by unfold U; positivity
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    (few_excluded hd (1/(16*U*(1+U*(1280000*Z^6)))) (6*D) (by positivity) (by positivity))
  have hk : 1 ≤ D*J := Nat.mul_pos (Nat.cast_pos.mp hd0) (Nat.cast_pos.mp hj0)
  obtain ⟨N,h,hNL,hn,hh,hl,hup,hdisc,ht⟩ := many hap (D*J) hk L
  rw [Nat.cast_mul,mul_assoc] at hl
  rw [Nat.cast_mul,mul_assoc (D:ℝ),← mul_assoc] at hup
  rw [Nat.cast_mul] at ht
  exact impossible hd8 hj1 hr hc hn hh (by linarith only [hD]) (by unfold R; linarith)
    (by linarith only [hJ]) hl hup hdisc (hg N hn) (hL N hNL (J*(h:ℝ)) hup) ht

-- 用已证明的 Siegel–Walfisz 估计和素数幂误差界给出所需的等差数列估计。
lemma supplied : APinput := by
  unfold APinput
  filter_upwards [small_error] with X hX
  intro Q d L hq he hl hL hlog hd hdq hdl
  exact ap_lower hq he hl hL hlog hd hdq (hX d hd hdl)
end
end RatioCount

theorem OMA.disproof : ¬ (type_of% @Erdos456.erdos_456.parts.i) :=
  RatioCount.contradiction_of_density RatioCount.supplied
