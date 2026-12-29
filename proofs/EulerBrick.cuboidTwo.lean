import FormalConjectures.Wikipedia.EulerBrick
import Mathlib

/-! # 第二立方体猜想

先用有理代换把五次式归约到圆上的参数族。一次因子由平方等差数列的
无限下降排除。对于二次因子，在四次域中判定平方类，再构造新的
二次因子，用二进赋值的递推排除三个剩余的同余分支。

令 F = (X - 1)(X⁴ + 2X³ - 2X - 2)。在分母为奇数的有理数环 R 中，
Pt a b 表示 G = X² + 8(aX + b) 整除某个 F - 2V²。下降所需的关键
平方根是 X²G 在 R[X]/(F) 中形如 X² + 4ρ 的平方根。求值于 1 和
四次因子的根 θ 后分别构造它，再用 CuboidCRT.assemble 拼回。

四次域中，只有 2 和 43 上的两个指定素理想可能出现奇赋值。
主理想性和单位秩给出 32 个平方类的上界。CuboidClasses.exhaustive
用模 4 的坐标约束区分这些类，CuboidExtract.extract 选定平方根的符号。

CuboidClosed.closed 把平方根转化为新的 Pt。CuboidStep.diagonal 和
CuboidStep.vertical 迭代整除性，最后由 CuboidBranch.quad 排除二次因子。
-/

noncomputable section

section
/- # 第二立方体猜想的五次多项式归约 -/

open Polynomial IntermediateField
open scoped IntermediateField

namespace CuboidReduction

/-- 以长度平方为变量的五次多项式，两个参数均已取平方。 -/
def P (a b : ℚ) : ℚ[X] :=
  X ^ 5 + C ((2*b+a)*(3*b-2*a))*X^4
  + C (b^4+10*a*b^3+4*a^2*b^2-14*a^3*b+a^4)*X^3
  - C (a*b*(b^4-14*a*b^3+4*a^2*b^2+10*a^3*b+a^4))*X^2
  - C ((a*b)^3*(b+2*a)*(-2*b+3*a))*X - C ((a*b)^5)

def pval (a b x : ℝ) : ℝ :=
  x^5 + ((2*b+a)*(3*b-2*a))*x^4
  + (b^4+10*a*b^3+4*a^2*b^2-14*a^3*b+a^4)*x^3
  - (a*b*(b^4-14*a*b^3+4*a^2*b^2+10*a^3*b+a^4))*x^2
  - ((a*b)^3*(b+2*a)*(-2*b+3*a))*x - (a*b)^5

lemma p_eval (a b : ℚ) (x : ℝ) : aeval x (P a b) = pval a b x := by
  simp [P, pval]

def fiber (w : ℚ) : ℚ[X] :=
  X^5 + X^4 - C 2 * X^3 - C 2 * X^2 + C (2*w^2)

lemma negative_root (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    ∃ x : ℝ, x < 0 ∧ pval a b x = 0 ∧ (x+a^2)*(x+b^2) ≠ 0 := by
  have h₁ : pval a b (-b^2) = 4*b^5*(a-b)^4*(a+b) := by unfold pval; ring
  have h₂ : pval a b (-a^2) = -4*a^5*(a-b)^4*(a+b) := by unfold pval; ring
  have h₃ : pval a b 0 = -(a*b)^5 := by unfold pval; ring
  have hn : a - b ≠ 0 := sub_ne_zero.mpr hne
  have lo : pval a b 0 < 0 := by rw [h₃]; exact neg_neg_of_pos (by positivity)
  have hi : 0 < pval a b (-b^2) := by rw [h₁]; positivity
  have hc : Continuous (pval a b) := by unfold pval; fun_prop
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' (neg_nonpos.mpr (sq_nonneg b))
    hc.continuousOn (Set.mem_Icc.mpr ⟨lo.le, hi.le⟩)
  refine ⟨x, lt_of_le_of_ne hx.2 ?_, he, mul_ne_zero ?_ ?_⟩
  · rintro rfl
    exact lo.ne he
  · intro h
    rw [show x = -a^2 by linarith, h₂] at he
    exact (by positivity : -4*a^5*(a-b)^4*(a+b) ≠ 0) he
  · intro h
    rw [show x = -b^2 by linarith] at he
    exact hi.ne' he

lemma comp_square {K : Type} [Field K] [Algebra K ℝ] {f : K[X]} (hm : f.Monic) (hi : Irreducible f)
    {x : ℝ} (hx : x < 0) (hr : aeval x f = 0) :
    Irreducible (f.comp (X^2)) := by
  apply irreducible_comp hm (monic_X_pow 2) hi
  intro E _ _ y hy
  rw [Polynomial.map_pow, map_X]
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  have hyi : IsIntegral K y := ⟨f, hm, hy ▸ minpoly.aeval K y⟩
  have hxy : aeval x (minpoly K (adjoin.powerBasis hyi).gen) = 0 := by
    rw [adjoin.powerBasis_gen, minpoly_gen, hy, hr]
  intro z hz
  have e := congrArg ((adjoin.powerBasis hyi).lift x hxy) hz
  rw [map_pow, ← adjoin.powerBasis_gen hyi, PowerBasis.lift_gen] at e
  exact hx.not_ge (e ▸ sq_nonneg ((adjoin.powerBasis hyi).lift x hxy z))

lemma transport {f g : ℚ[X]} (hm : f.Monic) (hg : g.Monic) (hi : Irreducible g)
    (hd : f.natDegree ≤ g.natDegree) {x t : ℝ} (hr : aeval x f = 0)
    (ht : aeval t g = 0) (hmem : t ∈ ℚ⟮x⟯) : Irreducible f := by
  have ix : IsIntegral ℚ x := ⟨f, hm, hr⟩
  have it : IsIntegral ℚ t := ⟨g, hg, ht⟩
  have := adjoin.finiteDimensional ix
  have hle : ℚ⟮t⟯ ≤ ℚ⟮x⟯ := adjoin_simple_le_iff.mpr hmem
  have hl := IntermediateField.finrank_le_of_le_right hle
  rw [adjoin.finrank it, adjoin.finrank ix, ← minpoly.eq_of_irreducible_of_monic hi ht hg] at hl
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic ix) hm
    (minpoly.dvd ℚ x hr) (hd.trans hl)).symm ▸ minpoly.irreducible ix


-- Asiryan, arXiv:2610.25319, §5. 变量 t = 1 - 2z，可省去对参数的归一化。
set_option maxHeartbeats 2000000 in
lemma change_var (a b x : ℝ) (h : 0 ≤ a*b) (hr : pval a b x = 0)
    (hd : (x+a^2)*(x+b^2) ≠ 0) (hs : a+b ≠ 0) :
    let t := 1 - 2*x*(a-b)^2/((x+a^2)*(x+b^2))
    t^5 + t^4 - 2*t^3 - 2*t^2 + 2*(2*Real.sqrt (a*b)/(a+b))^2 = 0 := by
    dsimp only
    have hd' := mul_ne_zero_iff.mp hd
    rw [div_pow (2*Real.sqrt _) (a+b) 2, mul_pow 2 (Real.sqrt _), Real.sq_sqrt h]
    field_simp [hd'.1, hd'.2]
    unfold pval at hr
    linear_combination (norm := (unfold pval; ring)) -2*(a-b)^2*pval b a x * hr


theorem from_fiber {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (h : Irreducible (fiber (2*a*b/(a^2+b^2)))) :
    Irreducible ((P (a^2) (b^2)).comp (X^2)) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hn : (a : ℝ)^2 ≠ (b : ℝ)^2 := by
    have h' : (a : ℝ) ≠ b := by exact_mod_cast hne
    intro he
    exact (mul_ne_zero (sub_ne_zero.mpr h') (by positivity : (a:ℝ)+b ≠ 0)) (by nlinarith)
  obtain ⟨x,hx,hr,hd⟩ := negative_root ((a : ℝ)^2) ((b : ℝ)^2)
    (by positivity) (by positivity) hn
  have hp : aeval x (P (a^2) (b^2)) = 0 := by simpa [p_eval] using hr
  have hm : (P (a^2) (b^2)).Monic := by unfold P; monicity!
  apply comp_square hm _ hx hp
  let t := 1-2*x*((a : ℝ)^2-b^2)^2/((x+((a : ℝ)^2)^2)*(x+((b : ℝ)^2)^2))
  have ht : aeval t (fiber (2*a*b/(a^2+b^2))) = 0 := by
    have he := change_var _ _ _ (by positivity) hr hd (by positivity)
    rw [← mul_pow, Real.sqrt_sq (by positivity : 0 ≤ (a:ℝ)*b), ← mul_assoc] at he
    simpa [fiber, t] using he
  refine transport hm (by unfold fiber; monicity!) h ?_ hp ht ?_
  · have h₁ : (P (a^2) (b^2)).natDegree = 5 := by unfold P; compute_degree!
    have h₂ : (fiber (2*a*b/(a^2+b^2))).natDegree = 5 := by unfold fiber; compute_degree!
    exact le_of_eq (h₁.trans h₂.symm)
  · have h₁ : (a : ℝ) ∈ ℚ⟮x⟯ := by exact IntermediateField.algebraMap_mem _ _
    have h₂ : (b : ℝ) ∈ ℚ⟮x⟯ := by exact IntermediateField.algebraMap_mem _ _
    have hx' : x ∈ ℚ⟮x⟯ := mem_adjoin_simple_self _ _
    exact sub_mem (one_mem _) (div_mem (mul_mem (mul_mem (by norm_num) hx')
      (pow_mem (sub_mem (pow_mem h₁ _) (pow_mem h₂ _)) _))
      (mul_mem (add_mem hx' (pow_mem (pow_mem h₁ _) _)) (add_mem hx' (pow_mem (pow_mem h₂ _) _))))


def A (u t : ℚ) := t^2-3*t*u^2+2*t*u+2*t+u^4-u^3-2*u^2+2*u
def B (u t : ℚ) := -2*t^2*u+t^2+t*u^3-t*u^2-2*t*u+2*t

lemma quadratic_remainder {u t w : ℚ}
    (h : X^2 + (C u*X + C t) ∣ fiber w) : A u t = 0 ∧ B u t + 2*w^2 = 0 := by
  let q : ℚ[X] := X^3+C (1-u)*X^2+C (-t+u^2-u-2)*X+C (2*t*u-t-u^3+u^2+2*u-2)
  let r : ℚ[X] := C (A u t)*X + C (B u t + 2*w^2)
  have he : fiber w = (X^2 + (C u*X + C t))*q + r := by
    unfold q r A B fiber
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
    ring
  have hr : X^2 + (C u*X + C t) ∣ r := by
    rw [he] at h
    exact (dvd_add_right (dvd_mul_right _ q)).mp h
  have hz : r = 0 := by
    by_contra hn
    have hd := natDegree_le_of_dvd hr hn
    have he' : (X^2 + (C u*X + C t)).natDegree = 2 := by compute_degree!
    have hl : r.natDegree ≤ 1 := natDegree_linear_le
    omega
  have h₁ := congrArg (fun f : ℚ[X] ↦ f.coeff 1) hz
  have h₀ := congrArg (fun f : ℚ[X] ↦ f.coeff 0) hz
  constructor
  · simpa only [r, coeff_add, coeff_C_mul_X, coeff_C, coeff_zero, if_true, one_ne_zero, if_false, add_zero] using h₁
  · simpa only [r, coeff_add, coeff_C_mul_X, coeff_C_zero, coeff_zero, zero_ne_one, if_false, zero_add] using h₀

lemma fiber_irred (w : ℚ)
    (lin : ∀ x : ℚ, x^5 + x^4 - 2*x^3 - 2*x^2 + 2*w^2 ≠ 0)
    (quad : ∀ u t : ℚ, A u t = 0 → B u t + 2*w^2 ≠ 0) :
    Irreducible (fiber w) := by
  have hm : (fiber w).Monic := by unfold fiber; monicity!
  have hd : (fiber w).natDegree = 5 := by unfold fiber; compute_degree!
  rw [hm.irreducible_iff_natDegree']
  refine ⟨fun e ↦ by simp [e] at hd, ?_⟩
  intro f g _ hg he hdeg
  rw [Finset.mem_Ioc, hd] at hdeg
  rcases (show g.natDegree = 1 ∨ g.natDegree = 2 by omega) with h₁ | h₂
  · apply lin (-g.coeff 0)
    have hz : eval (-g.coeff 0) (fiber w) = 0 := by
      rw [← he, eval_mul, hg.eq_X_add_C h₁]
      simp
    simpa [fiber] using hz
  · have hm' : g.IsMonicOfDegree 2 := ⟨h₂, hg⟩
    obtain ⟨q,hq,hq'⟩ := hm'.exists_natDegree_lt (by decide)
    obtain ⟨u,t,hu⟩ := exists_eq_X_add_C_of_natDegree_le_one (p := q) (by omega)
    have hdvd : X^2 + (C u*X + C t) ∣ fiber w := by
      rw [← hu, ← hq, ← he]
      exact dvd_mul_left _ _
    exact quad u t (quadratic_remainder hdvd).1 (quadratic_remainder hdvd).2

set_option maxHeartbeats 800000 in
lemma to_int (a b : ℤ)
    (h : Irreducible ((P ((a:ℚ)^2) ((b:ℚ)^2)).comp (X^2))) :
    EulerBrick.CuboidTwoFor a b := by
  unfold EulerBrick.CuboidTwoFor
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (Monic.isPrimitive (by monicity!))).mpr
  convert h using 1
  simp only [P, add_comp, sub_comp, mul_comp, pow_comp, X_comp, C_comp, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
    Int.coe_castRingHom]
  push_cast
  simp only [map_sub, map_mul, map_add, map_pow, map_neg, map_ofNat]
  ring

theorem reduction
    (lin : ∀ v w : ℚ, v ≠ 0 → w ≠ 0 → v^2+w^2 = 1 →
      ∀ x : ℚ, x^5 + x^4 - 2*x^3 - 2*x^2 + 2*w^2 ≠ 0)
    (quad : ∀ v w : ℚ, v ≠ 0 → w ≠ 0 → v^2+w^2 = 1 →
      ∀ u t : ℚ, A u t = 0 → B u t + 2*w^2 ≠ 0) :
    type_of% @EulerBrick.cuboidTwo := by
  intro a b _ ha hb hn
  have h₁ : 0 < (a:ℚ) := by exact_mod_cast ha
  have h₂ : 0 < (b:ℚ) := by exact_mod_cast hb
  have h₃ : (a:ℚ) ≠ b := by exact_mod_cast hn
  let v := ((a:ℚ)^2-b^2)/(a^2+b^2)
  let w := 2*(a:ℚ)*b/(a^2+b^2)
  have hv : v ≠ 0 := by
    apply div_ne_zero _ (by positivity)
    rw [sq_sub_sq]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr h₃)
  have hw : w ≠ 0 := by unfold w; positivity
  have h : v^2+w^2 = 1 := by unfold v w; field_simp; ring
  apply to_int
  push_cast
  exact from_fiber h₁ h₂ h₃ (fiber_irred w (lin v w hv hw h) (quad v w hv hw h))

end CuboidReduction
end

section
/- 非零有理平方不能作为三个有理平方的公差：最小斜边下降证明。 -/

namespace CuboidTriangle

-- 正整数直角三角形，面积是非零有理数的平方。
def SquareTriangle (a b c : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧
    ∃ r : ℚ, r ≠ 0 ∧ (a : ℚ) * b = 2 * r ^ 2

def Minimal (a b c : ℤ) : Prop :=
  SquareTriangle a b c ∧
    ∀ a' b' c', SquareTriangle a' b' c' → c.natAbs ≤ c'.natAbs

theorem exists_minimal {a b c : ℤ} (h : SquareTriangle a b c) :
    ∃ a' b' c', Minimal a' b' c' := by
  classical
  have hex : ∃ k : ℕ, ∃ a b c : ℤ, SquareTriangle a b c ∧ c.natAbs = k :=
    ⟨c.natAbs, a, b, c, h, rfl⟩
  obtain ⟨a', b', c', ht, he⟩ := Nat.find_spec hex
  refine ⟨a', b', c', ht, ?_⟩
  intro a₁ b₁ c₁ h₁
  rw [he]
  exact Nat.find_min' hex ⟨a₁, b₁, c₁, h₁, rfl⟩

theorem minimal_comm {a b c : ℤ} (h : Minimal a b c) : Minimal b a c := by
  refine ⟨⟨h.1.2.1, h.1.1, h.1.2.2.1, ?_, ?_⟩, h.2⟩
  · nlinarith [h.1.2.2.2.1]
  · obtain ⟨r, hr, he⟩ := h.1.2.2.2.2
    exact ⟨r, hr, by simpa [mul_comm] using he⟩

theorem coprime_of_minimal {a b c : ℤ} (h : Minimal a b c) :
    Int.gcd a b = 1 := by
  by_contra hab
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hab
  obtain ⟨a₁, ha⟩ := Int.natCast_dvd.mpr hpa
  obtain ⟨b₁, hb⟩ := Int.natCast_dvd.mpr hpb
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  have hpc : (p : ℤ) ∣ c := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← h.1.2.2.2.1, ha, hb]
    exact ⟨a₁ ^ 2 + b₁ ^ 2, by ring⟩
  obtain ⟨c₁, hc⟩ := hpc
  have ha₁ : 0 < a₁ := by nlinarith [h.1.1]
  have hb₁ : 0 < b₁ := by nlinarith [h.1.2.1]
  have hc₁ : 0 < c₁ := by nlinarith [h.1.2.2.1]
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ht : SquareTriangle a₁ b₁ c₁ := by
    refine ⟨ha₁, hb₁, hc₁, ?_, ?_⟩
    · have he := h.1.2.2.2.1
      rw [ha, hb, hc] at he
      have he' : (p : ℤ) ^ 2 * (a₁ ^ 2 + b₁ ^ 2) = p ^ 2 * c₁ ^ 2 := by
        nlinarith [he]
      exact (mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hp0))) he'
    · obtain ⟨r, hr, he⟩ := h.1.2.2.2.2
      refine ⟨r / p, div_ne_zero hr hpq, ?_⟩
      rw [ha, hb] at he
      push_cast at he
      field_simp
      nlinarith [he]
  have hle := h.2 a₁ b₁ c₁ ht
  have hlt : c₁.natAbs < c.natAbs := by
    apply Int.ofNat_lt.mp
    rw [← Int.eq_natAbs_of_nonneg (le_of_lt hc₁),
      ← Int.eq_natAbs_of_nonneg (le_of_lt h.1.2.2.1), hc]
    nlinarith
  omega

theorem exists_odd_minimal {a b c : ℤ} (h : SquareTriangle a b c) :
    ∃ a' b' c', Minimal a' b' c' ∧ a' % 2 = 1 := by
  obtain ⟨a', b', c', ht⟩ := exists_minimal h
  rcases Int.emod_two_eq_zero_or_one a' with ha | ha
  · rcases Int.emod_two_eq_zero_or_one b' with hb | hb
    · have hd : (2 : ℤ) ∣ (Int.gcd a' b' : ℤ) :=
        Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero ha) (Int.dvd_of_emod_eq_zero hb)
      rw [coprime_of_minimal ht] at hd
      norm_num at hd
    · exact ⟨b', a', c', minimal_comm ht, hb⟩
  · exact ⟨a', b', c', ht, ha⟩

-- 互素整数的乘积若为有理平方，则正因子自身是整数平方。
theorem positive_square_factor {a b : ℤ} (ha : 0 < a) (hab : IsCoprime a b)
    (hs : IsSquare ((a * b : ℤ) : ℚ)) : ∃ u : ℤ, 0 < u ∧ a = u ^ 2 := by
  obtain ⟨t, ht⟩ := Rat.isSquare_intCast_iff.mp hs
  obtain ⟨u, hu | hu⟩ := Int.sq_of_isCoprime hab (by simpa [sq] using ht)
  · refine ⟨|u|, ?_, ?_⟩
    · exact abs_pos.mpr (by intro he; simp [he] at hu; omega)
    · simpa using hu
  · nlinarith [sq_nonneg u]

theorem coprime_sum_difference {m n : ℤ} (h : IsCoprime m n)
    (hp : m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0) :
    IsCoprime (m + n) (m - n) := by
  have ho : (m + n) % 2 = 1 := by rcases hp with hp | hp <;> omega
  have htwo : IsCoprime (m + n) 2 := by
    refine ⟨1, -((m + n) / 2), ?_⟩
    omega
  have hn : IsCoprime (m + n) n := by simpa using h.add_mul_right_left 1
  have hh := (htwo.mul_right hn).neg_right.add_mul_right_right 1
  have he : -(2 * n) + 1 * (m + n) = m - n := by ring
  rw [he] at hh
  exact hh

theorem not_minimal {a b c : ℤ} (h : Minimal a b c) (haodd : a % 2 = 1) : False := by
  have hcp := coprime_of_minimal h
  have hpy : PythagoreanTriple a b c := by
    simpa [PythagoreanTriple, sq] using h.1.2.2.2.1
  obtain ⟨m, n, ha, hb, hc, hmn, hpar, hm0⟩ :=
    hpy.coprime_classification' hcp haodd h.1.2.2.1
  have hm : 0 < m := by
    by_contra hh
    have : m = 0 := by omega
    rw [this] at hb
    nlinarith [h.1.2.1]
  have hn : 0 < n := by nlinarith [h.1.2.1]
  have hnm : n < m := by nlinarith [h.1.1]
  have hmncp : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hmn
  have hamn : IsCoprime a (m * n) := by
    have hh := Int.isCoprime_iff_gcd_eq_one.mpr hcp
    rw [hb, mul_assoc] at hh
    exact hh.of_mul_right_right
  obtain ⟨r, hr, harea⟩ := h.1.2.2.2.2
  have hsquare : IsSquare ((a * (m * n) : ℤ) : ℚ) := by
    refine ⟨r, ?_⟩
    rw [hb] at harea
    push_cast at harea ⊢
    nlinarith [harea]
  obtain ⟨t, htpos, ht⟩ := positive_square_factor h.1.1 hamn hsquare
  have hmnpos : 0 < m * n := mul_pos hm hn
  have hsquare' : IsSquare (((m * n) * a : ℤ) : ℚ) := by
    simpa [mul_comm] using hsquare
  obtain ⟨d, hdpos, hd⟩ := positive_square_factor hmnpos hamn.symm hsquare'
  have hmnsq : IsSquare ((m * n : ℤ) : ℚ) := by
    refine ⟨(d : ℚ), ?_⟩
    exact_mod_cast (by simpa [sq] using hd : m * n = d * d)
  obtain ⟨u, hu, hmu⟩ := positive_square_factor hm hmncp hmnsq
  obtain ⟨v, hv, hnv⟩ := positive_square_factor hn hmncp.symm (by
    simpa [mul_comm] using hmnsq)
  have hsumdiff := coprime_sum_difference hmncp hpar
  have hsd : (m + n) * (m - n) = t ^ 2 := by nlinarith [ha, ht]
  have hsdsq : IsSquare (((m + n) * (m - n) : ℤ) : ℚ) := by
    refine ⟨(t : ℚ), ?_⟩
    exact_mod_cast (by simpa [sq] using hsd : (m + n) * (m - n) = t * t)
  obtain ⟨w, hw, hmw⟩ := positive_square_factor (by omega : 0 < m + n) hsumdiff hsdsq
  obtain ⟨z, hz, hmz⟩ := positive_square_factor (by omega : 0 < m - n) hsumdiff.symm (by
    simpa [mul_comm] using hsdsq)
  have hzw : z < w := by nlinarith
  have hnew : SquareTriangle (w + z) (w - z) (2 * u) := by
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · nlinarith [hmw, hmz, hmu]
    · refine ⟨(v : ℚ), by exact_mod_cast (ne_of_gt hv), ?_⟩
      have he : (w + z) * (w - z) = 2 * v ^ 2 := by nlinarith [hmw, hmz, hnv]
      exact_mod_cast he
  have hsmall : (2 * u).natAbs < c.natAbs := by
    apply Int.ofNat_lt.mp
    rw [← Int.eq_natAbs_of_nonneg (by omega : 0 ≤ 2 * u),
      ← Int.eq_natAbs_of_nonneg (le_of_lt h.1.2.2.1), hc]
    have hmm : 0 ≤ m * (m - 2) := mul_nonneg (le_of_lt hm) (by omega)
    have hn2 : 1 ≤ n ^ 2 := by nlinarith
    nlinarith [Int.le_self_sq u]
  exact (not_le_of_gt hsmall) (h.2 _ _ _ hnew)

theorem no_square_triangle {a b c : ℤ} (h : SquareTriangle a b c) : False := by
  obtain ⟨a', b', c', hm, ho⟩ := exists_odd_minimal h
  exact not_minimal hm ho

theorem no_square_progression {s x q : ℚ} (hs : s ≠ 0)
    (hx : x ^ 2 = 1 - s ^ 2) (hq : q ^ 2 = 1 + s ^ 2) : False := by
  let d : ℤ := (q.den : ℤ) * x.den
  let A : ℤ := q.num * x.den + x.num * q.den
  let B : ℤ := q.num * x.den - x.num * q.den
  have hd : 0 < d := by dsimp [d]; positivity
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  have hqd : q * (q.den : ℚ) = q.num :=
    (eq_div_iff (by exact_mod_cast q.den_ne_zero)).mp q.num_div_den.symm
  have hxd : x * (x.den : ℚ) = x.num :=
    (eq_div_iff (by exact_mod_cast x.den_ne_zero)).mp x.num_div_den.symm
  have hA : (A : ℚ) = (q + x) * d := by
    dsimp [A, d]
    push_cast
    linear_combination -(x.den : ℚ) * hqd - (q.den : ℚ) * hxd
  have hB : (B : ℚ) = (q - x) * d := by
    dsimp [B, d]
    push_cast
    linear_combination -(x.den : ℚ) * hqd + (q.den : ℚ) * hxd
  have hpy : (A : ℚ) ^ 2 + (B : ℚ) ^ 2 = (2 * (d : ℚ)) ^ 2 := by
    rw [hA, hB]
    linear_combination 2 * (d : ℚ) ^ 2 * hx + 2 * (d : ℚ) ^ 2 * hq
  have harea : (A : ℚ) * B = 2 * (s * d) ^ 2 := by
    rw [hA, hB]
    linear_combination (d : ℚ) ^ 2 * hq - (d : ℚ) ^ 2 * hx
  have hp : (0 : ℚ) < (A : ℚ) * B := by
    rw [harea]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero hs hdq))
  have hpint : 0 < A * B := by exact_mod_cast hp
  have hA0 : A ≠ 0 := by intro he; simp [he] at hpint
  have hB0 : B ≠ 0 := by intro he; simp [he] at hpint
  apply no_square_triangle (a := |A|) (b := |B|) (c := 2 * d)
  refine ⟨abs_pos.mpr hA0, abs_pos.mpr hB0, by omega, ?_, ?_⟩
  · have he : A ^ 2 + B ^ 2 = (2 * d) ^ 2 := by exact_mod_cast hpy
    simpa only [sq_abs] using he
  · refine ⟨s * d, mul_ne_zero hs hdq, ?_⟩
    have he : |A| * |B| = A * B := by rw [← abs_mul, abs_of_pos hpint]
    calc
      (|A| : ℤ) * (|B| : ℤ) = ((A * B : ℤ) : ℚ) := by exact_mod_cast he
      _ = 2 * (s * d) ^ 2 := by simpa using harea

end CuboidTriangle
end

section
namespace CuboidLinear

/-- 清分母，将整数版费马四次幂定理用于有理数。 -/
theorem not_fermat_42_rat {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ^ 4 + b ^ 4 ≠ c ^ 2 := by
  intro h
  have had : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
  have hbd : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_nz
  have hcd : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
  let A : ℤ := a.num * b.den * c.den
  let B : ℤ := b.num * a.den * c.den
  let C : ℤ := c.num * a.den ^ 2 * b.den ^ 2 * c.den
  have hA : A ≠ 0 := by
    dsimp [A]
    exact mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr ha)
      (by exact_mod_cast b.den_nz)) (by exact_mod_cast c.den_nz)
  have hB : B ≠ 0 := by
    dsimp [B]
    exact mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr hb)
      (by exact_mod_cast a.den_nz)) (by exact_mod_cast c.den_nz)
  apply not_fermat_42 hA hB
  have he : (A : ℚ)^4 + (B : ℚ)^4 = (C : ℚ)^2 := by
    dsimp [A, B, C]
    push_cast
    rw [← Rat.num_div_den a, ← Rat.num_div_den b, ← Rat.num_div_den c] at h
    field_simp at h
    linear_combination (c.den : ℚ)^2 * h
  exact_mod_cast he

/-- 三平方成等差且公差为非零平方的一半时的矛盾。 -/
theorem no_half_square_progression {x c d : ℚ} (hx : x ≠ 0)
    (hc : c^2 = 1-x^2) (hd : d^2 = 1-x^2/2) : False := by
  have h₁ : 1+c ≠ 0 := by
    intro h
    have : x^2 = 0 := by nlinarith
    exact hx (sq_eq_zero_iff.mp this)
  apply not_fermat_42_rat h₁ hx (c := 2*d*(1+c))
  linear_combination (x^2 + c^2 + 4*c + 3) * hc - 4*(1+c)^2 * hd

/-- 偶数分支提取平方因子后得到矛盾。 -/
theorem even_square_obstruction {x a b d : ℚ} (hx : x ≠ 0)
    (ha : a^2 = 1+x) (hb : b^2 = 1-x)
    (hd : d^2 = 1-x^2/2) : False := by
  apply no_half_square_progression hx (c := a*b) (d := d) _ hd
  linear_combination b^2 * ha + (1+x)*hb

/-- 根等式给出的两条乘积等式。 -/
theorem root_identities {v w x : ℚ} (hc : v^2+w^2 = 1)
    (hr : x^5+x^4-2*x^3-2*x^2+2*w^2 = 0) :
    (1+x)*x^2*(2-x^2) = 2*w^2 ∧
    (x-1)*(x^4+2*x^3-2*x-2) = 2*v^2 := by
  constructor
  · linear_combination -hr
  · linear_combination hr - 2*hc

/-- 非退化参数排除根 0、1、-1。 -/
theorem root_nondegenerate {v w x : ℚ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hc : v^2+w^2 = 1)
    (hr : x^5+x^4-2*x^3-2*x^2+2*w^2 = 0) :
    x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 := by
  have hvp := sq_pos_of_ne_zero hv
  have hwp := sq_pos_of_ne_zero hw
  constructor
  · rintro rfl
    norm_num at hr
    nlinarith
  constructor
  · rintro rfl
    norm_num at hr
    nlinarith
  · rintro rfl
    norm_num at hr
    nlinarith

lemma pow_mod (a n : ℤ) (k : ℕ) : a^k % n = (a % n)^k % n := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ, Int.mul_emod, ih, Int.emod_emod]

lemma sq_mod_four (a : ℤ) : a^2 % 4 = 0 ∨ a^2 % 4 = 1 := by
  have h₁ := Int.emod_nonneg a (by norm_num : (4 : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 4)
  interval_cases h : a % 4 <;> norm_num [pow_mod, h]

lemma sq_mod_eight (a : ℤ) : a^2 % 8 = 0 ∨ a^2 % 8 = 1 ∨ a^2 % 8 = 4 := by
  have h₁ := Int.emod_nonneg a (by norm_num : (8 : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 8)
  interval_cases h : a % 8 <;> norm_num [pow_mod, h]

lemma odd_sq_mod_eight {a : ℤ} (ha : a % 2 = 1) : a^2 % 8 = 1 := by
  have h₁ := Int.emod_nonneg a (by norm_num : (8 : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 8)
  interval_cases h : a % 8 <;> norm_num [pow_mod, h] <;> omega

lemma coprime_parity {m n : ℤ} (hc : IsCoprime m n) (hn : n % 2 = 0) :
    m % 2 = 1 := by
  by_contra h
  have hm : m % 2 = 0 := by omega
  obtain ⟨a,b,h⟩ := hc
  have he := congrArg (fun z : ℤ => z % 2) h
  norm_num [Int.add_emod, Int.mul_emod, hm, hn] at he

lemma int_square_of_rat {a : ℤ} {q : ℚ} (h : q^2 = a) : ∃ z : ℤ, a = z^2 := by
  have hs : IsSquare (a : ℚ) := ⟨q, by nlinarith [h]⟩
  obtain ⟨z,hz⟩ := Rat.isSquare_intCast_iff.mp hs
  exact ⟨z, by simpa [pow_two] using hz⟩

lemma signed_square {a b : ℤ} (hc : IsCoprime a b)
    (hs : IsSquare ((a*b : ℤ) : ℚ)) : ∃ z : ℤ, a = z^2 ∨ a = -z^2 := by
  obtain ⟨z,hz⟩ := Rat.isSquare_intCast_iff.mp hs
  exact Int.sq_of_isCoprime hc (by simpa [pow_two] using hz)

lemma circle_den_odd {v w : ℚ} (hc : v^2+w^2=1) : (w.den : ℤ) % 2 = 1 := by
  have hd : (w.den : ℚ) ≠ 0 := by exact_mod_cast w.den_nz
  have he : (v * w.den)^2 = ((w.den : ℤ)^2-w.num^2 : ℤ) := by
    push_cast
    rw [← Rat.num_div_den w] at hc
    field_simp at hc
    nlinarith [hc]
  obtain ⟨z,hz⟩ := int_square_of_rat he
  by_contra h
  have hn : (w.den : ℤ) % 2 = 0 := by omega
  have hm := coprime_parity (Rat.isCoprime_num_den w) hn
  have hns : (w.den : ℤ)^2 % 4 = 0 := by
    have h₁ := Int.emod_nonneg (w.den : ℤ) (by norm_num : (4 : ℤ) ≠ 0)
    have h₂ := Int.emod_lt_of_pos (w.den : ℤ) (by norm_num : (0 : ℤ) < 4)
    interval_cases h : (w.den : ℤ) % 4 <;> norm_num [pow_mod,h] <;> omega
  have hms : w.num^2 % 4 = 1 := by
    have h₁ := Int.emod_nonneg w.num (by norm_num : (4 : ℤ) ≠ 0)
    have h₂ := Int.emod_lt_of_pos w.num (by norm_num : (0 : ℤ) < 4)
    interval_cases h : w.num % 4 <;> norm_num [pow_mod,h] <;> omega
  have he := congrArg (fun z : ℤ => z % 4) hz
  rw [Int.sub_emod, hns, hms] at he
  have := sq_mod_four z
  norm_num at he
  omega

lemma root_den_odd {v w x : ℚ} (hc : v^2+w^2=1)
    (hr : x^5+x^4-2*x^3-2*x^2+2*w^2=0) : (x.den : ℤ) % 2 = 1 := by
  have hw := circle_den_odd hc
  have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hwd : (w.den : ℚ) ≠ 0 := by exact_mod_cast w.den_nz
  have hi : x.num^5*(w.den : ℤ)^2 + x.num^4*x.den*w.den^2 -
      2*x.num^3*x.den^2*w.den^2 - 2*x.num^2*x.den^3*w.den^2 +
      2*w.num^2*x.den^5 = 0 := by
    have hq : (x.num : ℚ)^5*(w.den : ℚ)^2 + x.num^4*x.den*w.den^2 -
        2*x.num^3*x.den^2*w.den^2 - 2*x.num^2*x.den^3*w.den^2 +
        2*w.num^2*x.den^5 = 0 := by
      rw [← Rat.num_div_den x, ← Rat.num_div_den w] at hr
      field_simp at hr
      linear_combination hr
    exact_mod_cast hq
  by_contra h
  have hn : (x.den : ℤ) % 2 = 0 := by omega
  have hm := coprime_parity (Rat.isCoprime_num_den x) hn
  have he := congrArg (fun z : ℤ => z % 2) hi
  norm_num [Int.add_emod, Int.sub_emod, Int.mul_emod, pow_mod, hm, hn, hw] at he

lemma coprime_shift {a b c k : ℤ} (h : IsCoprime a c) (he : b = c+k*a) :
    IsCoprime a b := by
  rw [he]
  exact h.add_mul_right_right k

lemma poly_coprime {m n : ℤ} (h : IsCoprime m n) :
    IsCoprime n (m+n) ∧ IsCoprime n (2*n^2-m^2) ∧
    IsCoprime (m+n) (2*n^2-m^2) ∧
    IsCoprime (n-m) ((n-m)*(m+n)^3+n^4) := by
  have hA : IsCoprime (m+n) n := by simpa using h.add_mul_right_left 1
  have hB : IsCoprime (n-m) n := by
    simpa only [mul_one, one_mul, sub_eq_add_neg, add_comm] using h.neg_left.add_mul_right_left 1
  refine ⟨hA.symm, ?_, ?_, ?_⟩
  · exact coprime_shift (h.symm.pow_right (n := 2)).neg_right (k := 2*n) (by ring)
  · exact coprime_shift (hA.pow_right (n := 2)) (k := n-m) (by ring)
  · exact coprime_shift (hB.pow_right (n := 4)) (k := (m+n)^3) (by ring)

lemma denominator_square {m n : ℤ} (hn : 0 < n) (ho : n % 2 = 1)
    (hc : IsCoprime m n)
    (hs : IsSquare ((n*(2*(m+n)*(2*n^2-m^2)) : ℤ) : ℚ)) :
    ∃ k : ℤ, n = k^2 := by
  have h2 : IsCoprime n 2 := Int.isCoprime_two_right.mpr (Int.odd_iff.mpr ho)
  obtain ⟨ha,hc',-, -⟩ := poly_coprime hc
  obtain ⟨k,hk | hk⟩ := signed_square ((h2.mul_right ha).mul_right hc') hs
  · exact ⟨k,hk⟩
  · nlinarith [sq_nonneg k]

lemma odd_signed_positive {a : ℤ} (ha : a % 8 = 1)
    (hs : ∃ z : ℤ, a = z^2 ∨ a = -z^2) : ∃ z : ℤ, a = z^2 := by
  obtain ⟨z,hz | hz⟩ := hs
  · exact ⟨z,hz⟩
  · have hh := sq_mod_eight z
    rw [hz, Int.neg_emod] at ha
    omega

lemma square_pair_positive {a b n : ℤ} (hn : n % 8 = 1)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (he : a+b=2*n)
    (hsa : ∃ r : ℤ, a=r^2 ∨ a= -r^2)
    (hsb : ∃ r : ℤ, b=r^2 ∨ b= -r^2) :
    (∃ r : ℤ, a=r^2) ∧ (∃ r : ℤ, b=r^2) := by
  obtain ⟨r,hr⟩ := hsa
  obtain ⟨s,hs⟩ := hsb
  have hsum := congrArg (fun z : ℤ => z % 8) he
  rw [Int.add_emod, Int.mul_emod, hn] at hsum
  have hr8 := sq_mod_eight r
  have hs8 := sq_mod_eight s
  have har : a % 8 % 2 = 1 := by omega
  have hbr : b % 8 % 2 = 1 := by omega
  rcases hr with hr | hr <;> rcases hs with hs | hs
  · exact ⟨⟨r,hr⟩,⟨s,hs⟩⟩
  all_goals
    rw [hr, hs] at hsum
    simp only [Int.neg_emod] at hsum
    rw [hr] at har
    rw [hs] at hbr
    simp only [Int.neg_emod] at har hbr
    omega

lemma square_half_of_mul {a b : ℚ} (hb : b ≠ 0)
    (hs : IsSquare (2*a*b)) (hbq : IsSquare b) : IsSquare (a/2) := by
  obtain ⟨c,hc⟩ := hbq
  obtain ⟨r,hr⟩ := hs
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc; exact hb hc
  refine ⟨r/(2*c), ?_⟩
  field_simp
  linear_combination hr - 2*a*hc

lemma even_cube_mod_eight {a : ℤ} (ha : a % 2 = 0) : a^3 % 8 = 0 := by
  have h₁ := Int.emod_nonneg a (by norm_num : (8 : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 8)
  interval_cases h : a % 8 <;> norm_num [pow_mod, h] <;> omega

lemma normalized_obstruction
    (odd_case : ∀ {s x q : ℚ}, s ≠ 0 → x^2=1-s^2 → q^2=1+s^2 → False)
    {m n k : ℤ} (hn : 0 < n) (hno : n % 2 = 1) (hnk : n=k^2)
    (hcop : IsCoprime m n) (hm0 : m ≠ 0) (hmp : m ≠ n) (hmm : m ≠ -n)
    (hSA : IsSquare ((2*(m+n)*(2*n^2-m^2) : ℤ) : ℚ))
    (hSB : IsSquare ((2*(n-m)*((n-m)*(m+n)^3+n^4) : ℤ) : ℚ)) : False := by
  let A : ℤ := m+n
  let B : ℤ := n-m
  let C : ℤ := 2*n^2-m^2
  let D : ℤ := (n-m)*(m+n)^3+n^4
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hm0q : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
  have hA0 : A ≠ 0 := by dsimp [A]; omega
  have hB0 : B ≠ 0 := by dsimp [B]; omega
  have hA0q : (A : ℚ) ≠ 0 := by exact_mod_cast hA0
  have hB0q : (B : ℚ) ≠ 0 := by exact_mod_cast hB0
  have hn8 : n % 8 = 1 := by have := sq_mod_eight k; omega
  have hnq : IsSquare (n : ℚ) := ⟨k, by exact_mod_cast (by simpa [pow_two] using hnk)⟩
  obtain ⟨-, -, hAC, hBD⟩ := poly_coprime hcop
  change IsCoprime A C at hAC
  change IsCoprime B D at hBD
  have hSAq : IsSquare (2*(A : ℚ)*(C : ℚ)) := by exact_mod_cast hSA
  have hSBq : IsSquare (2*(B : ℚ)*(D : ℚ)) := by exact_mod_cast hSB
  have hx0 : (m : ℚ)/n ≠ 0 := div_ne_zero hm0q hn0
  by_cases hmo : m % 2 = 1
  · have hC8 : C % 8 = 1 := by
      dsimp [C]
      rw [Int.sub_emod, Int.mul_emod, odd_sq_mod_eight hno, odd_sq_mod_eight hmo]
      norm_num
    have hAeven : A % 2 = 0 := by dsimp [A]; omega
    have hD8 : D % 8 = 1 := by
      dsimp [D]
      rw [Int.add_emod, Int.mul_emod, even_cube_mod_eight hAeven, pow_mod n 8 4, hn8]
      norm_num
    have hC2 : IsCoprime C 2 := Int.isCoprime_two_right.mpr (Int.odd_iff.mpr (by omega))
    have hD2 : IsCoprime D 2 := Int.isCoprime_two_right.mpr (Int.odd_iff.mpr (by omega))
    have hsC : IsSquare ((C*(2*A) : ℤ) : ℚ) := by
      convert hSA using 1 <;> simp only [A,C] <;> push_cast <;> ring
    have hsD : IsSquare ((D*(2*B) : ℤ) : ℚ) := by
      convert hSB using 1 <;> simp only [B,D] <;> push_cast <;> ring
    obtain ⟨c,hc⟩ := odd_signed_positive hC8 (signed_square (hC2.mul_right hAC.symm) hsC)
    obtain ⟨d,hd⟩ := odd_signed_positive hD8 (signed_square (hD2.mul_right hBD.symm) hsD)
    have hCq : IsSquare (C : ℚ) := ⟨c, by exact_mod_cast (by simpa [pow_two] using hc)⟩
    have hDq : IsSquare (D : ℚ) := ⟨d, by exact_mod_cast (by simpa [pow_two] using hd)⟩
    have hC0 : (C : ℚ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
    have has : IsSquare ((1+(m : ℚ)/n)/2) := by
      have he : ((A : ℚ)/2)/(n : ℚ) = (1+(m : ℚ)/n)/2 := by
        dsimp [A]
        push_cast
        field_simp <;> ring
      exact he ▸ (square_half_of_mul hC0 hSAq hCq).div hnq
    have hbs : IsSquare ((1-(m : ℚ)/n)/2) := by
      have he : ((B : ℚ)/2)/(n : ℚ) = (1-(m : ℚ)/n)/2 := by
        dsimp [B]
        push_cast
        field_simp <;> ring
      exact he ▸ (square_half_of_mul hD0 hSBq hDq).div hnq
    have hqs : IsSquare (2-((m : ℚ)/n)^2) := by
      have he : (C : ℚ)/(n : ℚ)^2 = 2-((m : ℚ)/n)^2 := by
        dsimp [C]
        push_cast
        field_simp <;> ring
      exact he ▸ hCq.div (IsSquare.sq (n : ℚ))
    obtain ⟨a,ha⟩ := has
    obtain ⟨b,hb⟩ := hbs
    obtain ⟨q,hq⟩ := hqs
    have hab : (2*a*b)^2 = 1-((m : ℚ)/n)^2 := by
      linear_combination -2*(1-(m : ℚ)/n)*ha - 4*a^2*hb
    have hs0 : 2*a*b ≠ 0 := by
      intro hz
      have hxs : ((m : ℚ)/n)^2 = 1 := by rw [hz] at hab; nlinarith
      have hmnq : (m : ℚ)^2=(n : ℚ)^2 := by
        field_simp at hxs
        nlinarith
      have hmn : m^2=n^2 := by exact_mod_cast hmnq
      rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hmn) with h | h
      · exact hmp h
      · exact hmm h
    apply odd_case hs0 (x := (m : ℚ)/n) (q := q)
    · nlinarith [hab]
    · nlinarith [hab,hq]
  · have hme : m % 2 = 0 := by omega
    have hAo : A % 2 = 1 := by dsimp [A]; omega
    have hBo : B % 2 = 1 := by dsimp [B]; omega
    have hA2 : IsCoprime A 2 := Int.isCoprime_two_right.mpr (Int.odd_iff.mpr hAo)
    have hB2 : IsCoprime B 2 := Int.isCoprime_two_right.mpr (Int.odd_iff.mpr hBo)
    have hsA : IsSquare ((A*(2*C) : ℤ) : ℚ) := by
      convert hSA using 1 <;> simp only [A,C] <;> push_cast <;> ring
    have hsB : IsSquare ((B*(2*D) : ℤ) : ℚ) := by
      convert hSB using 1 <;> simp only [B,D] <;> push_cast <;> ring
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := square_pair_positive hn8 hAo hBo
      (show A+B=2*n by dsimp [A,B]; ring)
      (signed_square (hA2.mul_right hAC) hsA) (signed_square (hB2.mul_right hBD) hsB)
    have hAq : IsSquare (A : ℚ) := ⟨a, by exact_mod_cast (by simpa [pow_two] using ha)⟩
    have hBq : IsSquare (B : ℚ) := ⟨b, by exact_mod_cast (by simpa [pow_two] using hb)⟩
    have hCA : IsSquare (2*(C : ℚ)*(A : ℚ)) := by convert hSAq using 1 <;> ring
    have has : IsSquare (1+(m : ℚ)/n) := by
      have he : (A : ℚ)/(n : ℚ) = 1+(m : ℚ)/n := by
        dsimp [A]
        push_cast
        field_simp <;> ring
      exact he ▸ hAq.div hnq
    have hbs : IsSquare (1-(m : ℚ)/n) := by
      have he : (B : ℚ)/(n : ℚ) = 1-(m : ℚ)/n := by
        dsimp [B]
        push_cast
        field_simp <;> ring
      exact he ▸ hBq.div hnq
    have hds : IsSquare (1-((m : ℚ)/n)^2/2) := by
      have he : ((C : ℚ)/2)/(n : ℚ)^2 = 1-((m : ℚ)/n)^2/2 := by
        dsimp [C]
        push_cast
        field_simp <;> ring
      exact he ▸ (square_half_of_mul hA0q hCA hAq).div (IsSquare.sq (n : ℚ))
    obtain ⟨a,ha⟩ := has
    obtain ⟨b,hb⟩ := hbs
    obtain ⟨d,hd⟩ := hds
    exact even_square_obstruction (a := a) (b := b) (d := d) hx0 (by nlinarith [ha]) (by nlinarith [hb]) (by nlinarith [hd])

theorem lin
    (odd_case : ∀ {s x q : ℚ}, s ≠ 0 → x^2 = 1-s^2 → q^2 = 1+s^2 → False) :
    ∀ v w : ℚ, v ≠ 0 → w ≠ 0 → v^2+w^2 = 1 →
      ∀ x : ℚ, x^5+x^4-2*x^3-2*x^2+2*w^2 ≠ 0 := by
  intro v w hv hw hc x hr
  obtain ⟨hx0,hxp,hxm⟩ := root_nondegenerate hv hw hc hr
  let m : ℤ := x.num
  let n : ℤ := x.den
  have hn : 0 < n := by dsimp [n]; exact_mod_cast x.den_pos
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have hno : n % 2 = 1 := root_den_odd hc hr
  have hcop : IsCoprime m n := Rat.isCoprime_num_den x
  have hxr : x = (m : ℚ)/n := by
    dsimp [m,n]
    push_cast
    exact (Rat.num_div_den x).symm
  have hm0 : m ≠ 0 := Rat.num_ne_zero.mpr hx0
  have hm0q : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
  have hmp : m ≠ n := by
    intro h
    apply hxp
    rw [hxr,h]
    exact div_self hn0
  have hmm : m ≠ -n := by
    intro h
    apply hxm
    rw [hxr,h]
    push_cast
    field_simp
  have hrq : (m : ℚ)^5+m^4*n-2*m^3*n^2-2*m^2*n^3+2*w^2*n^5=0 := by
    rw [hxr] at hr
    field_simp at hr
    linear_combination hr
  have hhw : ((m : ℚ)+n)*m^2*(2*n^2-m^2)=2*w^2*n^5 := by
    linear_combination -hrq
  have hhv : ((n : ℚ)-m)*((n-m)*(m+n)^3+n^4)=2*v^2*n^5 := by
    linear_combination hrq - 2*(n : ℚ)^5*hc
  have hsN : IsSquare ((n*(2*(m+n)*(2*n^2-m^2)) : ℤ) : ℚ) := by
    refine ⟨2*w*(n : ℚ)^3/m, ?_⟩
    push_cast
    field_simp
    linear_combination hhw
  obtain ⟨k,hk⟩ := denominator_square hn hno hcop hsN
  have hkq : (n : ℚ) = (k : ℚ)^2 := by exact_mod_cast hk
  have hnq : IsSquare (n : ℚ) := ⟨k, by nlinarith [hkq]⟩
  have hSA : IsSquare ((2*(m+n)*(2*n^2-m^2) : ℤ) : ℚ) := by
    have hs := hsN.div hnq
    rw [Int.cast_mul, mul_div_cancel_left₀ _ hn0] at hs
    exact hs
  have hSB : IsSquare ((2*(n-m)*((n-m)*(m+n)^3+n^4) : ℤ) : ℚ) := by
    refine ⟨2*v*(n : ℚ)^2*k, ?_⟩
    push_cast
    linear_combination 2*hhv + 4*v^2*(n : ℚ)^4*hkq
  exact normalized_obstruction odd_case hn hno hk hcop hm0 hmp hmm hSA hSB

end CuboidLinear
end

section
/- # 分母为奇数的有理数与模二幂约化 -/

open Polynomial

namespace CuboidLocal

def oddDen : Subring ℚ := (PadicInt.subring 2).comap (Rat.castHom ℚ_[2])
abbrev R := ↥oddDen

def rat : R →+* ℚ := oddDen.subtype
def into : R →+* ℤ_[2] where
  toFun x := ⟨(rat x : ℚ_[2]), x.property⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' := by intros; apply Subtype.ext; simp; rfl
  map_zero' := by apply Subtype.ext; simp
  map_add' := by intros; apply Subtype.ext; simp; rfl

theorem rat_inj : Function.Injective rat := Subtype.val_injective

theorem into_inj : Function.Injective into := by
  intro x y h
  apply rat_inj
  exact Rat.cast_injective (α := ℚ_[2]) (congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) h)

def res (n : ℕ) : R →+* ZMod (2^n) := (PadicInt.toZModPow n).comp into
def bit : R →+* ZMod 2 := PadicInt.toZMod.comp into

theorem dvd_lift (a b : R) (h : into a ∣ into b) : a ∣ b := by
  by_cases ha : a = 0
  · subst a
    rw [map_zero, zero_dvd_iff] at h
    exact zero_dvd_iff.mpr (into_inj (h.trans into.map_zero.symm))
  have hq := (map_ne_zero_iff rat rat_inj).mpr ha
  obtain ⟨z,hz⟩ := h
  have hze : (rat b : ℚ_[2]) = (rat a : ℚ_[2]) * (z : ℚ_[2]) :=
    congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hz
  have hm : rat b / rat a ∈ oddDen := by
    change ((rat b / rat a : ℚ) : ℚ_[2]) ∈ PadicInt.subring 2
    rw [Rat.cast_div, hze, mul_div_cancel_left₀ _ (Rat.cast_ne_zero.mpr hq)]
    exact z.property
  refine ⟨⟨_,hm⟩, rat_inj ?_⟩
  rw [map_mul]
  exact (mul_div_cancel₀ (rat b) hq).symm

theorem res_zero {n : ℕ} {x : R} : res n x = 0 ↔ (2:R)^n ∣ x := by
  change PadicInt.toZModPow n (into x) = 0 ↔ _
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  have he : into ((2:R)^n) = (↑(2:ℕ) : ℤ_[2])^n := by rw [map_pow, map_ofNat]; norm_num
  rw [← he]
  exact ⟨dvd_lift _ _, map_dvd into⟩

theorem bit_zero {x : R} : bit x = 0 ↔ (2:R) ∣ x := by
  change PadicInt.toZMod (into x) = 0 ↔ _
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  have he : into 2 = (↑(2:ℕ) : ℤ_[2]) := by rw [map_ofNat]; norm_num
  rw [← he]
  exact ⟨dvd_lift _ _, map_dvd into⟩

theorem unit_iff {x : R} : IsUnit x ↔ bit x ≠ 0 := by
  constructor
  · intro h; exact (h.map bit).ne_zero
  · intro h
    have hu : IsUnit (into x) := by
      by_contra hn
      rw [PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd] at hn
      exact h (bit_zero.mpr (dvd_lift _ _ (by simpa only [map_ofNat, Nat.cast_ofNat] using hn)))
    exact isUnit_iff_dvd_one.mpr (dvd_lift _ _ hu.dvd)

theorem zero_of_dvd_pow (x : R) (h : ∀ n : ℕ, (2:R)^n ∣ x) : x = 0 := by
  apply into_inj
  rw [map_zero]
  exact PadicInt.ext_of_toZModPow.mp fun n => by
    rw [map_zero]
    exact res_zero.mpr (h n)

end CuboidLocal
end

section
open Polynomial CuboidLocal
namespace CuboidPoint

noncomputable def F : R[X] := X^5 + X^4 - 2*X^3 - 2*X^2 + 2
noncomputable def lin (a b : R) : R[X] := C a*X+C b
noncomputable def G (a b : R) : R[X] := X^2 + 8*lin a b
def Good (u t : R) : Prop := ∃ V : R[X], X^2 + lin u t ∣ F - 2*V^2
def Pt (a b : R) : Prop := Good (8*a) (8*b)
lemma pt_iff (a b : R) : Pt a b ↔ ∃ V : R[X], G a b ∣ F - 2*V^2 := by
  unfold Pt Good G lin
  rw [map_mul, map_mul, map_ofNat]
  rw [show 8*C a*X+8*C b = 8*(C a*X+C b) by ring]

lemma monicG (a b : R) : (G a b).Monic := by unfold G lin; monicity!
lemma degreeG (a b : R) : (G a b).natDegree = 2 := by unfold G lin; compute_degree!
lemma monicF : F.Monic := by unfold F; monicity!
lemma degreeF : F.natDegree = 5 := by unfold F; compute_degree!

end CuboidPoint
end

section
open CuboidLocal
namespace CuboidStep

structure Transition (a b c d j r k h l m n : R) : Prop where
  J : j = -1+2*b*k
  R₁ : r = -1+2*(a*k+b*h)
  K : k = j^2-2+8*l
  H : h = 2*j*r-2-8*a*r^2
  M : m+k*m^2 = d^2
  N : n+2*k*m*n+h*m^2 = 2*c*d
  D : d = b+j*m+2*(k*n^2+2*h*m*n+r^2*m^2-c^2-2*d*r*n)
  C : c = a+j*n+r*m+2*(h*n^2+2*r^2*m*n-2*c*r*n)
  ec : 2 ∣ c
  ed : 2 ∣ d

variable {a b c d j r k h l m n : R}

lemma par (t : Transition a b c d j r k h l m n) :
    bit a = bit m ∧ bit b = bit m ∧ bit n = 0 ∧ bit h = 0 ∧ bit j = 1 ∧ bit r = 1 := by
  have h₁ := congrArg bit t.J
  have h₂ := congrArg bit t.R₁
  have h₃ := congrArg bit t.H
  have h₄ := congrArg bit t.N
  have h₅ := congrArg bit t.D
  have h₆ := congrArg bit t.C
  have h₇ := bit_zero.mpr t.ec
  have h₈ := bit_zero.mpr t.ed
  norm_num [map_ofNat, show (2:ZMod 2) = 0 by decide, show (8:ZMod 2) = 0 by decide,
    show (-1:ZMod 2) = 1 by decide] at h₁ h₂ h₃ h₄ h₅ h₆
  grind

set_option maxHeartbeats 800000 in
private lemma aux16 (a b c d j r k h l m n : ZMod 16)
    (e1 : j = -1+2*b*k)
    (e2 : r = -1+2*(a*k+b*h))
    (e3 : k = j^2-2+8*l)
    (e4 : h = 2*j*r-2-8*a*r^2)
    (e5 : m+k*m^2 = d^2)
    (e6 : n+2*k*m*n+h*m^2 = 2*c*d)
    (e7 : d = b+j*m+2*(k*n^2+2*h*m*n+r^2*m^2-c^2-2*d*r*n))
    (e8 : c = a+j*n+r*m+2*(h*n^2+2*r^2*m*n-2*c*r*n))
    (ec : 8*c = 0) (ed : 8*d = 0) (es : 8*(a+b) = 0) :
    c+d = (a+b)*(1-2*m+4*m^2) - 2*(d^2+c*d+c^2) := by
  have f2 : ∀ x : ZMod 16, 8*x = 8 → 2*x^2 = 2 := by decide
  have f3 : ∀ x y : ZMod 16, 8*x = 0 → 8*y = 0 → 4*x*y = 0 := by decide
  have f4 : ∀ x y : ZMod 16, 8*(x+y) = 0 → 8*x*y = 8*x := by decide
  have hcd := f3 _ _ ec ed
  have hab := f4 a b es
  have hj : 2*j^2 = 2 := f2 _ (by clear * - e1; rw [e1]; grind)
  have hr : 2*r^2 = 2 := f2 _ (by clear * - e2; rw [e2]; grind)
  clear f2 f3 f4
  have hk : 2*k = -2 := by clear * - e3 hj; grind
  have hh : 4*h = 0 := by clear * - e4 e1 e2; grind
  have hj' : j = -1-2*b := by clear * - e1 hk; grind
  have hr' : 2*r = -2-4*a := by clear * - e2 hk hh; grind
  have hh' : h = 4*(a+b) := by clear * - e4 hab hr hj' hr'; grind
  have h4 : 2*h = 0 := by clear * - hh' es; grind
  have hr'' : r = -1-2*a := by clear * - e2 hk h4; grind
  have hn : 2*n = 0 := by
    have hn8 : 8*n = 0 := by clear * - e6 h4; linear_combination (norm := grind) 8*e6 - 4*m^2*h4
    have hn4 : 4*n = 0 := by linear_combination 4*e6 - 2*m^2*h4 - k*m*hn8 + 2*hcd
    linear_combination 2*e6 - m^2*h4 - k*m*hn4 + hcd
    
  have hn' : n = 2*c*d-h*m^2 := by clear * - e6 hn; grind
  have h₁ : d = b+j*m+2*m^2-2*c^2 := by clear * - e7 hr hn; grind
  have h₂ : c = a-n+r*m := by clear * - e8 hj' hn; grind
  have h₃ : 2*m^2 = 2*m-2*d^2 := by linear_combination -2*e5 + m^2*hk
  clear * - h₁ h₂ h₃ hj' hr'' hn' hh'
  linear_combination h₁ + h₂ + h₃ + m * hj' + m * hr'' - hn' + m^2 * hh'

lemma congr16 (t : Transition a b c d j r k h l m n) :
    (2:R)^4 ∣ (c+d) - ((a+b)*(1-2*m+4*m^2) - 2*(d^2+c*d+c^2)) := by
  have es : (2:R) ∣ a + b := by
    rw [← bit_zero, map_add, (par t).1, (par t).2.1]
    exact (by decide : ∀ x : ZMod 2, x+x=0) _
  have lift8 (x : R) (hx : (2:R) ∣ x) : 8 * res 4 x = 0 := by
    obtain ⟨y,rfl⟩ := hx
    rw [map_mul, map_ofNat]
    change (8:ZMod 16) * (2 * res 4 y) = 0
    grind
    
  rw [← res_zero, map_sub, sub_eq_zero]
  simp only [map_add, map_mul, map_pow, map_ofNat, map_sub, map_one]
  apply aux16 _ _ _ _ (res 4 j) (res 4 r) (res 4 k) (res 4 h) (res 4 l) _ (res 4 n)
  · simpa only [map_add, map_mul, map_neg, map_one, map_ofNat] using congrArg (res 4) t.J
  · simpa only [map_add, map_mul, map_neg, map_one, map_ofNat] using congrArg (res 4) t.R₁
  · simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg (res 4) t.K
  · simpa only [map_sub, map_mul, map_pow, map_ofNat] using congrArg (res 4) t.H
  · simpa only [map_add, map_mul, map_pow] using congrArg (res 4) t.M
  · simpa only [map_add, map_mul, map_pow, map_ofNat] using congrArg (res 4) t.N
  · simpa only [map_add, map_mul, map_pow, map_ofNat, map_sub] using congrArg (res 4) t.D
  · simpa only [map_add, map_mul, map_pow, map_ofNat, map_sub] using congrArg (res 4) t.C
  · exact lift8 _ t.ec
  · exact lift8 _ t.ed
  · simpa only [map_add] using lift8 _ es
end CuboidStep
end

section
open CuboidLocal
namespace CuboidStep

variable {a b c d j r k h l m n : R}

lemma odd_unit (x : R) : IsUnit (1+2*x) := by
  apply unit_iff.mpr
  rw [map_add, map_one, map_mul, map_ofNat, show (2:ZMod 2) = 0 by decide]
  simp

def Closed (S : R → R → Prop) : Prop := ∀ {a b : R}, S a b →
  ∃ c d j r k h l m n a' b' : R, Transition a b c d j r k h l m n ∧
    c = 2*(1+4*r*n)*a' ∧ d = 2*(1+4*r*n)*b' ∧ S a' b'

variable {S : R → R → Prop}

lemma sum_trans (t : Transition a b c d j r k h l m n) {p : ℕ} (hp : p ≤ 3)
    (he : (2:R)^p ∣ c+d) : (2:R)^p ∣ a+b := by
  have hu : IsUnit (1-2*m+4*m^2) := by
    convert odd_unit (-m+2*m^2) using 1
    ring
  have hx : (2:R)^p ∣ 2*(d^2+c*d+c^2) := by
    obtain ⟨x,hx⟩ := t.ec
    obtain ⟨y,hy⟩ := t.ed
    apply (pow_dvd_pow (2:R) hp).trans
    exact ⟨y^2+x*y+x^2, by rw [hx, hy]; ring⟩
  have hy := (pow_dvd_pow (2:R) (show p ≤ 4 by omega)).trans (congr16 t)
  have hv : (2:R)^p ∣ (a+b)*(1-2*m+4*m^2) := by
    convert dvd_sub (dvd_add he hx) hy using 1
    ring
  exact (associated_mul_unit_right _ _ hu).dvd_iff_dvd_right.mpr hv

lemma sum8 (hs : Closed S) {p : ℕ} (hp : p ≤ 3) : ∀ {a b}, S a b → (2:R)^p ∣ a+b := by
  induction p with
  | zero => simp
  | succ p ih =>
    intro a b h
    obtain ⟨c,d,j,r,k,q,l,m,n,a',b',ht,hc,hd,h'⟩ := hs h
    apply sum_trans ht hp
    rw [hc,hd,pow_succ']
    obtain ⟨x,hx⟩ := ih (by omega) h'
    exact ⟨(1+4*r*n)*x, by rw [← mul_add, hx]; ring⟩

lemma high_sum (hs : Closed S) (hab : S a b)
    (t : Transition a b c d j r k h l m n)
    {a' b' : R} (hc : c = 2*(1+4*r*n)*a') (hd : d = 2*(1+4*r*n)*b')
    (h' : S a' b') (hsum : (2:R)^4 ∣ a+b) : (2:R)^2 ∣ c := by
  have hv : (2:R)^4 ∣ c+d := by
    obtain ⟨x,hx⟩ := sum8 hs (p := 3) (by decide) h'
    exact ⟨(1+4*r*n)*x, by rw [hc,hd,← mul_add,hx]; ring⟩
  have hw : (2:R)^4 ∣ 2*c^2 := by
    convert dvd_sub (dvd_sub (dvd_add (congr16 t)
      (dvd_mul_of_dvd_left hsum (1-2*m+4*m^2))) hv)
        (dvd_mul_of_dvd_right hv (2*d)) using 1
    ring
  obtain ⟨y,hy⟩ := t.ec
  obtain ⟨z,hz⟩ := hw
  have he : y^2 = 2*z := by
    rw [hy] at hz
    apply mul_left_cancel₀ (show (8:R) ≠ 0 by norm_num)
    linear_combination hz
  have hb : bit y = 0 := by
    apply (sq_eq_zero_iff).mp
    rw [← map_pow, he, map_mul, map_ofNat, show (2:ZMod 2) = 0 by decide, zero_mul]
  rw [hy, sq]
  exact mul_dvd_mul_left _ (bit_zero.mp hb)

end CuboidStep
end

section
open CuboidLocal
namespace CuboidStep

variable {a b c d j r k h l m n : R} {S : R → R → Prop}

lemma prod_pow {p q : ℕ} {x y : R} (h : (2:R)^p ∣ x) (g : (2:R)^q ∣ y) :
    (2:R)^(p+q) ∣ x*y := by rw [pow_add]; exact mul_dvd_mul h g

lemma weak {p q : ℕ} {x : R} (h : (2:R)^p ∣ x) (hq : q ≤ p) : (2:R)^q ∣ x :=
  (pow_dvd_pow 2 hq).trans h

lemma by_unit {x y z : R} (h : x ∣ y*z) (hu : IsUnit z) : x ∣ y :=
  (associated_mul_unit_right _ _ hu).dvd_iff_dvd_right.mpr h

lemma by_unit' {x y z : R} (h : x ∣ z*y) (hu : IsUnit z) : x ∣ y :=
  (associated_unit_mul_right _ _ hu).dvd_iff_dvd_right.mpr h

lemma deep_mn (t : Transition a b c d j r k h l m n) {q : ℕ}
    (hm : (2:R) ∣ m) (hc : (2:R)^q ∣ c) (hd : (2:R)^q ∣ d) :
    (2:R)^(q+q) ∣ m ∧ (2:R)^(q+q+1) ∣ n := by
  have hm' : (2:R)^(q+q) ∣ m := by
    obtain ⟨y,hy⟩ := hm
    apply by_unit (z := 1+2*(k*y)) _ (odd_unit _)
    convert prod_pow hd hd using 1
    rw [← sq, ← t.M, hy]
    ring
  refine ⟨hm', ?_⟩
  apply by_unit (z := 1+2*(k*m)) _ (odd_unit _)
  have hh := bit_zero.mp (par t).2.2.2.1
  have h₁ := prod_pow (prod_pow hc hd) (dvd_refl ((2:R)^1))
  have h₂ := prod_pow (dvd_mul_of_dvd_left hm' m) (show (2:R)^1 ∣ h by simpa using hh)
  convert dvd_sub h₁ h₂ using 1
  linear_combination t.N

lemma deep (t : Transition a b c d j r k h l m n) {q : ℕ} (hq : 1 ≤ q)
    (ha : (2:R)^q ∣ a) (hb : (2:R)^q ∣ b) :
    (2:R)^q ∣ c ∧ (2:R)^q ∣ d ∧ (2:R)^(q+q) ∣ m ∧ (2:R)^(q+q+1) ∣ n ∧
    (2:R)^(q+q) ∣ c-a ∧ (2:R)^(q+q+1) ∣ (c+d)-(a+b) := by
  have hm : (2:R) ∣ m := by
    rw [← bit_zero, ← (par t).1, bit_zero]
    simpa using weak ha hq
  have step (p : ℕ) (hc : (2:R)^p ∣ c) (hd : (2:R)^p ∣ d) :
      (2:R)^(p+p) ∣ c-a ∧ (2:R)^(p+p) ∣ d-b ∧ (2:R)^(p+p+1) ∣ (c+d)-(a+b) := by
    obtain ⟨hm',hn'⟩ := deep_mn t hm hc hd
    have hjr : (2:R) ∣ j+r := ⟨-1+b*k+(a*k+b*h), by rw [t.J,t.R₁]; ring⟩
    have h₁ : (2:R)^(p+p) ∣ h*n^2+2*r^2*m*n-2*c*r*n := by
      have hh := weak hn' (show p+p ≤ p+p+1 by omega)
      rw [sq n]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hh _) _)
        (dvd_mul_of_dvd_right hh _)) (dvd_mul_of_dvd_right hh _)
    have h₂ : (2:R)^(p+p) ∣ k*n^2+2*h*m*n+r^2*m^2-c^2-2*d*r*n := by
      have hh := weak hn' (show p+p ≤ p+p+1 by omega)
      rw [sq n, sq m, sq c]
      exact dvd_sub (dvd_sub (dvd_add (dvd_add
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hh _) _)
        (dvd_mul_of_dvd_right hh _)) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hm' _) _))
        (prod_pow hc hc)) (dvd_mul_of_dvd_right hh _)
    have h₃ := weak hn' (show p+p ≤ p+p+1 by omega)
    refine ⟨?_,?_,?_⟩
    · rw [t.C]
      convert dvd_add (dvd_add (dvd_mul_of_dvd_right h₃ j) (dvd_mul_of_dvd_right hm' r))
        (dvd_mul_of_dvd_right h₁ 2) using 1
      ring
    · rw [t.D]
      convert dvd_add (dvd_mul_of_dvd_right hm' j)
        (dvd_mul_of_dvd_right h₂ 2) using 1
      ring
    · have h₄ := prod_pow hm' (show (2:R)^1 ∣ j+r by simpa using hjr)
      have h₅ := prod_pow (dvd_add h₁ h₂) (dvd_refl ((2:R)^1))
      convert dvd_add (dvd_add (dvd_mul_of_dvd_left hn' j) h₄) h₅ using 1
      linear_combination t.C + t.D
  have aux (p : ℕ) (hp : p ≤ q) : (2:R)^p ∣ c ∧ (2:R)^p ∣ d := by
    induction p with
    | zero => simp
    | succ p ih =>
      by_cases hz : p = 0
      · subst p; simpa using And.intro t.ec t.ed
      obtain ⟨hc,hd⟩ := ih (by omega)
      obtain ⟨h₁,h₂,_⟩ := step p hc hd
      exact ⟨(dvd_sub_left (weak ha hp)).mp (weak h₁ (by omega)),
        (dvd_sub_left (weak hb hp)).mp (weak h₂ (by omega))⟩
  obtain ⟨hc,hd⟩ := aux q le_rfl
  have hs := step q hc hd
  have hx := deep_mn t hm hc hd
  exact ⟨hc,hd,hx.1,hx.2,hs.1,hs.2.2⟩

end CuboidStep
end

section
open CuboidLocal
namespace CuboidStep

variable {a b c d j r k h l m n : R} {S : R → R → Prop}

lemma sharpen (hs : Closed S) (q : ℕ) (hq : 1 ≤ q) :
    ∀ {a b}, S a b → (2:R)^q ∣ a → (2:R)^q ∣ b →
      (2:R)^(q+3) ∣ a+b → (2:R)^(q+1) ∣ a := by
  induction q, hq using Nat.le_induction with
  | base =>
    intro a b hab ha hb hz
    obtain ⟨c,d,j,r,k,h,l,m,n,u,v,t,hc,hd,h'⟩ := hs hab
    have hi := high_sum hs hab t hc hd h' hz
    have hl := (deep t (q:=1) le_rfl ha hb).2.2.2.2.1
    convert dvd_sub hi hl using 1
    ring
  | succ q hq ih =>
    intro a b hab ha hb hz
    obtain ⟨c,d,j,r,k,h,l,m,n,u,v,t,hc,hd,h'⟩ := hs hab
    obtain ⟨hc',hd',_,_,hca,hΔ⟩ := deep t (by omega) ha hb
    have hu : IsUnit (1+4*r*n) := by
      convert odd_unit (2*r*n) using 1
      ring
    have hsp (w z : R) (hw : w = 2*(1+4*r*n)*z) (p : ℕ)
        (hh : (2:R)^(p+1) ∣ w) : (2:R)^p ∣ z := by
      rw [hw,pow_succ',mul_assoc] at hh
      exact by_unit' ((mul_dvd_mul_iff_left (by norm_num : (2:R) ≠ 0)).mp hh) hu
    have hsum : (2:R)^(q+3+1) ∣ c+d :=
      (dvd_sub_left (weak hz (by omega))).mp (weak hΔ (by omega))
    have hu' := ih h' (hsp _ _ hc q hc') (hsp _ _ hd q hd')
      (hsp (c+d) (u+v) (by rw [hc,hd]; ring) (q+3) hsum)
    have hc'' : (2:R)^(q+1+1) ∣ c := by
      rw [hc,pow_succ',mul_assoc]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hu' _)
    convert dvd_sub hc'' (weak hca (show q+1+1 ≤ q+1+(q+1) by omega)) using 1
    ring

lemma diagonal (hs : Closed S) (hab : S a b) (ha : 2 ∣ a)
    (hd : 8*a ∣ a+b) : a = 0 := by
  apply zero_of_dvd_pow
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · simpa [hn] using ha
    have h : (2:R)^(n+3) ∣ a+b := by
      apply Dvd.dvd.trans _ hd
      rw [pow_add,mul_comm,show (2:R)^3=8 by norm_num]
      exact mul_dvd_mul_left _ ih
    exact sharpen hs n (by omega) hab ih
      ((dvd_add_right ih).mp (weak h (by omega))) h

lemma away (hs : Closed S) (q : ℕ) :
    ∀ {a b}, S a b → (2:R)^q ∣ a → (2:R)^(q+1) ∣ b → (2:R)^(q+1) ∣ a := by
  induction q with
  | zero =>
    intro a b h _ hb
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,t,_⟩ := hs h
    rw [pow_one, ← bit_zero, (par t).1, ← (par t).2.1, bit_zero]
    simpa using hb
  | succ q ih =>
    intro a b hab ha hb
    obtain ⟨c,d,j,r,k,h,l,m,n,u,v,t,hc,hd,h'⟩ := hs hab
    have hb' := weak hb (show q+1 ≤ q+1+1 by omega)
    obtain ⟨h₁,h₂,_,_,h₃,h₄⟩ := deep t (by omega) ha hb'
    have h₅ : (2:R)^(q+1+1) ∣ d := by
      have hw := dvd_add (weak h₄ (show q+1+1 ≤ q+1+(q+1)+1 by omega)) hb
      convert dvd_sub hw (weak h₃ (show q+1+1 ≤ q+1+(q+1) by omega)) using 1
      ring
    have hu : IsUnit (1+4*r*n) := by
      convert odd_unit (2*r*n) using 1
      ring
    rw [hc,pow_succ',mul_assoc] at h₁
    rw [hd,pow_succ',mul_assoc] at h₅
    have hn {x y : R} : 2*x ∣ 2*y ↔ x ∣ y := mul_dvd_mul_iff_left (by norm_num : (2:R) ≠ 0)
    have hx := ih h' (by_unit' (hn.mp h₁) hu) (by_unit' (hn.mp h₅) hu)
    have hc' : (2:R)^(q+1+1) ∣ c := by
      rw [hc,pow_succ',mul_assoc]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hx _)
    convert dvd_sub hc' (weak h₃ (show q+1+1 ≤ q+1+(q+1) by omega)) using 1
    ring

lemma vertical (hs : Closed S) (hab : S a b) (hd : 2*a ∣ b) : a = 0 := by
  apply zero_of_dvd_pow
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    apply away hs n hab ih
    rw [pow_succ']
    exact (mul_dvd_mul_left 2 ih).trans hd

end CuboidStep
end

section
open Polynomial CuboidLocal CuboidPoint
namespace CuboidMid

def Regular (a b : R) : Prop := ∀ p : R[X], p.natDegree ≤ 4 → F ∣ X^2*G a b*p → p = 0
def Root (a b : R) : Prop := ∃ ρ : R[X], F ∣ X^2*(ρ-lin a b)+2*ρ^2
def JP (a b : R) (j k : R[X]) : Prop :=
  4*j+X^2*j^2-2*((X^2-2)*(X+1)) = G a b * k

lemma eq_J {a b : R} {j k : R[X]} (hj : JP a b j k) :
    (2+X^2*j)^2-2*F = X^2*G a b*k := by
  unfold F
  unfold JP at hj
  linear_combination X^2*hj

lemma mid {a b : R} {j k ρ e m : R[X]} (hreg : Regular a b) (hj : JP a b j k)
    (hk : k.natDegree ≤ 2) (hj' : j.natDegree ≤ 1)
    (he : e.natDegree ≤ 2) (hm : m.natDegree ≤ 1)
    (hr : F ∣ X^2*(ρ-lin a b)+2*ρ^2)
    (hsol : F ∣ X^2*(e-j*m-lin a b)+2*(2*ρ*e-m-ρ^2)) :
    X^2*(e-lin a b-j*m) = 2*(m+k*m^2-e^2) := by
  let U := 2+X^2*j
  let A : R[X] := X^2+4*ρ
  let H : R[X] := X^2+4*e
  let T := X^2*G a b
  have hu : U^2-2*F = T*k := eq_J hj
  obtain ⟨p,hp⟩ := hr
  obtain ⟨q,hq⟩ := hsol
  have hr' : A^2-T = 8*F*p := by
    unfold A T G
    linear_combination 8*hp
  have hh : A*H - (T+4*U*m) = 4*F*(p+q) := by
    unfold A H T U G
    linear_combination 4*hp + 4*hq
  have ht : H^2-T-8*U*m-16*k*m^2 = 0 := by
    apply hreg
    · unfold H T U G lin
      compute_degree! <;> omega
    · change F ∣ T*_
      refine ⟨4*(p+q)*(A*H+(T+4*U*m))-8*p*H^2+32*m^2, ?_⟩
      linear_combination (A*H+(T+4*U*m))*hh - H^2*hr' + 16*m^2*hu
  unfold H T U G at ht
  apply mul_left_cancel₀ (show (8:R[X]) ≠ 0 by norm_num)
  linear_combination ht

lemma new_point {a b : R} {j k e m : R[X]} (hj : JP a b j k)
    (he : X^2*(e-lin a b-j*m) = 2*(m+k*m^2-e^2))
    {u t L : R} (hL : IsUnit L) (hh : X^2+4*e = C L * (X^2+lin u t)) : Good u t := by
  let U := 2+X^2*j
  let H := X^2+4*e
  let V := 1-2*e*j+2*k*m
  have hh' : H^2 = X^2 * G a b+8*U*m+16*k*m^2 := by
    unfold H G U
    linear_combination 8*he
  have hseq : (U+4*k*m)^2 - 2*F = k*H^2 := by
    have hu : U^2-2*F = X^2*G a b*k := eq_J hj
    linear_combination hu - k*hh'
  have heq : 2*V = U+4*k*m-H*j := by unfold V H U; ring
  have hdiv : X^2+lin u t ∣ 2*(F - 2*V^2) := by
    refine ⟨C L*(2*j*(U+4*k*m)-H*(j^2+k)),?_⟩
    rw [← mul_assoc, mul_comm (X^2+lin u t), ← hh]
    change 2*(F-2*V^2) = H*_
    linear_combination -hseq - (2*V+U+4*k*m-H*j)*heq
  have hm : (X^2+lin u t).Monic := by unfold lin; monicity!
  refine ⟨V, (modByMonic_eq_zero_iff_dvd hm).mp ?_⟩
  have hzero := (modByMonic_eq_zero_iff_dvd hm).mpr hdiv
  rw [show (2:R[X]) = C 2 by simp [map_ofNat], ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (by simp [map_ofNat])

end CuboidMid
end

section
open Polynomial CuboidLocal CuboidPoint CuboidMid
namespace CuboidCoeffs

lemma five {a b c d e : R} (h : C a + C b*X + C c*X^2 + C d*X^3 + C e*X^4 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have h' (n : ℕ) := congrArg (fun p : R[X] => p.coeff n) h
  exact ⟨by simpa [coeff_C_mul_X_pow] using h' 0,
    by simpa [coeff_C_mul_X_pow] using h' 1,
    by simpa [coeff_C_mul_X_pow] using h' 2,
    by simpa [coeff_C_mul_X_pow] using h' 3,
    by simpa [coeff_C_mul_X_pow] using h' 4⟩

lemma quadratic {f : R[X]} (hf : f.natDegree ≤ 2) :
    ∃ p q r : R, f = C p*X^2 + (C q*X+C r) := by
  have h : f = C (f.coeff 2)*X^2 + (C (f.coeff 1)*X+C (f.coeff 0)) := by
    ext n
    by_cases hn : n ≤ 2
    · interval_cases n <;> simp [coeff_C_mul_X_pow]
    · have hz := coeff_eq_zero_of_natDegree_lt (show f.natDegree < n by omega)
      simp [hz, coeff_X, coeff_C, show n ≠ 0 by omega,
        show 1 ≠ n by omega, show n ≠ 2 by omega]
  exact ⟨_,_,_,h⟩

lemma j_equations {a b j r k h p : R}
    (hj : JP a b (C r*X+C j) (C p*X^2 + (C h*X+C k))) :
    j = -1+2*b*k ∧ r = -1+2*(a*k+b*h) ∧
    k = j^2-2+8*(-(a*h+b*p)) ∧ h = 2*j*r-2-8*a*r^2 ∧ p = r^2 := by
  unfold JP G lin at hj
  have he : C (4*(j-(-1+2*b*k))) + C (4*(r-(-1+2*(a*k+b*h))))*X +
      C (j^2-2-8*(a*h+b*p)-k)*X^2 +
      C (2*j*r-2-8*a*p-h)*X^3 + C (r^2-p)*X^4 = 0 := by
    simp only [map_sub, map_neg, map_one, map_mul, map_add, map_pow, map_ofNat]
    linear_combination hj
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := five he
  have hp := (sub_eq_zero.mp h₄).symm
  refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (by norm_num)),
    sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left (by norm_num)), ?_, ?_, hp⟩
  · linear_combination -h₂
  · rw [← hp]; linear_combination -h₃

lemma e_equations {a b j r k h c d m n z : R}
    (he :
      let E := C z*X^2 + (C c*X+C d)
      let M := C n*X+C m
      X^2*(E-lin a b-(C r*X+C j)*M) =
      2*(M+(C (r^2)*X^2 + (C h*X+C k))*M^2-E^2)) :
    m+k*m^2 = d^2 ∧ n+2*k*m*n+h*m^2 = 2*c*d ∧
    d = b+j*m+2*(k*n^2+2*h*m*n+r^2*m^2-c^2-2*d*r*n) ∧
    c = a+j*n+r*m+2*(h*n^2+2*r^2*m*n-2*c*r*n) ∧ z = r*n := by
  dsimp only [lin] at he
  have eq : C (-2*(m+k*m^2-d^2)) + C (-2*(n+2*k*m*n+h*m^2-2*c*d))*X +
      C (d-(b+j*m+2*(k*n^2+2*h*m*n+r^2*m^2-c^2-2*d*z)))*X^2 +
      C (c-(a+j*n+r*m+2*(h*n^2+2*r^2*m*n-2*c*z)))*X^3 +
      C ((z-r*n)*(1+2*(z+r*n)))*X^4 = 0 := by
    simp only [map_sub, map_neg, map_one, map_mul, map_add, map_pow, map_ofNat] at he ⊢
    linear_combination he
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := five eq
  have hu : bit (1+2*(z+r*n)) ≠ 0 := by
    rw [map_add, map_one, map_mul, map_ofNat, show (2:ZMod 2) = 0 by decide]
    simp
  have hz := sub_eq_zero.mp ((mul_eq_zero.mp h₄).resolve_right (unit_iff.mpr hu).ne_zero)
  subst z
  refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (by norm_num)),
    sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left (by norm_num)), ?_, ?_, rfl⟩
  · linear_combination h₂
  · linear_combination h₃

end CuboidCoeffs
end

section
open Polynomial CuboidLocal CuboidPoint CuboidMid CuboidCoeffs CuboidStep
namespace CuboidClosed

theorem closed
    (solve : ∀ (F j D ρ : R[X]), F.Monic → F.natDegree = 5 →
      j.natDegree ≤ 1 → D.natDegree ≤ 1 →
      ∃ e m : R[X], e.natDegree ≤ 2 ∧ m.natDegree ≤ 1 ∧
      F ∣ X^2*(e-j*m-D)+2*(2*ρ*e-m-ρ^2))
    (jrep : ∀ {a b : R}, Pt a b →
      ∃ j k : R[X], j.natDegree ≤ 1 ∧ k.natDegree ≤ 2 ∧ JP a b j k)
    (reg : ∀ a b, Regular a b)
    (root : ∀ {a b}, Pt a b → CuboidMid.Root a b)
    (one : ∀ {u t}, Good (4*u) (4*t) → (2:R) ∣ u+t) :
    Closed Pt := by
  intro a b hp
  obtain ⟨J,K,hJ,hK,hjk⟩ := jrep hp
  obtain ⟨ρ,hρ⟩ := root hp
  obtain ⟨E,M,hE,hM,hsol⟩ := solve F J (lin a b) ρ monicF degreeF hJ natDegree_linear_le
  have he := mid (reg a b) hjk hK hJ hE hM hρ hsol
  obtain ⟨r,j,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hJ
  obtain ⟨p,h,k,rfl⟩ := quadratic hK
  obtain ⟨z,c,d,rfl⟩ := quadratic hE
  obtain ⟨n,m,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hM
  obtain ⟨j₀,j₁,k₀,k₁,rfl⟩ := j_equations hjk
  obtain ⟨em,en,ed,ec,ez⟩ := e_equations (a:=a) (b:=b) (j:=j) (r:=r) (k:=k)
    (h:=h) (c:=c) (d:=d) (m:=m) (n:=n) (z:=z) he
  subst z
  let L := 1+4*r*n
  have hL : IsUnit L := by convert odd_unit (2*r*n) using 1; unfold L; ring
  obtain ⟨u,hu⟩ := (show L ∣ c from hL.dvd)
  obtain ⟨t,ht⟩ := (show L ∣ d from hL.dvd)
  have hg : Good (4*u) (4*t) := by
    apply new_point hjk he hL
    rw [hu,ht]
    unfold lin L
    simp only [map_add, map_one, map_mul, map_ofNat]
    ring
  have hsum := bit_zero.mpr (one hg)
  have hd : bit d = 0 := by
    have hj₂ := congrArg bit j₀
    have hk₂ := congrArg bit k₀
    have hm₂ := congrArg bit em
    have hf : ∀ x : ZMod 2, x^2 = x := by decide
    simp only [map_add, map_mul, map_neg, map_pow, map_one, map_sub, map_ofNat,
      show (2:ZMod 2)=0 by decide, show (8:ZMod 2)=0 by decide, hf] at hj₂ hk₂ hm₂
    grind
  have ht₂ : bit t = 0 := by
    rw [ht, map_mul] at hd
    exact (mul_eq_zero.mp hd).resolve_left (unit_iff.mp hL)
  rw [map_add, ht₂, add_zero] at hsum
  have hc : bit c = 0 := by rw [hu, map_mul, hsum, mul_zero]
  obtain ⟨a', ha⟩ := bit_zero.mp hsum
  obtain ⟨b', hb⟩ := bit_zero.mp ht₂
  refine ⟨c,d,j,r,k,h,-(a*h+b*r^2),m,n,a',b',
    ⟨j₀,j₁,k₀,k₁,em,en,ed,ec,bit_zero.mp hc,bit_zero.mp hd⟩,?_,?_,?_⟩
  · rw [hu, ha]; unfold L; ring
  · rw [ht, hb]; unfold L; ring
  · unfold Pt
    rw [ha, hb, show (4:R)*(2*a') = 8*a' by ring, show (4:R)*(2*b') = 8*b' by ring] at hg
    exact hg
end CuboidClosed
end

section
open Polynomial CuboidLocal CuboidPoint
open scoped WithZero
namespace CuboidShift

def EvenVal : Prop :=
  ∀ {K : Type} [Field K] (v : Valuation K ℤᵐ⁰), v 2 = 1 →
    ∀ (a b l₀ l₁ l₂ l₃ l₄ c d : K),
    v l₀ = 1 → v l₁ ≤ 1 → v l₂ ≤ 1 → v l₃ ≤ 1 → v l₄ = 1 →
    (X^2 + C a * X + C b) ∣
      X * (C l₀ + C l₁ * X + C l₂ * X^2 + C l₃ * X^3 + C l₄ * X^4) -
      C 2 * (C c * X + C d)^2 → IsSquare (v b)

lemma good_linear {u t : R} (hg : Good u t) :
    ∃ c d : R, X^2+lin u t ∣ F-2*(lin c d)^2 := by
  let g := X^2+lin u t
  have hm : g.Monic := by unfold g lin; monicity!
  have hd : g.natDegree = 2 := by unfold g lin; compute_degree!
  obtain ⟨V, hV⟩ := hg
  have h₁ : (V %ₘ g).natDegree ≤ 1 := by
    have ht := natDegree_modByMonic_lt V hm (by intro h; simp [h] at hd)
    omega
  obtain ⟨c,d,he⟩ := exists_eq_X_add_C_of_natDegree_le_one h₁
  refine ⟨c,d,?_⟩
  change g ∣ F - 2*(C c*X+C d)^2
  rw [← he, modByMonic_eq_sub_mul_div]
  convert dvd_add hV (dvd_mul_right g (4*V*(V /ₘ g)-2*g*(V /ₘ g)^2)) using 1
  ring

set_option maxHeartbeats 600000 in
theorem shift (ev : EvenVal) {K : Type} [Field K] (i : R →+* K)
    (v : Valuation K ℤᵐ⁰) (hv : v 2 = 1)
    {u t : R} (hg : Good u t) (z : K) (hz : v z ≤ 1)
    (hF : z^5+z^4-2*z^3-2*z^2+2 = 0)
    (hu : v (5*z^4+4*z^3-6*z^2-4*z) = 1) :
    IsSquare (v (z^2+i u*z+i t)) := by
  obtain ⟨c,d,h⟩ := good_linear hg
  refine ev v hv (2*z+i u) _ _ (10*z^3+6*z^2-6*z-2)
    (10*z^2+4*z-2) (5*z+1) 1 (i c) (i c*z+i d) hu ?_ ?_ ?_ (map_one v) ?_
  · change _ ∈ v.integer
    have hz' : z ∈ v.integer := hz
    exact sub_mem (sub_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem hz' _))
      (mul_mem (ofNat_mem _ _) (pow_mem hz' _))) (mul_mem (ofNat_mem _ _) hz')) (ofNat_mem _ _)
  · change _ ∈ v.integer
    have hz' : z ∈ v.integer := hz
    exact sub_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem hz' _))
      (mul_mem (ofNat_mem _ _) hz')) (ofNat_mem _ _)
  · change _ ∈ v.integer
    exact add_mem (mul_mem (ofNat_mem _ _) (show z ∈ v.integer from hz)) (one_mem _)
  · obtain ⟨p,hp⟩ := h
    let f : R[X] →+* K[X] := eval₂RingHom (C.comp i) (X+C z)
    have fx : f X = X+C z := eval₂_X _ _
    have fc (a : R) : f (C a) = C (i a) := eval₂_C _ _
    have he := congrArg f hp
    simp only [F, lin, map_add, map_mul, map_sub, map_pow, map_ofNat, fx, fc] at he
    refine ⟨f p, ?_⟩
    have h₀ := congrArg (C : K →+* K[X]) hF
    simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, map_zero, map_one] at h₀ ⊢
    linear_combination he - h₀

def RationalSquare : Prop := ∀ z : R,
  (∀ v : Valuation ℚ ℤᵐ⁰, v 2 = 1 → IsSquare (v (1+4*rat z))) →
  (2:R) ∣ z ∧ ∃ s : R, rat (1+4*z) = (1+4*rat s)^2

lemma rational (ev : EvenVal) (sq : RationalSquare) {u t : R} (hg : Good (4*u) (4*t)) :
    (2:R) ∣ u+t ∧ ∃ s : R, 1+4*(u+t) = (1+4*s)^2 := by
  have hv (v : Valuation ℚ ℤᵐ⁰) (h : v 2 = 1) :
      IsSquare (v (1+4*rat (u+t))) := by
    have h₁ : v (5*(1:ℚ)^4+4*1^3-6*1^2-4*1) = 1 := by norm_num
    rw [show 1+4*rat (u+t) = (1:ℚ)^2+rat (4*u)*1+rat (4*t) by
      simp only [map_mul, map_add, map_ofNat]
      ring]
    exact shift ev rat v h hg 1 (map_one v).le (by norm_num) h₁
  obtain ⟨h,s,hs⟩ := sq (u+t) hv
  refine ⟨h,s,rat_inj ?_⟩
  simpa only [map_one, map_add, map_mul, map_pow, map_ofNat] using hs

end CuboidShift
end

section
open Polynomial CuboidLocal CuboidPoint CuboidStep
namespace CuboidBranch

def A (u t : R) := t^2-3*t*u^2+2*t*u+2*t+u^4-u^3-2*u^2+2*u
def B (u t : R) := -2*t^2*u+t^2+t*u^3-t*u^2-2*t*u+2*t

def Q (u t : R) : R[X] :=
  X^3+C (1-u)*X^2+C (-t+u^2-u-2)*X+C (2*t*u-t-u^3+u^2+2*u-2)

lemma factor {u t y : R} (ha : A u t = 0) (hb : B u t+2-2*y^2 = 0) :
    F-2*(C y)^2 = (X^2+lin u t)*Q u t := by
  have h := congrArg (C : R →+* R[X]) ha
  have g := congrArg (C : R →+* R[X]) hb
  unfold A at h
  unfold B at g
  unfold F lin Q
  simp only [map_add, map_sub, map_neg, map_one, map_mul, map_pow, map_zero, map_ofNat] at h g ⊢
  linear_combination X*h + g

lemma small {U T k M : R} (h : T*(1+8*k) = -U*(1+8*M)) :
    U ∣ T ∧ 8*U ∣ U+T := by
  have hu : IsUnit (1+8*k) := by convert odd_unit (4*k) using 1; ring
  have hd : U ∣ T := by
    apply by_unit _ hu
    exact ⟨-(1+8*M), by rw [h]; ring⟩
  obtain ⟨w,hw⟩ := hd
  exact ⟨⟨w,hw⟩,⟨-M-w*k,by rw [hw] at h ⊢; linear_combination h⟩⟩

lemma near_zero (hs : Closed Pt) {U T y : R}
    (ha : A (16*U) (16*T) = 0) (hb : B (16*U) (16*T)+2-2*y^2 = 0) : y^2 = 1 := by
  obtain ⟨hd,hsum⟩ := small (U:=U) (T:=T) (k:=T)
    (M:=-48*T*U+2*T+256*U^3-16*U^2-2*U) (by
      apply mul_left_cancel₀ (show (32:R) ≠ 0 by norm_num)
      unfold A at ha
      linear_combination ha)
  have hp : Pt (2*U) (2*T) := by
    unfold Pt Good
    rw [show (8:R)*(2*U) = 16*U by ring, show (8:R)*(2*T) = 16*T by ring]
    exact ⟨C y, Q _ _,factor ha hb⟩
  have hz := diagonal hs hp (dvd_mul_right _ U) (by
    convert mul_dvd_mul_left 2 hsum using 1 <;> ring)
  have hu := (mul_eq_zero.mp hz).resolve_left (by norm_num)
  subst U
  rw [zero_dvd_iff] at hd
  subst T
  apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
  unfold B at hb
  linear_combination -hb

lemma translate {u t y c : R} (ha : A u t = 0) (hb : B u t+2-2*y^2 = 0)
    (hu : IsUnit (1-u+t)) (hc : 1-y = (1-u+t)*c) :
    Good (-2*c^2-u) (-2*c^2*u+2*c^2-t+u^2-2) := by
  let g := X^2+lin u t
  let Y := C y+C c*g
  let L := Q u t-4*C (c*y)-2*(C c)^2*g
  let H := X^2+lin (-2*c^2-u) (-2*c^2*u+2*c^2-t+u^2-2)
  have he : F-2*Y^2 = g*L := by
    unfold L Y g
    rw [map_mul]
    linear_combination factor ha hb
  have hv : g.eval (-1) = 1-u+t := by simp [g,lin]; ring
  have hy : Y.eval (-1) = 1 := by
    simp only [Y, eval_add, eval_mul, eval_C, hv]
    linear_combination -hc
  have hz : L.eval (-1) = 0 := by
    have he' := congrArg (Polynomial.eval (-1)) he
    have hf : F.eval (-1) = 2 := by norm_num [F]
    simp only [eval_sub, eval_mul, eval_pow, eval_ofNat, hf, hv, hy] at he'
    exact (mul_eq_zero.mp (show (1-u+t)*L.eval (-1) = 0 by linear_combination -he')).resolve_left hu.ne_zero
  have hl : L = (X+1)*H + C (L.eval (-1)) := by
    unfold L H Q g lin
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_C, eval_X, eval_one, eval_neg,
      map_add, map_sub, map_pow, map_mul, map_one, map_neg, map_ofNat]
    ring
  rw [hz, map_zero, add_zero] at hl
  exact ⟨Y,g*(X+1),by rw [he,hl]; unfold H; ring⟩

set_option maxHeartbeats 700000 in
lemma near_minus_two (hs : Closed Pt) {U T y : R}
    (ha : A (16*U) (16*T-2) = 0) (hb : B (16*U) (16*T-2)+2-2*y^2 = 0)
    (hy : 4 ∣ y-1) : y^2 = 1 := by
  obtain ⟨⟨w,hw⟩,⟨z,hz⟩⟩ := small (U:=U) (T:=T) (k:=-T)
    (M:=48*T*U-2*T-256*U^3+16*U^2-4*U) (by
      apply mul_left_cancel₀ (show (32:R) ≠ 0 by norm_num)
      unfold A at ha
      linear_combination -ha)
  have hu : IsUnit (1-16*U+(16*T-2)) := by
    convert (odd_unit (8*U-8*T)).neg using 1
    ring
  obtain ⟨c,hc⟩ := (show 1-16*U+(16*T-2) ∣ 1-y from hu.dvd)
  have hg := translate ha hb hu hc
  have hd : 4*U ∣ c := by
    apply by_unit' _ hu
    rw [← hc]
    obtain ⟨r,hr⟩ := hy
    apply by_unit _ (odd_unit r)
    apply (mul_dvd_mul_iff_left (show (4:R) ≠ 0 by norm_num)).mp
    have he : 4*((1-y)*(1+2*r)) = -B (16*U) (16*T-2) := by
      linear_combination hb + 2*(y-1)*hr
    rw [he,hw]
    unfold B
    exact ⟨512*U^2*w^2-16*U*w^2-4096*U^3*w+256*U^2*w-96*U*w+2*w+
      512*U^2-32*U+4,by ring⟩
  obtain ⟨r,hr⟩ := hd
  let a := -4*U^2*r^2-2*U
  let b := -64*U^3*r^2+4*U^2*r^2-2*T+32*U^2
  have hp : Pt a b := by
    unfold Pt a b
    rw [hr] at hg
    convert hg using 1 <;> ring
  have hv : IsUnit (1+2*(U*r^2)) := odd_unit _
  have h₀ := diagonal hs hp (by exact ⟨-2*U^2*r^2-U,by unfold a;ring⟩) (by
    have he : 8*a = (1+2*(U*r^2))*(-16*U) := by unfold a; ring
    rw [he, ← (associated_unit_mul_right _ _ hv).dvd_iff_dvd_left]
    exact ⟨z+4*U^2*r^2-2*U,by unfold a b;linear_combination -2*hz⟩)
  have hU : U = 0 := by
    have he : (1+2*(U*r^2))*U = 0 := by
      apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
      unfold a at h₀
      linear_combination -h₀
    exact (mul_eq_zero.mp he).resolve_left hv.ne_zero
  rw [hw,hU] at hb
  apply mul_left_cancel₀ (show (2:R) ≠ 0 by norm_num)
  unfold B at hb
  linear_combination -hb

end CuboidBranch
end

section
open Polynomial CuboidLocal

namespace CuboidMatrix

local instance : DecidableEq R := Classical.decEq R

/-- 高三项系数移低两位。 -/
def high : (Fin 5 → R) →ₗ[R] R[X] :=
  (ofFn (R := R) 3).comp
    ({ toFun := fun v i => v ⟨i.val + 2, by omega⟩
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : (Fin 5 → R) →ₗ[R] (Fin 3 → R))

/-- 低两项取负。 -/
def low : (Fin 5 → R) →ₗ[R] R[X] :=
  -((ofFn (R := R) 2).comp
    ({ toFun := fun v i => v ⟨i.val, by omega⟩
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } : (Fin 5 → R) →ₗ[R] (Fin 2 → R)))

theorem high_degree (v : Fin 5 → R) : (high v).natDegree ≤ 2 := by
  exact Nat.le_of_lt_succ (ofFn_natDegree_lt (R := R) (n := 3) (by decide)
    (fun i => v ⟨i.val + 2, by omega⟩))

theorem low_degree (v : Fin 5 → R) : (low v).natDegree ≤ 1 := by
  change (-ofFn (R := R) 2 (fun i => v ⟨i.val, by omega⟩)).natDegree ≤ 1
  rw [natDegree_neg]
  exact Nat.le_of_lt_succ (ofFn_natDegree_lt (R := R) (n := 2) (by decide) _)

theorem split (v : Fin 5 → R) : X^2 * high v - low v = ofFn 5 v := by
  simp [high, low, ofFn_eq_sum_monomial, Fin.sum_univ_succ,
    ← C_mul_X_pow_eq_monomial]
  ring

/-- 模二为恒等的有限维线性映射是满射。 -/
theorem perturbation_surjective (g : (Fin 5 → R) →ₗ[R] (Fin 5 → R)) :
    Function.Surjective ((LinearMap.id : (Fin 5 → R) →ₗ[R] (Fin 5 → R)) + (2 : R) • g) := by
  classical
  let f : (Fin 5 → R) →ₗ[R] (Fin 5 → R) := LinearMap.id + (2 : R) • g
  let A := LinearMap.toMatrix' f
  have hbit2 : bit (2 : R) = 0 := CuboidLocal.bit_zero.mpr (dvd_refl 2)
  have ha : A.map bit = 1 := by
    ext i k
    simp [A, f, map_add, map_smul, LinearMap.toMatrix'_id, Matrix.map_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hbit2]
  have hu : IsUnit A.det := CuboidLocal.unit_iff.mpr (by
    rw [bit.map_det]
    change (A.map bit).det ≠ 0
    rw [ha, Matrix.det_one]
    exact one_ne_zero)
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr hu)
  intro y
  obtain ⟨v, hv⟩ := hs y
  exact ⟨v, (LinearMap.toMatrix'_mulVec f v).symm.trans hv⟩

theorem solve (F j D ρ : R[X]) (hF : F.Monic) (hf : F.natDegree = 5)
    (hj : j.natDegree ≤ 1) (hd : D.natDegree ≤ 1) :
    ∃ e m : R[X], e.natDegree ≤ 2 ∧ m.natDegree ≤ 1 ∧
    F ∣ X^2*(e-j*m-D)+2*(2*ρ*e-m-ρ^2) := by
  classical
  let r := modByMonicHom F
  let g : (Fin 5 → R) →ₗ[R] (Fin 5 → R) :=
    (toFn 5).comp (r.comp ((LinearMap.mulLeft R ρ).comp
      ((2 : R) • high + (LinearMap.mulLeft R j).comp low)))
  let b := ρ^2 - 2*ρ*D
  obtain ⟨v, hv⟩ := perturbation_surjective g (toFn 5 (r b))
  have rem_degree (p : R[X]) : (r p).natDegree < 5 := by
    have hF1 : F ≠ 1 := by
      intro hh
      rw [hh, natDegree_one] at hf
      omega
    simpa only [r, modByMonicHom_apply, hf] using natDegree_modByMonic_lt p hF hF1
  have reassemble (p : R[X]) : ofFn 5 (toFn 5 (r p)) = r p :=
    ofFn_comp_toFn_eq_id_of_natDegree_lt (rem_degree p)
  have hsmall : r (ofFn 5 v) = ofFn 5 v := by
    exact (modByMonic_eq_self_iff hF).mpr (by
      simpa [degree_eq_natDegree hF.ne_zero, hf] using ofFn_degree_lt v)
  have hv' : ofFn 5 v + (2 : R) • r (ρ * ((2 : R) • high v + j * low v)) = r b := by
    have hh := congrArg (ofFn 5) hv
    simpa only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
      map_add, map_smul, g, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      reassemble, mul_add, mul_smul_comm] using hh
  have hz : r (ofFn 5 v + (2 : R) • (ρ * ((2 : R) • high v + j * low v)) - b) = 0 := by
    rw [map_sub, map_add, map_smul, hsmall, hv', sub_self]
  have hdiv : F ∣ ofFn 5 v + (2 : R) • (ρ * ((2 : R) • high v + j * low v)) - b :=
    (modByMonic_eq_zero_iff_dvd hF).mp hz
  let e := (2 : R) • high v + j * low v + D
  refine ⟨e, low v, ?_, low_degree v, ?_⟩
  · apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · exact (natDegree_smul_le _ _).trans (high_degree v)
      · exact (natDegree_mul_le (p := j) (q := low v)).trans (by have := low_degree v; omega)
    · omega
  · have heq : X^2*(e-j*low v-D)+2*(2*ρ*e-low v-ρ^2) =
        2 * (ofFn 5 v + (2 : R) • (ρ * ((2 : R) • high v + j * low v)) - b) := by
      rw [← split v]
      simp only [e, b, smul_eq_C_mul, map_ofNat]
      ring
    rw [heq]
    exact dvd_mul_of_dvd_right hdiv 2

end CuboidMatrix
end

section
namespace CuboidJ
open CuboidLocal CuboidPoint Polynomial

lemma cancel_const {p q : R[X]} (hq : q.Monic) {r : R} (hr : r ≠ 0)
    (h : q ∣ C r * p) : q ∣ p := by
  apply (modByMonic_eq_zero_iff_dvd hq).mp
  have hz := (modByMonic_eq_zero_iff_dvd hq).mpr h
  rw [← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by simpa using hr)

lemma rem_degree (a b : R) (p : R[X]) : (p %ₘ G a b).natDegree ≤ 1 := by
  have hn : G a b ≠ 1 := by
    intro h
    have := degreeG a b
    rw [h, natDegree_one] at this
    omega
  have h := natDegree_modByMonic_lt p (monicG a b) hn
  rw [degreeG] at h
  omega

lemma linear_witness {a b : R} (hp : Pt a b) :
    ∃ c d : R, G a b ∣ F - 2*(C c*X+C d)^2 := by
  obtain ⟨V,hV⟩ := (pt_iff a b).mp hp
  obtain ⟨c,d,hcd⟩ := exists_eq_X_add_C_of_natDegree_le_one (rem_degree a b V)
  refine ⟨c,d,?_⟩
  have hm : AdjoinRoot.mk (G a b) (V %ₘ G a b) = AdjoinRoot.mk (G a b) V :=
    AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _)
  rw [hcd] at hm
  apply AdjoinRoot.mk_eq_zero.mp
  have hv := AdjoinRoot.mk_eq_zero.mpr hV
  simp only [map_sub, map_mul, map_ofNat, map_pow] at hv ⊢
  rw [hm]
  exact hv

lemma residue_conditions {a b c d : R}
    (h : G a b ∣ F - 2*(C c*X+C d)^2) :
    (8:R) ∣ d^2-1 ∧ (8:R) ∣ 2*c*d := by
  let K : R[X] := (X^2-2)*(X+1)
  have hh : G a b ∣ (C c*X+C d)^2-1+4*lin a b*K := by
    apply cancel_const (monicG a b) (r := 2) (by norm_num)
    convert dvd_sub (dvd_mul_right (G a b) K) h using 1 <;>
      simp only [G, F, K, map_ofNat] <;> ring
  obtain ⟨q,hq⟩ := map_dvd (Polynomial.mapRingHom (res 3)) hh
  have h0 := congrArg (fun p : (ZMod (2^3))[X] => p.coeff 0) hq
  have h1 := congrArg (fun p : (ZMod (2^3))[X] => p.coeff 1) hq
  norm_num [G, lin, K, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, map_ofNat, coeff_mul, coeff_one, Finset.Nat.sum_antidiagonal_succ, pow_two] at h0 h1
  have h8 : (8 : ZMod (2^3)) = 0 := by decide
  constructor
  · apply (show (res 3 (d^2-1) = 0) ↔ (8:R) ∣ d^2-1 by convert (res_zero (n := 3) (x := d^2-1)) using 1 <;> norm_num).mp
    simp only [map_sub, map_pow, map_one]
    linear_combination (norm := (ring_nf <;> simp [h8])) h0
  · apply (show (res 3 (2*c*d) = 0) ↔ (8:R) ∣ 2*c*d by convert (res_zero (n := 3) (x := 2*c*d)) using 1 <;> norm_num).mp
    simp only [map_mul, map_ofNat]
    linear_combination (norm := (ring_nf <;> simp [h8])) h1

lemma normalize_linear {a b c d : R}
    (h : G a b ∣ F - 2*(C c*X+C d)^2)
    (hc : (4:R) ∣ c) (hd : (4:R) ∣ d-1) :
    ∃ e f : R, G a b ∣ F-2*(1+4*(C e*X+C f))^2 := by
  obtain ⟨e,he⟩ := hc
  obtain ⟨f,hf⟩ := hd
  refine ⟨e,f,?_⟩
  have hv : C c*X+C d = (1+4*(C e*X+C f) : R[X]) := by
    rw [he, show d = 1+4*f by linear_combination hf]
    simp only [map_add, map_mul, map_one, map_ofNat]
    ring
  rwa [hv] at h

lemma normalized_witness {a b : R} (hp : Pt a b) :
    ∃ e f : R, G a b ∣ F-2*(1+4*(C e*X+C f))^2 := by
  obtain ⟨c,d,h⟩ := linear_witness hp
  obtain ⟨hd,hcd⟩ := residue_conditions h
  have hu : IsUnit d := by
    apply unit_iff.mpr
    obtain ⟨t,ht⟩ := hd
    have hb := congrArg bit ht
    intro hz
    have h8 : (8 : ZMod 2) = 0 := by decide
    simp only [map_sub, map_pow, map_one, map_mul, map_ofNat, hz] at hb
    rw [h8] at hb
    norm_num at hb
  have hc : (4:R) ∣ c := by
    have hh := hu.dvd_mul_right.mp hcd
    rw [show (8:R) = 2*4 by ring] at hh
    exact (mul_dvd_mul_iff_left (by norm_num : (2:R) ≠ 0)).mp hh
  have hsq : (res 2 d)^2 = 1 := by
    have hz := (res_zero (n := 2) (x := d^2-1)).mpr
      (dvd_trans (show (2:R)^2 ∣ 8 from ⟨2, by norm_num⟩) hd)
    simpa [map_sub, map_pow, sub_eq_zero] using hz
  have hfinite : ∀ z : ZMod (2^2), z^2=1 → z=1 ∨ z= -1 := by decide
  rcases hfinite _ hsq with hm | hm
  · apply normalize_linear h hc
    apply (show res 2 (d-1)=0 ↔ (4:R) ∣ d-1 by convert (res_zero (n := 2) (x := d-1)) using 1 <;> norm_num).mp
    simp [map_sub, hm]
  · have hn : G a b ∣ F-2*(C (-c)*X+C (-d))^2 := by
      convert h using 1 <;> simp only [map_neg] <;> ring
    apply normalize_linear hn (dvd_neg.mpr hc)
    apply (show res 2 (-d-1)=0 ↔ (4:R) ∣ -d-1 by convert (res_zero (n := 2) (x := -d-1)) using 1 <;> norm_num).mp
    simp [map_sub, map_neg, hm]

lemma linear_unit (a b e f : R) :
    IsUnit (AdjoinRoot.mk (G a b) (1+2*(C e*X+C f))) := by
  let α : R := 1+2*f
  let β : R := 2*e
  let N : R := α^2-8*a*α*β+8*b*β^2
  have hN : IsUnit N := by
    apply unit_iff.mpr
    have h2 : (2 : ZMod 2) = 0 := by decide
    have h8 : (8 : ZMod 2) = 0 := by decide
    simp only [N, α, β, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    rw [h2, h8]
    norm_num
  obtain ⟨t,ht⟩ := hN.exists_right_inv
  let H : R[X] := C t*(C (α-8*a*β)-C β*X)
  apply IsUnit.of_mul_eq_one (AdjoinRoot.mk (G a b) H)
  rw [← map_mul, ← map_one (AdjoinRoot.mk (G a b)), AdjoinRoot.mk_eq_mk]
  refine ⟨-C (t*β^2), ?_⟩
  have hct : C N*C t = (1:R[X]) := by rw [← map_mul, ht, map_one]
  calc
    (1+2*(C e*X+C f))*H-1 =
        C N*C t-1 + G a b*(-C (t*β^2)) := by
      dsimp [H, N, α, β]
      simp only [G, lin, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
      ring
    _ = _ := by rw [hct]; ring

lemma quotient_cancel_two {a b : R} {z : AdjoinRoot (G a b)}
    (h : 2*z=0) : z=0 := by
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    apply AdjoinRoot.mk_eq_zero.mpr
    apply cancel_const (monicG a b) (r := 2) (by norm_num)
    apply AdjoinRoot.mk_eq_zero.mp
    simpa only [map_mul, map_ofNat] using h

lemma mk_surj (a b : R) (z : AdjoinRoot (G a b)) :
    ∃ p : R[X], AdjoinRoot.mk (G a b) p = z := by
  induction z using AdjoinRoot.induction_on with
  | ih p => exact ⟨p,rfl⟩

theorem exists_j {a b : R} (hp : Pt a b) :
  ∃ j k : R[X], j.natDegree ≤ 1 ∧ k.natDegree ≤ 2 ∧
    4*j+X^2*j^2-2*((X^2-2)*(X+1)) = G a b * k := by
  obtain ⟨e,f,hV⟩ := normalized_witness hp
  let π := AdjoinRoot.mk (G a b)
  let x := π X
  let w := π (C e*X+C f)
  let D := π (lin a b)
  have hx : x^2+8*D=0 := by
    have hh : π (X^2+8*lin a b)=0 := AdjoinRoot.mk_self (f := G a b)
    rw [map_add, map_mul, map_pow, map_ofNat] at hh
    exact hh
  have hv : x^2*((x^2-2)*(x+1))+2-2*(1+4*w)^2=0 := by
    have hh := AdjoinRoot.mk_eq_zero.mpr hV
    have hF : F = X^2*((X^2-2)*(X+1))+2 := by unfold F; ring
    rw [hF] at hh
    simpa only [π, x, w, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one] using hh
  have hu : IsUnit (1+2*w) := by
    simpa only [π, w, map_add, map_one, map_mul, map_ofNat] using linear_unit a b e f
  obtain ⟨t,ht⟩ := hu.exists_right_inv
  let z := -((1+4*D)*(x+1))*t
  have hz : z*(1+2*w) = -(1+4*D)*(x+1) := by
    dsimp [z]
    calc
      _ = (-((1+4*D)*(x+1)))*((1+2*w)*t) := by ring
      _ = _ := by rw [ht]; ring
  have hzv : z*((1+4*w)+1)=(x^2-2)*(x+1) := by
    linear_combination 2*hz-(x+1)*hx
  have hcancel : 2*((1+2*w)*(2*((1+4*w)-1)-x^2*z))=0 := by
    linear_combination -hv-x^2*hzv
  have hbridge : x^2*z=2*((1+4*w)-1) := by
    have hh := quotient_cancel_two hcancel
    have he : (1+2*w)*(2*((1+4*w)-1)-x^2*z) = (1+2*w)*0 := by simpa using hh
    have hz0 := hu.mul_left_cancel he
    linear_combination -hz0
  have hfinal : 4*z+x^2*z^2-2*((x^2-2)*(x+1))=0 := by
    linear_combination z*hbridge+2*hzv
  obtain ⟨p,hp⟩ := mk_surj a b z
  let j := p %ₘ G a b
  have hj : π j=z := by
    exact (AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub p (G a b))).trans hp
  let L : R[X] := 4*j+X^2*j^2-2*((X^2-2)*(X+1))
  have hL : G a b ∣ L := by
    apply AdjoinRoot.mk_eq_zero.mp
    change π L=0
    dsimp [L]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, hj]
    exact hfinal
  have hjdeg : j.natDegree ≤ 1 := rem_degree a b p
  have hLdeg : L.natDegree ≤ 4 := by
    dsimp [L]
    compute_degree! <;> omega
  refine ⟨j,L /ₘ G a b,hjdeg,?_,?_⟩
  · rw [natDegree_divByMonic _ (monicG a b), degreeG]
    omega
  · have hh := modByMonic_add_div L (G a b)
    rw [(modByMonic_eq_zero_iff_dvd (monicG a b)).mpr hL, zero_add] at hh
    exact hh.symm

end CuboidJ
end

section
open Polynomial
open scoped WithZero

namespace CuboidParity

private theorem val_mul_lt {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)
    {x y : K} (hx : v x < 1) (hy : v y ≤ 1) : v (x * y) < 1 := by
  rw [map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hx hy

private theorem val_mul_le {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)
    {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x * y) ≤ 1 := by
  rw [map_mul]
  exact mul_le_one₀ hx zero_le hy

private theorem horner_integral {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)
    {a b t : K} (ha : v a < 1) (hb : v b < 1) (ht : v t ≤ 1)
    (z : QuadraticAlgebra K (-b) (-a)) (hr : v z.re ≤ 1) (hi : v z.im ≤ 1) :
    v (algebraMap K _ t + QuadraticAlgebra.omega * z).re ≤ 1 ∧
    v (algebraMap K _ t + QuadraticAlgebra.omega * z).im ≤ 1 := by
  constructor
  · simpa using v.map_add_le ht (val_mul_le v (x := -b) (by simpa using hb.le) hi)
  · simpa using v.map_add_le hr (val_mul_le v (x := -a) (by simpa using ha.le) hi)

private theorem horner_unit {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)
    {a b t : K} (ha : v a < 1) (hb : v b < 1) (ht : v t = 1)
    (z : QuadraticAlgebra K (-b) (-a)) (hr : v z.re ≤ 1) (hi : v z.im ≤ 1) :
    v (algebraMap K _ t + QuadraticAlgebra.omega * z).re = 1 ∧
    v (algebraMap K _ t + QuadraticAlgebra.omega * z).im ≤ 1 := by
  constructor
  · have hm : v ((-b) * z.im) < v t := by
      rw [ht]
      exact val_mul_lt v (by simpa using hb) hi
    simpa using (v.map_add_eq_of_lt_left hm).trans ht
  · exact (horner_integral v ha hb ht.le z hr hi).2

private theorem norm_unit {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)
    {a b : K} (ha : v a < 1) (hb : v b < 1)
    (z : QuadraticAlgebra K (-b) (-a)) (hr : v z.re = 1) (hi : v z.im ≤ 1) :
    v z.norm = 1 := by
  have hrr : v (z.re * z.re) = 1 := by simp [map_mul, hr]
  have har : v ((-a) * z.re * z.im) < 1 :=
    val_mul_lt v (val_mul_lt v (by simpa using ha) hr.le) hi
  have hbi : v ((-b) * z.im * z.im) < 1 :=
    val_mul_lt v (val_mul_lt v (by simpa using hb) hi) hi
  have hs : v (z.re * z.re + (-a) * z.re * z.im) = 1 := by
    exact (v.map_add_eq_of_lt_left (hrr ▸ har)).trans hrr
  rw [QuadraticAlgebra.norm_def]
  exact (v.map_sub_eq_of_lt_left (hs ▸ hbi)).trans hs

/-- 二次式的两个系数赋值均小于一时的局部奇偶性。 -/
private theorem even_val_of_small_poly {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) (hv : v 2 = 1)
    (a b l₀ l₁ l₂ l₃ l₄ : K) (Q : K[X])
    (ha : v a < 1) (hb : v b < 1)
    (h₀ : v l₀ = 1) (h₁ : v l₁ ≤ 1) (h₂ : v l₂ ≤ 1)
    (h₃ : v l₃ ≤ 1) (h₄ : v l₄ = 1)
    (h : (X^2 + C a * X + C b) ∣
      X * (C l₀ + C l₁ * X + C l₂ * X^2 + C l₃ * X^3 + C l₄ * X^4) -
      C 2 * Q^2) : IsSquare (v b) := by
  let A := QuadraticAlgebra K (-b) (-a)
  letI : CommRing A := inferInstanceAs (CommRing (QuadraticAlgebra K (-b) (-a)))
  letI : Algebra K A := inferInstanceAs (Algebra K (QuadraticAlgebra K (-b) (-a)))
  let e : K →+* A := algebraMap K A
  let x : A := QuadraticAlgebra.omega
  let z₄ : A := e l₄
  let z₃ : A := e l₃ + x * z₄
  let z₂ : A := e l₂ + x * z₃
  let z₁ : A := e l₁ + x * z₂
  let z₀ : A := e l₀ + x * z₁
  have hz₄ : v z₄.re ≤ 1 ∧ v z₄.im ≤ 1 := by simp [z₄, e, A, h₄]
  have hz₃ := horner_integral v ha hb h₃ z₄ hz₄.1 hz₄.2
  have hz₂ := horner_integral v ha hb h₂ z₃ hz₃.1 hz₃.2
  have hz₁ := horner_integral v ha hb h₁ z₂ hz₂.1 hz₂.2
  have hz₀ := horner_unit v ha hb h₀ z₁ hz₁.1 hz₁.2
  have hn : v z₀.norm = 1 := norm_unit v ha hb z₀ hz₀.1 hz₀.2
  have hx : eval₂ e x (X^2 + C a * X + C b) = 0 := by
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    change QuadraticAlgebra.omega ^ 2 + algebraMap K A a * QuadraticAlgebra.omega +
      algebraMap K A b = 0
    ext <;> simp [A, pow_two] <;> ring
  have hf := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero e x h hx
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at hf
  have hz : x * z₀ = e 2 * (eval₂ e x Q)^2 := by
    apply sub_eq_zero.mp
    convert hf using 1 <;> dsimp [z₀, z₁, z₂, z₃, z₄] <;> ring
  have hnx : x.norm = b := by simp [x, QuadraticAlgebra.norm_def]
  have he2 : (e 2).norm = (2 : K)^2 := QuadraticAlgebra.norm_algebraMap 2
  have hnz := congrArg (fun z : A => v z.norm) hz
  simp only [map_mul, map_pow, hnx, hn, he2, hv, one_pow, one_mul, mul_one] at hnz
  exact ⟨v (eval₂ e x Q).norm, by simpa [pow_two] using hnz⟩


/-- 二次式的两个系数赋值均小于一时的局部奇偶性。 -/
theorem even_val_of_small {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) (hv : v 2 = 1)
    (a b l₀ l₁ l₂ l₃ l₄ c d : K)
    (ha : v a < 1) (hb : v b < 1)
    (h₀ : v l₀ = 1) (h₁ : v l₁ ≤ 1) (h₂ : v l₂ ≤ 1)
    (h₃ : v l₃ ≤ 1) (h₄ : v l₄ = 1)
    (h : (X^2 + C a * X + C b) ∣
      X * (C l₀ + C l₁ * X + C l₂ * X^2 + C l₃ * X^3 + C l₄ * X^4) -
      C 2 * (C c * X + C d)^2) : IsSquare (v b) := by
  let A := QuadraticAlgebra K (-b) (-a)
  letI : CommRing A := inferInstanceAs (CommRing (QuadraticAlgebra K (-b) (-a)))
  letI : Algebra K A := inferInstanceAs (Algebra K (QuadraticAlgebra K (-b) (-a)))
  let e : K →+* A := algebraMap K A
  let x : A := QuadraticAlgebra.omega
  let z₄ : A := e l₄
  let z₃ : A := e l₃ + x * z₄
  let z₂ : A := e l₂ + x * z₃
  let z₁ : A := e l₁ + x * z₂
  let z₀ : A := e l₀ + x * z₁
  have hz₄ : v z₄.re ≤ 1 ∧ v z₄.im ≤ 1 := by simp [z₄, e, A, h₄]
  have hz₃ := horner_integral v ha hb h₃ z₄ hz₄.1 hz₄.2
  have hz₂ := horner_integral v ha hb h₂ z₃ hz₃.1 hz₃.2
  have hz₁ := horner_integral v ha hb h₁ z₂ hz₂.1 hz₂.2
  have hz₀ := horner_unit v ha hb h₀ z₁ hz₁.1 hz₁.2
  have hn : v z₀.norm = 1 := norm_unit v ha hb z₀ hz₀.1 hz₀.2
  have hx : eval₂ e x (X^2 + C a * X + C b) = 0 := by
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    change QuadraticAlgebra.omega ^ 2 + algebraMap K A a * QuadraticAlgebra.omega +
      algebraMap K A b = 0
    ext <;> simp [A, pow_two] <;> ring
  have hf := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero e x h hx
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at hf
  have hz : x * z₀ = e 2 * (e c * x + e d)^2 := by
    apply sub_eq_zero.mp
    convert hf using 1 <;> dsimp [z₀, z₁, z₂, z₃, z₄] <;> ring
  have hnx : x.norm = b := by simp [x, QuadraticAlgebra.norm_def]
  have he2 : (e 2).norm = (2 : K)^2 := QuadraticAlgebra.norm_algebraMap 2
  have hnz := congrArg (fun z : A => v z.norm) hz
  simp only [map_mul, map_pow, hnx, hn, he2, hv, one_pow, one_mul, mul_one] at hnz
  exact ⟨v (e c * x + e d).norm, by simpa [pow_two] using hnz⟩


private theorem eval_bound {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) (p : K[X]) :
    ∃ M : ℤᵐ⁰, M ≠ 0 ∧ ∀ x : K, v x ≤ 1 → v (p.eval x) ≤ M := by
  let M := max 1 (p.support.sup fun i => v (p.coeff i))
  have hM : (1 : ℤᵐ⁰) ≤ M := le_max_left _ _
  refine ⟨M, ne_of_gt (lt_of_lt_of_le zero_lt_one hM), ?_⟩
  intro x hx
  rw [eval_eq_sum, Polynomial.sum_def]
  apply v.map_sum_le
  intro i hi
  rw [map_mul, map_pow]
  calc
    v (p.coeff i) * v x ^ i ≤ v (p.coeff i) :=
      mul_le_of_le_one_right' (pow_le_one₀ zero_le hx)
    _ ≤ M := (Finset.le_sup (f := fun i => v (p.coeff i)) hi).trans (le_max_right _ _)

private theorem approx_small_root {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)
    (a b : K) (ha : 1 ≤ v a) (hb : v b < v a) (hb0 : v b ≠ 0)
    (ε : ℤᵐ⁰) (hε : ε ≠ 0) :
    ∃ x : K, v x = v b / v a ∧ v (x^2 + a*x + b) < ε := by
  have ha0 : v a ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ha)
  have haK : a ≠ 0 := by intro h; simpa [h] using ha0
  let r := v b / v a
  have hr0 : r ≠ 0 := div_ne_zero hb0 ha0
  have hr : r < 1 := (div_lt_one₀ (pos_iff_ne_zero.mpr ha0)).mpr hb
  have hra : r < v a := hr.trans_le ha
  let q := r / v a
  have hq : q < 1 := (div_lt_one₀ (pos_iff_ne_zero.mpr ha0)).mpr hra
  have hrb : r * v a = v b := div_mul_cancel₀ _ ha0
  have hstep : ∀ x : K, v x = r →
      v (-(b + x^2)/a) = r ∧
      v ((-(b + x^2)/a)^2 + a*(-(b + x^2)/a) + b) ≤
        v (x^2 + a*x + b) * q := by
    intro x hx
    let y := -(b + x^2)/a
    have hxx : v (x^2) < v b := by
      rw [map_pow, hx, pow_two, ← hrb]
      exact mul_lt_mul_of_pos_left hra (pos_iff_ne_zero.mpr hr0)
    have hy : v y = r := by
      dsimp [y, r]
      rw [map_div₀, v.map_neg, v.map_add_eq_of_lt_left hxx]
    refine ⟨hy, ?_⟩
    change v (y^2 + a*y + b) ≤ _
    have he : y^2 + a*y + b = (-(x^2+a*x+b)/a)*(y+x) := by
      dsimp [y]
      field_simp
      <;> ring
    rw [he, map_mul, map_div₀, v.map_neg]
    calc
      v (x^2+a*x+b) / v a * v (y+x) ≤ v (x^2+a*x+b) / v a * r :=
        mul_le_mul' le_rfl (v.map_add_le (le_of_eq hy) (le_of_eq hx))
      _ = v (x^2+a*x+b) * q := by dsimp [q]; simp only [div_eq_mul_inv]; ac_rfl
  have hex : ∀ n : ℕ, ∃ x : K, v x = r ∧
      v (x^2+a*x+b) ≤ r^2*q^n := by
    intro n
    induction n with
    | zero =>
      refine ⟨-b/a, ?_, ?_⟩
      · simp [r, map_div₀]
      · have he : (-b/a)^2 + a*(-b/a)+b = (-b/a)^2 := by field_simp; ring
        rw [he]
        simp [r, map_div₀, map_pow]
    | succ n ih =>
      obtain ⟨x, hx, he⟩ := ih
      refine ⟨-(b+x^2)/a, (hstep x hx).1, ?_⟩
      calc
        _ ≤ v (x^2+a*x+b)*q := (hstep x hx).2
        _ ≤ (r^2*q^n)*q := mul_le_mul' he le_rfl
        _ = r^2*q^(n+1) := by simp only [pow_succ, mul_assoc]
  obtain ⟨n, hn⟩ := exists_pow_lt₀ hq (Units.mk0 (ε / r^2) (div_ne_zero hε (pow_ne_zero _ hr0)))
  obtain ⟨x, hx, he⟩ := hex n
  refine ⟨x, hx, he.trans_lt ?_⟩
  change r^2*q^n < ε
  calc
    r^2*q^n < r^2*(ε/r^2) := mul_lt_mul_of_pos_left hn (pow_pos (pos_iff_ne_zero.mpr hr0) _)
    _ = ε := mul_div_cancel₀ _ (pow_ne_zero _ hr0)


private theorem quartic_unit {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)
    (l₀ l₁ l₂ l₃ l₄ x : K) (hx : v x < 1)
    (h₀ : v l₀ = 1) (h₁ : v l₁ ≤ 1) (h₂ : v l₂ ≤ 1)
    (h₃ : v l₃ ≤ 1) (h₄ : v l₄ ≤ 1) :
    v (l₀ + l₁*x + l₂*x^2 + l₃*x^3 + l₄*x^4) = 1 := by
  have h3 := v.map_add_le h₃ (val_mul_le v hx.le h₄)
  have h2 := v.map_add_le h₂ (val_mul_le v hx.le h3)
  have h1 := v.map_add_le h₁ (val_mul_le v hx.le h2)
  have ht : v (x * (l₁ + x * (l₂ + x * (l₃ + x*l₄)))) < v l₀ := by
    rw [h₀]
    exact val_mul_lt v hx h1
  convert (v.map_add_eq_of_lt_left ht).trans h₀ using 1 <;> congr 1 <;> ring

private theorem small_root_square {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)
    (hv : v 2 = 1) (a b l₀ l₁ l₂ l₃ l₄ : K) (Q : K[X])
    (ha : 1 ≤ v a) (hb : v b < v a) (hb0 : v b ≠ 0)
    (h₀ : v l₀ = 1) (h₁ : v l₁ ≤ 1) (h₂ : v l₂ ≤ 1)
    (h₃ : v l₃ ≤ 1) (h₄ : v l₄ ≤ 1)
    (h : (X^2 + C a * X + C b) ∣
      X * (C l₀ + C l₁ * X + C l₂ * X^2 + C l₃ * X^3 + C l₄ * X^4) -
      C 2 * Q^2) : IsSquare (v b / v a) := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨M, hM, hbound⟩ := eval_bound v P
  have ha0 : v a ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ha)
  have hr0 : v b / v a ≠ 0 := div_ne_zero hb0 ha0
  obtain ⟨x, hx, herr⟩ := approx_small_root v a b ha hb hb0
    ((v b / v a) / M) (div_ne_zero hr0 hM)
  have hx1 : v x < 1 := by rw [hx]; exact (div_lt_one₀ (pos_iff_ne_zero.mpr ha0)).mpr hb
  have hL : v (x * (l₀ + l₁*x + l₂*x^2 + l₃*x^3 + l₄*x^4)) = v b / v a := by
    rw [map_mul, quartic_unit v _ _ _ _ _ _ hx1 h₀ h₁ h₂ h₃ h₄, mul_one, hx]
  have he := congrArg (eval x) hP
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at he
  have hdiff : v (x * (l₀ + l₁*x + l₂*x^2 + l₃*x^3 + l₄*x^4) - 2*(Q.eval x)^2) < v b / v a := by
    rw [he, map_mul]
    calc
      _ ≤ v (x^2+a*x+b)*M := mul_le_mul' le_rfl (hbound x hx1.le)
      _ < ((v b / v a) / M)*M := mul_lt_mul_of_pos_right herr (pos_iff_ne_zero.mpr hM)
      _ = v b / v a := div_mul_cancel₀ _ hM
  have hs := v.map_sub_eq_of_lt_left (hL ▸ hdiff)
  rw [sub_sub_cancel] at hs
  rw [map_mul, map_pow, hv, one_mul, hL] at hs
  exact ⟨v (Q.eval x), by simpa [pow_two] using hs.symm⟩


private theorem reciprocal_dvd {K : Type} [Field K]
    (a b l₀ l₁ l₂ l₃ l₄ : K) (Q : K[X]) (hb : b ≠ 0) (hQ : Q.natDegree ≤ 3)
    (h : (X^2 + C a * X + C b) ∣
      X * (C l₀ + C l₁ * X + C l₂ * X^2 + C l₃ * X^3 + C l₄ * X^4) -
      C 2 * Q^2) :
    (X^2 + C (a/b) * X + C (1/b)) ∣
      X * (C l₄ + C l₃ * X + C l₂ * X^2 + C l₁ * X^3 + C l₀ * X^4) -
      C 2 * (Q.reflect 3)^2 := by
  let f : K[X] := X^2 + C a * X + C b
  let F : K[X] := X * (C l₀ + C l₁ * X + C l₂ * X^2 + C l₃ * X^3 + C l₄ * X^4) - C 2 * Q^2
  have hfdeg : f.natDegree = 2 := by dsimp [f]; compute_degree!
  have hf0 : f ≠ 0 := by intro he; simp [he] at hfdeg
  have hFdeg : F.natDegree ≤ 6 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · compute_degree!
    · exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le 2 hQ)
  obtain ⟨P, hP⟩ := h
  have hP' : F = f * P := hP
  have hPdeg : P.natDegree ≤ 4 := by
    by_cases hp : P = 0
    · simp [hp]
    · rw [hP', natDegree_mul hf0 hp, hfdeg] at hFdeg
      omega
  have he : F.reflect 6 = f.reflect 2 * P.reflect 4 := by
    rw [hP']
    exact reflect_mul _ _ hfdeg.le hPdeg
  have hfr : f.reflect 2 = C b * (X^2 + C (a/b)*X + C (1/b)) := by
    have h1 : C b * C (a/b) = (C a : K[X]) := by rw [← C_mul, mul_div_cancel₀ _ hb]
    have h2 : C b * C (1/b) = (1 : K[X]) := by rw [← C_mul, mul_div_cancel₀ _ hb, C_1]
    dsimp [f]
    rw [reflect_add, reflect_add, reflect_monomial, show C a * X = C a * X^1 by simp,
      reflect_C_mul_X_pow, reflect_C]
    rw [show revAt 2 2 = 0 from rfl, show revAt 2 1 = 1 from rfl]
    simp only [pow_zero, pow_one]
    symm
    calc
      _ = C b * X^2 + (C b * C (a/b))*X + C b * C (1/b) := by ring
      _ = _ := by rw [h1, h2]; ring
  have hFr : F.reflect 6 =
      X * (C l₄ + C l₃ * X + C l₂ * X^2 + C l₁ * X^3 + C l₀ * X^4) -
      C 2 * (Q.reflect 3)^2 := by
    have hexpand : (X : K[X]) * (C l₀ + C l₁ * X + C l₂ * X^2 + C l₃ * X^3 + C l₄ * X^4) =
        C l₀ * X^1 + C l₁ * X^2 + C l₂ * X^3 + C l₃ * X^4 + C l₄ * X^5 := by ring
    dsimp [F]
    rw [reflect_sub, reflect_C_mul, hexpand]
    simp only [reflect_add, reflect_C_mul_X_pow]
    rw [show revAt 6 1 = 5 from rfl, show revAt 6 2 = 4 from rfl,
      show revAt 6 3 = 3 from rfl, show revAt 6 4 = 2 from rfl,
      show revAt 6 5 = 1 from rfl]
    simp only [pow_one]
    rw [pow_two Q, reflect_mul Q Q hQ hQ]
    ring
  rw [← hFr, he, hfr]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _


private theorem even_val_lt_one_poly {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)
    (hv : v 2 = 1) (a b l₀ l₁ l₂ l₃ l₄ : K) (Q : K[X])
    (hQ : Q.natDegree ≤ 3) (hb : v b < 1)
    (h₀ : v l₀ = 1) (h₁ : v l₁ ≤ 1) (h₂ : v l₂ ≤ 1)
    (h₃ : v l₃ ≤ 1) (h₄ : v l₄ = 1)
    (h : (X^2 + C a * X + C b) ∣
      X * (C l₀ + C l₁ * X + C l₂ * X^2 + C l₃ * X^3 + C l₄ * X^4) -
      C 2 * Q^2) : IsSquare (v b) := by
  by_cases hb0 : v b = 0
  · rw [hb0]; exact ⟨0, by simp⟩
  by_cases ha : v a < 1
  · exact even_val_of_small_poly v hv a b l₀ l₁ l₂ l₃ l₄ Q ha hb h₀ h₁ h₂ h₃ h₄ h
  have ha : 1 ≤ v a := le_of_not_gt ha
  have hsmall := small_root_square v hv a b l₀ l₁ l₂ l₃ l₄ Q ha (hb.trans_le ha)
    hb0 h₀ h₁ h₂ h₃ h₄.le h
  by_cases ha1 : v a = 1
  · simpa [ha1] using hsmall
  have ha1 : 1 < v a := lt_of_le_of_ne ha (Ne.symm ha1)
  have hbK : b ≠ 0 := by intro he; simp [he] at hb0
  have hr := reciprocal_dvd a b l₀ l₁ l₂ l₃ l₄ Q hbK hQ h
  have ha' : 1 ≤ v (a/b) := by
    rw [map_div₀]
    exact ((one_lt_div₀ (pos_iff_ne_zero.mpr hb0)).mpr (hb.trans ha1)).le
  have hb' : v (1/b) < v (a/b) := by
    rw [map_div₀, map_div₀, map_one]
    exact (div_lt_div_iff_of_pos_right (pos_iff_ne_zero.mpr hb0)).mpr ha1
  have hb0' : v (1/b) ≠ 0 := by simp [map_div₀, hb0]
  have hs := small_root_square v hv (a/b) (1/b) l₄ l₃ l₂ l₁ l₀ (Q.reflect 3)
    ha' hb' hb0' h₄ h₃ h₂ h₁ h₀.le hr
  simp only [map_div₀, map_one, div_div_div_cancel_right₀ hb0, one_div] at hs
  have hsa : IsSquare (v a) := by simpa [hb0] using hs.inv
  have ha0 : v a ≠ 0 := ne_of_gt (zero_lt_one.trans ha1)
  simpa only [div_mul_cancel₀ _ ha0] using hsmall.mul hsa

set_option maxHeartbeats 800000 in
/-- 在给定五次多项式的二次因子中，常数项的整数乘法赋值为平方。 -/
private theorem even_val_poly {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) (hv : v 2 = 1)
    (a b l₀ l₁ l₂ l₃ l₄ : K) (Q : K[X]) (hQ : Q.natDegree ≤ 3)
    (h₀ : v l₀ = 1) (h₁ : v l₁ ≤ 1) (h₂ : v l₂ ≤ 1) (h₃ : v l₃ ≤ 1) (h₄ : v l₄ = 1)
    (h : (X^2 + C a * X + C b) ∣
      X * (C l₀ + C l₁ * X + C l₂ * X^2 + C l₃ * X^3 + C l₄ * X^4) -
      C 2 * Q^2) : IsSquare (v b) := by
  rcases lt_trichotomy (v b) 1 with hb | hb | hb
  · exact even_val_lt_one_poly v hv a b l₀ l₁ l₂ l₃ l₄ Q hQ hb
      h₀ h₁ h₂ h₃ h₄ h
  · rw [hb]; exact IsSquare.one
  · have hb0 : v b ≠ 0 := ne_of_gt (zero_lt_one.trans hb)
    have hbK : b ≠ 0 := by intro he; simp [he] at hb0
    have hr := reciprocal_dvd a b l₀ l₁ l₂ l₃ l₄ Q hbK hQ h
    have hQr : (Q.reflect 3).natDegree ≤ 3 :=
      natDegree_reflect_le.trans (max_le le_rfl hQ)
    have hb' : v (1/b) < 1 := by
      simpa only [map_div₀, map_inv₀, map_one, one_div] using inv_lt_one_of_one_lt₀ hb
    have hs := even_val_lt_one_poly v hv (a/b) (1/b) l₄ l₃ l₂ l₁ l₀
      (Q.reflect 3) hQr hb' h₄ h₃ h₂ h₁ h₀ hr
    simpa only [map_div₀, map_inv₀, map_one, one_div, inv_inv] using hs.inv

/-- 在给定五次多项式的二次因子中，常数项的整数乘法赋值为平方。 -/
theorem even_val {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) (hv : v 2 = 1)
    (a b l₀ l₁ l₂ l₃ l₄ c d : K)
    (h₀ : v l₀ = 1) (h₁ : v l₁ ≤ 1) (h₂ : v l₂ ≤ 1) (h₃ : v l₃ ≤ 1) (h₄ : v l₄ = 1)
    (h : (X^2 + C a * X + C b) ∣
      X * (C l₀ + C l₁ * X + C l₂ * X^2 + C l₃ * X^3 + C l₄ * X^4) -
      C 2 * (C c * X + C d)^2) : IsSquare (v b) := by
  exact even_val_poly v hv a b l₀ l₁ l₂ l₃ l₄ (C c * X + C d)
    (by compute_degree!) h₀ h₁ h₂ h₃ h₄ h

end CuboidParity
end

section
/- 数域单位群的平方类代表及其有限计数。 -/

open scoped NumberField BigOperators WithZero

namespace CuboidUnits

/-- 整数幂模平方仅取决于指数的奇偶性。 -/
theorem zpow_mod_two {G : Type*} [CommGroup G] (g : G) (n : ℤ) :
    g ^ n = g ^ (n % 2) * (g ^ (n / 2)) ^ (2 : ℕ) := by
  calc
    g ^ n = g ^ (n % 2 + n / 2 * 2) := by congr 1; omega
    _ = _ := by rw [zpow_add, zpow_mul]; simp only [zpow_ofNat]

/-- 将任意有限指标族填充到指定长度。 -/
theorem pad_representatives {A B : Type*} [Fintype A] [Nonempty B]
    (n : ℕ) (h : Fintype.card A ≤ n) (r : A → B) :
    ∃ s : Fin n → B, ∀ a, ∃ i, s i = r a := by
  classical
  let e := Fintype.equivFin A
  let s : Fin n → B := fun i =>
    if hi : i.val < Fintype.card A then r (e.symm ⟨i.val, hi⟩)
    else Classical.choice (inferInstance : Nonempty B)
  refine ⟨s, fun a => ⟨⟨(e a).val, lt_of_lt_of_le (e a).isLt h⟩, ?_⟩⟩
  simp [s]

variable (K : Type*) [Field K] [NumberField K]

/-- Dirichlet 单位群在模平方意义下有至多 `2^(rank+1)` 个代表。 -/
theorem units_square_representatives :
    ∃ r : (Fin 2 × (Fin (NumberField.Units.rank K) → Fin 2)) → (𝓞 K)ˣ,
      ∀ u : (𝓞 K)ˣ, ∃ i, ∃ v : (𝓞 K)ˣ, u = r i * v ^ 2 := by
  classical
  obtain ⟨g, hg⟩ := exists_zpow_surjective (NumberField.Units.torsion K)
  let r : (Fin 2 × (Fin (NumberField.Units.rank K) → Fin 2)) → (𝓞 K)ˣ :=
    fun i => (g.val ^ (i.1.val : ℤ)) *
      ∏ j, NumberField.Units.fundSystem K j ^ (i.2 j).val
  refine ⟨r, ?_⟩
  intro u
  obtain ⟨⟨ζ, f⟩, hu, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  obtain ⟨n, hn⟩ := hg ζ
  let a : Fin 2 := ⟨(n % 2).toNat, by omega⟩
  let b : Fin (NumberField.Units.rank K) → Fin 2 :=
    fun j => ⟨(f j % 2).toNat, by omega⟩
  refine ⟨(a, b), g.val ^ (n / 2) *
    ∏ j, NumberField.Units.fundSystem K j ^ (f j / 2), ?_⟩
  have ha : (a.val : ℤ) = n % 2 := by dsimp [a]; omega
  have hb (j) : ((b j).val : ℤ) = f j % 2 := by dsimp [b]; omega
  have hz : (ζ : (𝓞 K)ˣ) = g.val ^ n := by rw [← hn]; rfl
  rw [hu, hz, zpow_mod_two g.val n]
  simp only [r, ha, mul_pow, ← Finset.prod_pow]
  simp_rw [← zpow_natCast, hb]
  simp_rw [zpow_mod_two (NumberField.Units.fundSystem K _) (f _)]
  rw [Finset.prod_mul_distrib]
  ac_rfl

/-- 单位秩至多二时，八个单位足以代表全部单位平方类。 -/
theorem units_eight_representatives (hr : NumberField.Units.rank K ≤ 2) :
    ∃ r : Fin 8 → (𝓞 K)ˣ,
      ∀ u : (𝓞 K)ˣ, ∃ i, ∃ v : (𝓞 K)ˣ, u = r i * v ^ 2 := by
  classical
  obtain ⟨r, hr'⟩ := units_square_representatives K
  have hc : Fintype.card (Fin 2 × (Fin (NumberField.Units.rank K) → Fin 2)) ≤ 8 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    have hh : 2 ^ NumberField.Units.rank K ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hr
    omega
  obtain ⟨s, hs⟩ := pad_representatives 8 hc r
  refine ⟨s, fun u => ?_⟩
  obtain ⟨a, v, hv⟩ := hr' u
  obtain ⟨i, hi⟩ := hs a
  exact ⟨i, v, by rw [hi]; exact hv⟩

/-- 加入两个给定元素的奇偶次幂后，至多需要三十二个平方类代表。
此引理只做计数；将赋值条件化为这里的分解条件需要独立证明。 -/
theorem thirtytwo_representatives_of_decomposition
    (hr : NumberField.Units.rank K ≤ 2) (p q : K) :
    ∃ r : Fin 32 → K, ∀ x : K,
      (∃ u : (𝓞 K)ˣ, ∃ a b : Fin 2, ∃ z : K,
        x = (u : K) * p ^ a.val * q ^ b.val * z ^ 2) →
      ∃ i : Fin 32, ∃ y : K, x = r i * y ^ 2 := by
  classical
  obtain ⟨u, hu⟩ := units_eight_representatives K hr
  let r : Fin 8 × Fin 2 × Fin 2 → K :=
    fun i => (u i.1 : K) * p ^ i.2.1.val * q ^ i.2.2.val
  obtain ⟨s, hs⟩ := pad_representatives 32
    (by simp : Fintype.card (Fin 8 × Fin 2 × Fin 2) ≤ 32) r
  refine ⟨s, ?_⟩
  rintro x ⟨v, a, b, z, rfl⟩
  obtain ⟨i, w, hw⟩ := hu v
  obtain ⟨j, hj⟩ := hs (i, a, b)
  refine ⟨j, (w : K) * z, ?_⟩
  rw [hw, NumberField.Units.coe_mul, NumberField.Units.coe_pow, hj]
  dsimp [r]
  ring

/-- 非零平方的对数为偶数，因而负对数至少为二。 -/
theorem square_le_exp_neg_two {a : ℤᵐ⁰} (ha : a ≠ 0)
    (hs : IsSquare a) (hlt : a < 1) : a ≤ WithZero.exp (-2 : ℤ) := by
  obtain ⟨b, hb⟩ := hs
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb; exact ha hb
  have he := congrArg WithZero.log hb
  rw [WithZero.log_mul hb0 hb0] at he
  have hn : WithZero.log a < 0 := by
    simpa using (WithZero.log_lt_iff_lt_exp ha).2 hlt
  apply (WithZero.log_le_iff_le_exp ha).1
  omega

/-- 若素理想赋值为平方且素元整除该元素，则素元的平方也整除它。 -/
theorem prime_sq_dvd_of_square_valuation
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (t a : 𝓞 K)
    (hv : v.asIdeal = Ideal.span {t}) (ha : a ≠ 0) (ht : t ∣ a)
    (hs : IsSquare (v.valuation K (a : K))) : t ^ 2 ∣ a := by
  rw [v.valuation_of_algebraMap] at hs
  have hlt : v.intValuation a < 1 :=
    (v.intValuation_lt_one_iff_mem a).2 (by simpa [hv, Ideal.mem_span_singleton] using ht)
  have hle := square_le_exp_neg_two (v.intValuation_ne_zero a ha) hs hlt
  have hm := (v.intValuation_le_pow_iff_mem a 2).1 hle
  simpa [hv, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hm

variable [IsPrincipalIdealRing (𝓞 K)]

/-- 赋值在两个指定素元之外为平方时，整元素只有这两个素元的非平方部分。 -/
theorem integral_decomposition (p q : 𝓞 K) (hp : Prime p) (hq : Prime q)
    (a : 𝓞 K) (ha : a ≠ 0)
    (hs : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      v.valuation K (p : K) = 1 → v.valuation K (q : K) = 1 →
      IsSquare (v.valuation K (a : K))) :
    ∃ u : (𝓞 K)ˣ, ∃ m n : ℕ, ∃ z : 𝓞 K,
      a = (u : 𝓞 K) * p ^ m * q ^ n * z ^ 2 := by
  classical
  induction a using (wellFounded_dvdNotUnit (α := 𝓞 K)).induction with
  | h a ih =>
    by_cases hu : IsUnit a
    · obtain ⟨u, rfl⟩ := hu
      exact ⟨u, 0, 0, 1, by simp⟩
    by_cases hpa : p ∣ a
    · obtain ⟨b, hab⟩ := hpa
      have hb : b ≠ 0 := by intro h; simp [h] at hab; exact ha hab
      have hrel : DvdNotUnit b a := ⟨hb, p, hp.not_isUnit, by rw [hab, mul_comm]⟩
      have hbs : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          v.valuation K (p : K) = 1 → v.valuation K (q : K) = 1 →
          IsSquare (v.valuation K (b : K)) := by
        intro v hvp hvq
        have hh := hs v hvp hvq
        simpa [hab, map_mul, hvp] using hh
      obtain ⟨u, m, n, z, hz⟩ := ih b hrel hb hbs
      refine ⟨u, m + 1, n, z, ?_⟩
      rw [hab, hz, pow_succ]
      ring
    by_cases hqa : q ∣ a
    · obtain ⟨b, hab⟩ := hqa
      have hb : b ≠ 0 := by intro h; simp [h] at hab; exact ha hab
      have hrel : DvdNotUnit b a := ⟨hb, q, hq.not_isUnit, by rw [hab, mul_comm]⟩
      have hbs : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
          v.valuation K (p : K) = 1 → v.valuation K (q : K) = 1 →
          IsSquare (v.valuation K (b : K)) := by
        intro v hvp hvq
        have hh := hs v hvp hvq
        simpa [hab, map_mul, hvq] using hh
      obtain ⟨u, m, n, z, hz⟩ := ih b hrel hb hbs
      refine ⟨u, m, n + 1, z, ?_⟩
      rw [hab, hz, pow_succ]
      ring
    obtain ⟨t, ht, hta⟩ := WfDvdMonoid.exists_irreducible_factor hu ha
    have htp : Prime t := UniqueFactorizationMonoid.irreducible_iff_prime.mp ht
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
      ⟨Ideal.span {t}, (Ideal.span_singleton_prime htp.ne_zero).2 htp,
        by simpa using htp.ne_zero⟩
    have hvp : v.valuation K (p : K) = 1 := by
      apply v.valuation_eq_one_iff_notMem.2
      change p ∉ Ideal.span {t}
      rw [Ideal.mem_span_singleton]
      intro h
      exact hpa ((htp.associated_of_dvd hp h).symm.dvd.trans hta)
    have hvq : v.valuation K (q : K) = 1 := by
      apply v.valuation_eq_one_iff_notMem.2
      change q ∉ Ideal.span {t}
      rw [Ideal.mem_span_singleton]
      intro h
      exact hqa ((htp.associated_of_dvd hq h).symm.dvd.trans hta)
    obtain ⟨b, hab⟩ := prime_sq_dvd_of_square_valuation K v t a rfl ha hta (hs v hvp hvq)
    have hb : b ≠ 0 := by intro h; simp [h] at hab; exact ha hab
    have hrel : DvdNotUnit b a :=
      ⟨hb, t ^ 2, by simpa only [isUnit_pow_iff (by decide : 2 ≠ 0)] using ht.not_isUnit,
        by rw [hab, mul_comm]⟩
    have hbs : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        w.valuation K (p : K) = 1 → w.valuation K (q : K) = 1 →
        IsSquare (w.valuation K (b : K)) := by
      intro w hwp hwq
      have hh := (hs w hwp hwq).div (IsSquare.sq (w.valuation K (t : K)))
      have ht0 : w.valuation K (t : K) ≠ 0 := by
        rw [map_ne_zero]
        exact_mod_cast htp.ne_zero
      simpa [hab, map_mul, map_pow, ht0] using hh
    obtain ⟨u, m, n, z, hz⟩ := ih b hrel hb hbs
    refine ⟨u, m, n, t * z, ?_⟩
    rw [hab, hz]
    ring

/-- 自然数幂的奇偶分解。 -/
theorem pow_mod_two {M : Type*} [CommMonoid M] (g : M) (n : ℕ) :
    g ^ n = g ^ (n % 2) * (g ^ (n / 2)) ^ 2 := by
  calc
    g ^ n = g ^ (n % 2 + n / 2 * 2) := by congr 1; omega
    _ = _ := by rw [pow_add, pow_mul]

/-- 分子分母相乘后应用整元素分解，再吸收所有偶数次幂。 -/
theorem field_decomposition (p q : 𝓞 K) (hp : Prime p) (hq : Prime q)
    (x : K) (hx : x ≠ 0)
    (hs : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      v.valuation K (p : K) = 1 → v.valuation K (q : K) = 1 →
      IsSquare (v.valuation K x)) :
    ∃ u : (𝓞 K)ˣ, ∃ m n : Fin 2, ∃ z : K,
      x = (u : K) * (p : K) ^ m.val * (q : K) ^ n.val * z ^ 2 := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hbK : (b : K) ≠ 0 := by exact_mod_cast hb0
  have ha0 : a ≠ 0 := by intro h; simp [h] at hab; exact hx hab.symm
  have hprod : ((a * b : 𝓞 K) : K) = x * (b : K) ^ 2 := by
    rw [← hab]
    push_cast
    field_simp
  have hsprod : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      v.valuation K (p : K) = 1 → v.valuation K (q : K) = 1 →
      IsSquare (v.valuation K ((a * b : 𝓞 K) : K)) := by
    intro v hvp hvq
    rw [hprod, map_mul, map_pow]
    exact (hs v hvp hvq).mul (IsSquare.sq _)
  obtain ⟨u, m, n, z, hz⟩ := integral_decomposition K p q hp hq (a * b)
    (mul_ne_zero ha0 hb0) hsprod
  have hzK : x * (b : K) ^ 2 =
      (u : K) * (p : K) ^ m * (q : K) ^ n * (z : K) ^ 2 := by
    rw [← hprod, hz]
    push_cast
    rfl
  have heq : x = (u : K) * (p : K) ^ m * (q : K) ^ n * ((z : K) / (b : K)) ^ 2 := by
    apply (mul_right_cancel₀ (pow_ne_zero 2 hbK))
    rw [hzK]
    field_simp
  refine ⟨u, ⟨m % 2, Nat.mod_lt _ (by decide)⟩,
    ⟨n % 2, Nat.mod_lt _ (by decide)⟩,
    (p : K) ^ (m / 2) * (q : K) ^ (n / 2) * ((z : K) / (b : K)), ?_⟩
  rw [heq, pow_mod_two (p : K) m, pow_mod_two (q : K) n]
  ring

/-- 单位秩至多二的主理想数域中，只允许两个素元处的奇赋值时，
非零元素的平方类至多有三十二个。 -/
theorem square_class_representatives
    (hr : NumberField.Units.rank K ≤ 2)
    (p q : 𝓞 K) (hp : Prime p) (hq : Prime q) :
    ∃ r : Fin 32 → K, ∀ x : K, x ≠ 0 →
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        v.valuation K (p : K) = 1 ∧ v.valuation K (q : K) = 1 →
        IsSquare (v.valuation K x)) →
      ∃ i : Fin 32, ∃ y : K, x = r i * y ^ 2 := by
  obtain ⟨r, hr'⟩ := thirtytwo_representatives_of_decomposition K hr (p : K) (q : K)
  refine ⟨r, fun x hx hs => hr' x ?_⟩
  exact field_decomposition K p q hp hq x hx (fun v hp hq => hs v ⟨hp, hq⟩)

end CuboidUnits
end

section
open scoped NumberField WithZero
namespace CuboidRat
open CuboidLocal

lemma norm_at_one (z : R) : ‖((1 + 4 * rat z : ℚ) : ℚ_[2])‖ = 1 := by
  have h4 : (4 : ZMod 2) = 0 := by decide
  have hb : bit (1 + 4 * z) = 1 := by
    simp only [map_add, map_one, map_mul, map_ofNat, h4, zero_mul, add_zero]
  have hu : IsUnit (1 + 4 * z : R) := unit_iff.mpr (by rw [hb]; exact one_ne_zero)
  have hh := PadicInt.isUnit_iff.mp (hu.map into)
  change ‖(rat (1 + 4 * z) : ℚ_[2])‖ = 1 at hh
  simpa only [map_add, map_one, map_mul, map_ofNat] using hh

lemma val_at_one (z : R) : padicValRat 2 (1 + 4 * rat z) = 0 := by
  have hn := norm_at_one z
  have hx : ((1 + 4 * rat z : ℚ) : ℚ_[2]) ≠ 0 := by
    intro h
    simp [h] at hn
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.valuation_ratCast] at hn
  have he : (2 : ℝ) ^ (-padicValRat 2 (1 + 4 * rat z)) = (2 : ℝ) ^ (0 : ℤ) := by simpa using hn
  have := (zpow_right_inj₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp he
  omega

lemma signed_square (z : R)
    (hs : ∀ v : Valuation ℚ ℤᵐ⁰, v 2 = 1 → IsSquare (v (1 + 4 * rat z))) :
    ∃ y : ℚ, 1 + 4 * rat z = y ^ 2 ∨ 1 + 4 * rat z = -(y ^ 2) := by
  letI : IsPrincipalIdealRing (𝓞 ℚ) :=
    IsPrincipalIdealRing.of_surjective Rat.ringOfIntegersEquiv.symm.toRingHom
      Rat.ringOfIntegersEquiv.symm.surjective
  have hp : Prime (2 : 𝓞 ℚ) := by
    apply (MulEquiv.prime_iff Rat.ringOfIntegersEquiv).mp
    simpa only [map_ofNat] using Int.prime_two
  have hcast : ((2 : 𝓞 ℚ) : ℚ) = 2 := by
    exact map_ofNat (algebraMap (𝓞 ℚ) ℚ) 2
  have hx : 1 + 4 * rat z ≠ 0 := by
    intro h
    have hh := norm_at_one z
    simp [h] at hh
  obtain ⟨u, m, n, y, hy⟩ := CuboidUnits.field_decomposition ℚ 2 2 hp hp
    (1 + 4 * rat z) hx (fun v hv _ => hs (v.valuation ℚ) (by simpa only [hcast] using hv))
  simp only [hcast] at hy
  have hu : (u : ℚ) = 1 ∨ (u : ℚ) = -1 := by
    have hh := Int.isUnit_iff.mp (u.isUnit.map Rat.ringOfIntegersEquiv.toRingHom)
    rcases hh with hh | hh
    · left
      have h := congrArg (fun a : ℤ => (a : ℚ)) hh
      simpa using h
    · right
      have h := congrArg (fun a : ℤ => (a : ℚ)) hh
      simpa using h
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy; exact hx hy
  have hv := val_at_one z
  have htwo : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by norm_num)
  rcases hu with hu | hu <;> rw [hu] at hy <;> norm_num at hy
  · fin_cases m <;> fin_cases n <;> norm_num at hy
    · exact ⟨y, Or.inl hy⟩
    · rw [hy, padicValRat.mul (by norm_num) (pow_ne_zero _ hy0), padicValRat.pow, htwo] at hv
      omega
    · rw [hy, padicValRat.mul (by norm_num) (pow_ne_zero _ hy0), padicValRat.pow, htwo] at hv
      omega
    · exact ⟨2*y, Or.inl (by nlinarith [hy])⟩
  · fin_cases m <;> fin_cases n <;> norm_num at hy
    · exact ⟨y, Or.inr (by nlinarith [hy])⟩
    · have he : 1 + 4 * rat z = -(2*y^2) := by nlinarith [hy]
      rw [he, padicValRat.neg, padicValRat.mul (by norm_num) (pow_ne_zero _ hy0), padicValRat.pow, htwo] at hv
      omega
    · have he : 1 + 4 * rat z = -(2*y^2) := by nlinarith [hy]
      rw [he, padicValRat.neg, padicValRat.mul (by norm_num) (pow_ne_zero _ hy0), padicValRat.pow, htwo] at hv
      omega
    · exact ⟨2*y, Or.inr (by nlinarith [hy])⟩

lemma local_square (z : R)
    (hs : ∀ v : Valuation ℚ ℤᵐ⁰, v 2 = 1 → IsSquare (v (1 + 4 * rat z))) :
    ∃ y : R, 1 + 4 * z = y ^ 2 := by
  obtain ⟨y, hy⟩ := signed_square z hs
  have hyn : ‖(y : ℚ_[2])‖ ^ 2 = 1 := by
    have hn := norm_at_one z
    rcases hy with hy | hy <;> rw [hy] at hn <;>
      simpa only [Rat.cast_pow, Rat.cast_neg, norm_neg, norm_pow] using hn
  have hym : y ∈ oddDen := by
    change ‖(y : ℚ_[2])‖ ≤ 1
    nlinarith [norm_nonneg (y : ℚ_[2])]
  let t : R := ⟨y, hym⟩
  have ht : rat t = y := rfl
  rcases hy with hy | hy
  · refine ⟨t, rat_inj ?_⟩
    simpa only [map_add, map_one, map_mul, map_ofNat, map_pow, ht] using hy
  · have he : (1 + 4 * z : R) = -(t^2) := by
      apply rat_inj
      simpa only [map_add, map_one, map_mul, map_ofNat, map_pow, map_neg, ht] using hy
    have hm := congrArg (res 2) he
    have h4 : (4 : ZMod 4) = 0 := by decide
    have hh : (1 : ZMod 4) = -(res 2 t)^2 := by
      simpa only [map_add, map_one, map_mul, map_ofNat, map_neg, map_pow,
        h4, zero_mul, add_zero] using hm
    have hf : ∀ a : ZMod 4, (1 : ZMod 4) ≠ -a^2 := by decide
    exact False.elim (hf _ hh)

lemma square_finish (z y : R) (hy : 1 + 4 * z = y ^ 2) :
    (2:R) ∣ z ∧ ∃ s : R, rat (1 + 4*z) = (1 + 4*rat s)^2 := by
  have hm := congrArg (res 2) hy
  have h4 : (4 : ZMod 4) = 0 := by decide
  have hh : (1 : ZMod 4) = (res 2 y)^2 := by
    simpa only [map_add, map_one, map_mul, map_ofNat, map_pow,
      h4, zero_mul, add_zero] using hm
  have hf : ∀ a : ZMod 4, 1 = a^2 → a = 1 ∨ -a = 1 := by decide
  have ht : ∃ t : R, 1 + 4*z = t^2 ∧ res 2 t = 1 := by
    rcases hf _ hh with h | h
    · exact ⟨y, hy, h⟩
    · exact ⟨-y, by simpa using hy, by simpa using h⟩
  obtain ⟨t, ht, hr⟩ := ht
  have hd : (2:R)^2 ∣ t - 1 := res_zero.mp (by simp [hr])
  obtain ⟨s, hs⟩ := hd
  have he : t = 1 + 4*s := by linear_combination hs
  rw [he] at ht
  constructor
  · refine ⟨s + 2*s^2, ?_⟩
    apply rat_inj
    have hh := congrArg rat ht
    simp only [map_add, map_one, map_mul, map_ofNat, map_pow] at hh ⊢
    nlinarith [hh]
  · refine ⟨s, ?_⟩
    simpa only [map_add, map_one, map_mul, map_ofNat, map_pow] using congrArg rat ht

theorem at_one (z : R) (hs : ∀ v : Valuation ℚ ℤᵐ⁰, v 2 = 1 → IsSquare (v (1+4*rat z))) :
  (2:R) ∣ z ∧ ∃ s : R, rat (1+4*z) = (1+4*rat s)^2 := by
  obtain ⟨y, hy⟩ := local_square z hs
  exact square_finish z y hy

end CuboidRat
end

section
/- 第二立方体问题使用的四次数域及其整元素。 -/

open Polynomial
open Module
open scoped NumberField

namespace CuboidQuartic

def φ : ℚ[X] := X ^ 4 + 2 * X ^ 3 - 2 * X - 2
def φZ : ℤ[X] := X ^ 4 + 2 * X ^ 3 - 2 * X - 2

theorem φZ_monic : φZ.Monic := by unfold φZ; monicity!
theorem φZ_natDegree : φZ.natDegree = 4 := by unfold φZ; compute_degree!
theorem φ_monic : φ.Monic := by unfold φ; monicity!
theorem φ_natDegree : φ.natDegree = 4 := by unfold φ; compute_degree!

theorem φZ_eisenstein : φZ.IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
  constructor
  · rw [φZ_monic.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [φZ_natDegree] at hn
    interval_cases n <;> norm_num [φZ, Ideal.mem_span_singleton, coeff_add,
      coeff_sub, coeff_X_pow, coeff_mul, Finset.sum_range_succ]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [φZ, coeff_sub, coeff_add, coeff_mul, Finset.sum_range_succ]

theorem φZ_irreducible : Irreducible φZ := by
  apply φZ_eisenstein.irreducible
  · exact (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr (by norm_num)
  · exact φZ_monic.isPrimitive
  · rw [φZ_natDegree]; norm_num

theorem φ_irreducible : Irreducible φ := by
  have h := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    φZ_monic.isPrimitive).mp φZ_irreducible
  simpa [φZ, φ] using h

instance : Fact (Irreducible φ) := ⟨φ_irreducible⟩
abbrev K := AdjoinRoot φ
def θ : K := AdjoinRoot.root φ

theorem θ_minpoly : minpoly ℚ θ = φ := by
  have h := AdjoinRoot.minpoly_root φ_monic.ne_zero
  rw [φ_monic.leadingCoeff, inv_one, map_one, mul_one] at h
  exact h

theorem θ_equation : θ ^ 4 + 2 * θ ^ 3 - 2 * θ - 2 = 0 := by
  have h : aeval θ φ = 0 :=
    (congrArg (aeval θ : ℚ[X] →ₐ[ℚ] K) θ_minpoly).symm.trans (minpoly.aeval ℚ θ)
  have hh : (aeval θ : ℚ[X] →ₐ[ℚ] K) (X^4 + 2*X^3 - 2*X - 2) = 0 := h
  simpa only [map_add, map_pow, map_sub, map_mul, map_ofNat, aeval_X] using hh

theorem θ_isIntegral : IsIntegral ℤ θ := by
  refine ⟨φZ, φZ_monic, ?_⟩
  simpa [φZ] using θ_equation

def θIntegral : 𝓞 K := ⟨θ, θ_isIntegral⟩

theorem φZ_mod_three_no_root (x : ZMod 3) :
    Polynomial.eval x (φZ.map (Int.castRingHom (ZMod 3))) ≠ 0 := by
  have he : Polynomial.eval x (φZ.map (Int.castRingHom (ZMod 3))) =
      x ^ 4 + 2 * x ^ 3 - 2 * x - 2 := by
    simp only [φZ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, map_X, Polynomial.map_ofNat,
      eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  rw [he]
  fin_cases x <;> decide

theorem K_finrank : Module.finrank ℚ K = 4 := by
  change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {φ}) = 4
  rw [finrank_quotient_span_eq_natDegree, φ_natDegree]

theorem θ_norm : Algebra.norm ℚ θ = -2 := by
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
    (AdjoinRoot.powerBasis φ_monic.ne_zero)
  change Algebra.norm ℚ θ = (-1) ^ φ.natDegree * (minpoly ℚ θ).coeff 0 at h
  rw [φ_natDegree, θ_minpoly] at h
  norm_num [φ, coeff_add, coeff_sub, coeff_mul, Finset.sum_range_succ] at h ⊢
  exact h

theorem θIntegral_equation :
    θIntegral ^ 4 + 2 * θIntegral ^ 3 - 2 * θIntegral - 2 = 0 := by
  apply Subtype.ext
  exact θ_equation

theorem θIntegral_norm : Algebra.norm ℤ θIntegral = -2 := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  exact θ_norm

theorem θIdeal_norm : Ideal.absNorm (Ideal.span {θIntegral}) = 2 := by
  rw [Ideal.absNorm_span_singleton, θIntegral_norm]
  rfl

theorem ideal_norm_ne_three (I : Ideal (𝓞 K)) : I.absNorm ≠ 3 := by
  intro hI
  have hc : Nat.card ((𝓞 K) ⧸ I) = 3 := hI
  have : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  let e := ZMod.ringEquivOfPrime ((𝓞 K) ⧸ I) (by norm_num : Nat.Prime 3)
    (by simpa [Nat.card_eq_fintype_card] using hc)
  let f : (𝓞 K) →+* ZMod 3 := e.symm.toRingHom.comp (Ideal.Quotient.mk I)
  have he := congrArg f θIntegral_equation
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at he
  have hn := φZ_mod_three_no_root (f θIntegral)
  apply hn
  simpa only [φZ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, map_X, Polynomial.map_ofNat,
    eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] using he

theorem ideal_norm_two_eq (I : Ideal (𝓞 K)) (hI : I.absNorm = 2) :
    I = Ideal.span {θIntegral} := by
  have hprime : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
    rw [hI]; exact (Nat.prime_iff.mp Nat.prime_two).irreducible)
  have htwo : (2 : 𝓞 K) ∈ I := by simpa [hI] using I.absNorm_mem
  have hpow : θIntegral ^ 4 ∈ I := by
    have he : θIntegral ^ 4 = 2 * (1 + θIntegral - θIntegral ^ 3) := by
      linear_combination θIntegral_equation
    rw [he]
    exact I.mul_mem_right _ htwo
  have htheta : θIntegral ∈ I := hprime.mem_of_pow_mem 4 hpow
  have hle : Ideal.span {θIntegral} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr htheta
  have hp : (Ideal.span {θIntegral} : Ideal (𝓞 K)).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by
      rw [θIdeal_norm]; exact (Nat.prime_iff.mp Nat.prime_two).irreducible)
  have hne : (Ideal.span {θIntegral} : Ideal (𝓞 K)) ≠ ⊥ := by
    intro he; have := θIdeal_norm; rw [he, Ideal.absNorm_bot] at this; omega
  exact ((hp.isMaximal hne).eq_of_le hprime.ne_top hle).symm

abbrev powerBasis4 : PowerBasis ℚ K where
  gen := θ
  dim := 4
  basis := (AdjoinRoot.powerBasis φ_monic.ne_zero).basis.reindex (finCongr φ_natDegree)
  basis_eq_pow i := by
    simp [Basis.reindex_apply, PowerBasis.basis_eq_pow, θ]
    rfl

def θMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 0, 0, 2; 1, 0, 0, 2; 0, 1, 0, 0; 0, 0, 1, -2]

theorem θ_leftMulMatrix : Algebra.leftMulMatrix powerBasis4.basis θ = θMatrix := by
  change Algebra.leftMulMatrix powerBasis4.basis powerBasis4.gen = θMatrix
  rw [PowerBasis.leftMulMatrix, PowerBasis.minpolyGen_eq]
  change (Matrix.of fun i j : Fin 4 =>
    if (j : ℕ) + 1 = 4 then -(minpoly ℚ θ).coeff i
    else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) = θMatrix
  rw [θ_minpoly]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [θMatrix, φ, coeff_add, coeff_sub, coeff_mul, coeff_X, Finset.sum_range_succ]

set_option maxRecDepth 2048 in
theorem powerBasis4_discr : Algebra.discr ℚ powerBasis4.basis = -688 := by
  have hm : Algebra.traceMatrix ℚ powerBasis4.basis =
      (!![4, -2, 4, -2; -2, 4, -2, 8; 4, -2, 8, -12; -2, 8, -12, 28] :
        Matrix (Fin 4) (Fin 4) ℚ) := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      powerBasis4.basis_eq_pow, powerBasis4.basis_eq_pow, ← pow_add,
      Algebra.trace_eq_matrix_trace powerBasis4.basis, map_pow]
    change (Algebra.leftMulMatrix powerBasis4.basis θ ^ ((i : ℕ) + (j : ℕ))).trace = _
    rw [θ_leftMulMatrix]
    fin_cases i <;> fin_cases j <;>
      norm_num [θMatrix, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_succ, pow_succ]
    all_goals norm_num [Matrix.one_apply, Fin.ext_iff]
  rw [Algebra.discr_def, hm]
  norm_num [Matrix.det_succ_row_zero, Matrix.det_fin_three, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Fin.succAbove,
    Matrix.vecHead, Matrix.vecTail]
  norm_num [Fin.lt_def, Fin.le_def, Fin.ext_iff, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  norm_num [show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem discr_square_factor : ∃ z : ℤ, (-688 : ℤ) = z ^ 2 * NumberField.discr K := by
  classical
  let b := NumberField.integralBasis K
  let e := powerBasis4.basis.indexEquiv b
  let c := powerBasis4.basis.reindex e
  have hi : ∀ i j, IsIntegral ℤ (b.toMatrix c i j) := by
    intro i j
    simp only [Basis.toMatrix_apply, c, Basis.reindex_apply, PowerBasis.basis_eq_pow]
    change IsIntegral ℤ ((NumberField.integralBasis K).repr
      (algebraMap (𝓞 K) K (θIntegral ^ ((e.symm j : Fin 4) : ℕ))) i)
    rw [NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hi)
  have he := Algebra.discr_of_matrix_vecMul (b : _ → K) (b.toMatrix c)
  rw [b.toMatrix_map_vecMul] at he
  have hc : Algebra.discr ℚ c = -688 := by
    rw [show (c : _ → K) = powerBasis4.basis ∘ e.symm from Basis.coe_reindex _ _]
    exact (Algebra.discr_reindex ℚ powerBasis4.basis e).trans powerBasis4_discr
  have hb : Algebra.discr ℚ b = (NumberField.discr K : ℚ) :=
    (NumberField.coe_discr K).symm
  rw [hc, ← hz, hb] at he
  change (-688 : ℚ) = (z : ℚ) ^ 2 * (NumberField.discr K : ℚ) at he
  exact ⟨z, by exact_mod_cast he⟩

theorem discr_negative : NumberField.discr K < 0 := by
  obtain ⟨z, hz⟩ := discr_square_factor
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hp := sq_pos_of_ne_zero hz0
  nlinarith

theorem discr_abs_le : |NumberField.discr K| ≤ 688 := by
  obtain ⟨z, hz⟩ := discr_square_factor
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have habs : (688 : ℤ) = z ^ 2 * |NumberField.discr K| := by
    have h := congrArg abs hz
    simpa [abs_mul, abs_pow, sq_abs] using h
  have hzsq : 1 ≤ z ^ 2 := by
    have h := Int.one_le_abs hz0
    nlinarith [sq_abs z]
  nlinarith [abs_nonneg (NumberField.discr K)]

theorem nrComplexPlaces_eq_one : NumberField.InfinitePlace.nrComplexPlaces K = 1 := by
  have hr := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [K_finrank] at hr
  have hs := NumberField.sign_discr K
  have hn : (NumberField.discr K).sign = -1 := Int.sign_eq_neg_one_of_neg discr_negative
  rw [hn] at hs
  have hh : NumberField.InfinitePlace.nrComplexPlaces K = 0 ∨
      NumberField.InfinitePlace.nrComplexPlaces K = 1 ∨
      NumberField.InfinitePlace.nrComplexPlaces K = 2 := by omega
  rcases hh with h | h | h
  · norm_num [h] at hs
  · exact h
  · norm_num [h] at hs

theorem unit_rank_eq_two : NumberField.Units.rank K = 2 := by
  have hr := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [K_finrank, nrComplexPlaces_eq_one] at hr
  rw [NumberField.Units.rank,
    NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, nrComplexPlaces_eq_one]
  omega

theorem unit_group_finrank_le_two : Module.finrank ℤ (Additive (𝓞 K)ˣ) ≤ 2 := by
  rw [NumberField.Units.finrank_eq, unit_rank_eq_two]

theorem minkowski_bound_lt_four :
    (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
      ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
        Real.sqrt |(NumberField.discr K : ℝ)|) < 4 := by
  rw [nrComplexPlaces_eq_one, K_finrank]
  norm_num only [pow_one, Nat.factorial, Nat.cast_ofNat]
  have hd : |(NumberField.discr K : ℝ)| ≤ 688 := by exact_mod_cast discr_abs_le
  have hs : Real.sqrt |(NumberField.discr K : ℝ)| < 27 := by
    apply (Real.sqrt_lt (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 27)).mpr
    nlinarith
  have hp : 0 < Real.pi := Real.pi_pos
  have hpi := Real.pi_gt_three
  have hs0 := Real.sqrt_nonneg |(NumberField.discr K : ℝ)|
  have hratio : 4 / Real.pi < (4 / 3 : ℝ) := by
    apply (div_lt_iff₀ hp).mpr
    linarith
  calc
    _ ≤ (4 / 3 : ℝ) * (3 / 32 *
        Real.sqrt |(NumberField.discr K : ℝ)|) :=
      mul_le_mul_of_nonneg_right hratio.le (by positivity)
    _ < 4 := by norm_num at *; nlinarith

theorem ringOfIntegers_isPrincipalIdealRing : IsPrincipalIdealRing (𝓞 K) := by
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le
  intro I hI
  have hlt : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) < 4 :=
    lt_of_le_of_lt hI minkowski_bound_lt_four
  have hn : Ideal.absNorm (I : Ideal (𝓞 K)) < 4 := by exact_mod_cast hlt
  have hp := Ideal.absNorm_pos_of_nonZeroDivisors I
  have hc : Ideal.absNorm (I : Ideal (𝓞 K)) = 1 ∨
      Ideal.absNorm (I : Ideal (𝓞 K)) = 2 ∨
      Ideal.absNorm (I : Ideal (𝓞 K)) = 3 := by omega
  rcases hc with h | h | h
  · rw [Ideal.absNorm_eq_one_iff.mp h]
    infer_instance
  · rw [ideal_norm_two_eq _ h]
    infer_instance
  · exact (ideal_norm_ne_three _ h).elim

instance : IsPrincipalIdealRing (𝓞 K) := ringOfIntegers_isPrincipalIdealRing

end CuboidQuartic
end

section
open scoped NumberField

namespace CuboidPrimes
open CuboidQuartic


def γ : K := 3 + 5 * θ - θ ^ 3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem γ_isIntegral : IsIntegral ℤ γ := by
  exact ((isIntegral_natCast 3).add ((isIntegral_natCast 5).mul θ_isIntegral)).sub
    (θ_isIntegral.pow 3)

def γIntegral : 𝓞 K := ⟨γ, γ_isIntegral⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem γ_leftMulMatrix : Algebra.leftMulMatrix powerBasis4.basis γ =
    (!![3, -2, 4, 2; 5, 1, 2, 6; 0, 5, 1, 2; -1, 2, 1, -1] :
      Matrix (Fin 4) (Fin 4) ℚ) := by
  change Algebra.leftMulMatrix powerBasis4.basis (3 + 5 * θ - θ ^ 3) = _
  rw [map_sub, map_add, map_mul, map_pow, map_ofNat, map_ofNat]
  change (3 + 5 * Algebra.leftMulMatrix powerBasis4.basis θ -
    Algebra.leftMulMatrix powerBasis4.basis θ ^ 3 : Matrix (Fin 4) (Fin 4) ℚ) = _
  rw [θ_leftMulMatrix, pow_succ θMatrix 2, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num only [θMatrix, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.ofNat_apply, Fin.sum_univ_succ, Finset.sum_empty, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Fin.ext_iff]
  all_goals norm_num [Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem γ_norm : Algebra.norm ℚ γ = -43 := by
  rw [Algebra.norm_eq_matrix_det powerBasis4.basis, γ_leftMulMatrix]
  norm_num [Matrix.det_succ_row_zero, Matrix.det_fin_three, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Fin.succAbove,
    Matrix.vecHead, Matrix.vecTail]
  norm_num [Fin.lt_def, Fin.le_def, Fin.ext_iff, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  norm_num [show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem γIntegral_norm : Algebra.norm ℤ γIntegral = -43 := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  exact γ_norm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem θIntegral_prime : Prime θIntegral := by
  have hn : θIntegral ≠ 0 := by
    intro h
    have hh := θIntegral_norm
    rw [h, Algebra.norm_zero] at hh
    norm_num at hh
  apply (Ideal.span_singleton_prime hn).mp
  apply Ideal.isPrime_of_irreducible_absNorm
  rw [θIdeal_norm]
  exact (Nat.prime_iff.mp Nat.prime_two).irreducible

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem γIdeal_norm : Ideal.absNorm (Ideal.span {γIntegral}) = 43 := by
  rw [Ideal.absNorm_span_singleton, γIntegral_norm]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem γIntegral_prime : Prime γIntegral := by
  have hn : γIntegral ≠ 0 := by
    intro h
    have hh := γIntegral_norm
    rw [h, Algebra.norm_zero] at hh
    norm_num at hh
  apply (Ideal.span_singleton_prime hn).mp
  apply Ideal.isPrime_of_irreducible_absNorm
  rw [γIdeal_norm]
  exact (Nat.prime_iff.mp (by norm_num : Nat.Prime 43)).irreducible

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem θ_four_mul_γ : θ ^ 4 * γ = 4 * θ ^ 3 + 6 * θ ^ 2 - 2 := by
  dsimp [γ]
  linear_combination (-θ ^ 3 + 2 * θ ^ 2 + θ - 1) * θ_equation

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem θ_four : θ ^ 4 = 2 * (1 + θ - θ ^ 3) := by
  linear_combination θ_equation

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem θ_sub_one_inverse :
    (θIntegral - 1) * (θIntegral ^ 3 + 3 * θIntegral ^ 2 + 3 * θIntegral + 1) = 1 := by
  linear_combination θIntegral_equation

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem cubic_inverse :
    (θIntegral ^ 3 + θIntegral ^ 2 - 2 * θIntegral - 1) *
      (1 - θIntegral ^ 2 - θIntegral ^ 3) = 1 := by
  linear_combination (1 - θIntegral ^ 2) * θIntegral_equation

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem θ_sub_one_isUnit : IsUnit (θIntegral - 1) := by
  exact isUnit_iff_exists_inv.mpr ⟨_, θ_sub_one_inverse⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem cubic_isUnit : IsUnit (θIntegral ^ 3 + θIntegral ^ 2 - 2 * θIntegral - 1) := by
  exact isUnit_iff_exists_inv.mpr ⟨_, cubic_inverse⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem valuation_of_isUnit (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (a : 𝓞 K) (ha : IsUnit a) : v.valuation K (a : K) = 1 := by
  apply v.valuation_eq_one_iff_notMem.mpr
  intro hm
  exact v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem hm ha)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem valuation_two (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hθ : v.valuation K θ = 1) : v.valuation K 2 = 1 := by
  change v.valuation K ((2 : 𝓞 K) : K) = 1
  apply v.valuation_eq_one_iff_notMem.mpr
  intro htwo
  have he : θIntegral ^ 4 = 2 * (1 + θIntegral - θIntegral ^ 3) := by
    linear_combination θIntegral_equation
  have hm : θIntegral ^ 4 ∈ v.asIdeal := by
    rw [he]
    exact v.asIdeal.mul_mem_right _ htwo
  have ht := v.isPrime.mem_of_pow_mem 4 hm
  exact ((v.valuation_eq_one_iff_notMem (K := K) (r := θIntegral)).mp hθ) ht

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem valuation_θ_sub_one (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    v.valuation K (θ - 1) = 1 := by
  exact valuation_of_isUnit v (θIntegral - 1) θ_sub_one_isUnit

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem valuation_cubic (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    v.valuation K (θ ^ 3 + θ ^ 2 - 2 * θ - 1) = 1 := by
  exact valuation_of_isUnit v _ cubic_isUnit

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem valuation_last (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hθ : v.valuation K θ = 1) (hγ : v.valuation K γ = 1) :
    v.valuation K (4 * θ ^ 3 + 6 * θ ^ 2 - 2) = 1 := by
  rw [← θ_four_mul_γ, map_mul, map_pow, hθ, hγ]
  simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem valuations (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hθ : v.valuation K θ = 1) (hγ : v.valuation K γ = 1) :
    v.valuation K 2 = 1 ∧ v.valuation K (θ - 1) = 1 ∧
    v.valuation K (θ ^ 3 + θ ^ 2 - 2 * θ - 1) = 1 ∧
    v.valuation K (4 * θ ^ 3 + 6 * θ ^ 2 - 2) = 1 := by
  exact ⟨valuation_two v hθ, valuation_θ_sub_one v, valuation_cubic v,
    valuation_last v hθ hγ⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem reps : ∃ r : Fin 32 → K, ∀ x : K, x ≠ 0 →
    (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      v.valuation K θ = 1 ∧ v.valuation K γ = 1 → IsSquare (v.valuation K x)) →
    ∃ i : Fin 32, ∃ y : K, x = r i * y ^ 2 := by
  exact CuboidUnits.square_class_representatives K
    (by rw [unit_rank_eq_two]) θIntegral γIntegral θIntegral_prime γIntegral_prime

end CuboidPrimes
end

section
open Polynomial CuboidLocal

namespace CuboidBasis

variable {K : Type*} [Field K] [Algebra ℚ K]

local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

def base (θ : K) (a b c d : R) : K :=
  (rat a : K) + (rat b : K) * θ + (rat c : K) * θ^2 + (rat d : K) * θ^3

theorem rat_basis_zero (θ : K) (hmin : (minpoly ℚ θ).natDegree = 4)
    (a b c d : ℚ)
    (h : (a : K) + b*θ + c*θ^2 + d*θ^3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  let p : ℚ[X] := C a + C b * X + C c * X^2 + C d * X^3
  have hp : aeval θ p = 0 := by simpa [p] using h
  have hz : p = 0 := by
    by_contra hn
    have hle := natDegree_le_of_dvd (minpoly.dvd ℚ θ hp) hn
    have hdeg : p.natDegree ≤ 3 := by dsimp [p]; compute_degree
    omega
  have h0 := congrArg (fun q : ℚ[X] => q.coeff 0) hz
  have h1 := congrArg (fun q : ℚ[X] => q.coeff 1) hz
  have h2 := congrArg (fun q : ℚ[X] => q.coeff 2) hz
  have h3 := congrArg (fun q : ℚ[X] => q.coeff 3) hz
  simpa [p] using And.intro h0 (And.intro h1 (And.intro h2 h3))

theorem base_inj (θ : K) (hmin : (minpoly ℚ θ).natDegree = 4)
    (a b c d e f g i : R) :
    base θ a b c d = base θ e f g i ↔ a = e ∧ b = f ∧ c = g ∧ d = i := by
  constructor
  · intro h
    have hz := rat_basis_zero θ hmin (rat a - rat e) (rat b - rat f)
      (rat c - rat g) (rat d - rat i) (by push_cast; dsimp [base] at h; linear_combination h)
    exact ⟨rat_inj (sub_eq_zero.mp hz.1), rat_inj (sub_eq_zero.mp hz.2.1),
      rat_inj (sub_eq_zero.mp hz.2.2.1), rat_inj (sub_eq_zero.mp hz.2.2.2)⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem base_mul (θ : K) (hθ : θ^4 + 2*θ^3 - 2*θ - 2 = 0)
    (a b c d e f g i : R) :
    base θ a b c d * base θ e f g i =
    base θ
      (a*e + 2*(b*i+c*g+d*f) - 4*(c*i+d*g) + 8*d*i)
      (a*f+b*e + 2*(b*i+c*g+d*f) - 2*(c*i+d*g) + 4*d*i)
      (a*g+b*f+c*e + 2*(c*i+d*g) - 2*d*i)
      (a*i+b*g+c*f+d*e - 2*(b*i+c*g+d*f) + 4*(c*i+d*g) - 6*d*i) := by
  dsimp [base]
  simp only [map_add, map_sub, map_mul, map_ofNat]
  push_cast
  linear_combination
    ((rat b : K)*(rat i : K) + (rat c : K)*(rat g : K) + (rat d : K)*(rat f : K)
      + ((rat c : K)*(rat i : K) + (rat d : K)*(rat g : K))*(θ-2)
      + (rat d : K)*(rat i : K)*(θ^2-2*θ+4)) * hθ

theorem base_sq (θ : K) (hθ : θ^4 + 2*θ^3 - 2*θ - 2 = 0)
    (a b c d : R) :
    (base θ a b c d)^2 =
    base θ (a^2+4*b*d+2*c^2-8*c*d+8*d^2)
      (2*a*b+4*b*d+2*c^2-4*c*d+4*d^2)
      (b^2+2*a*c+4*c*d-2*d^2)
      (2*a*d+2*b*c-4*b*d-2*c^2+8*c*d-6*d^2) := by
  rw [pow_two, base_mul θ hθ]
  congr 1 <;> ring

theorem base_scale (θ : K) (s a b c d : R) :
    base θ (s*a) (s*b) (s*c) (s*d) = (rat s : K) * base θ a b c d := by
  simp only [base, map_mul, Rat.cast_mul]
  ring

theorem mod_four_pair (a c : ZMod 4) (h : a^2+2*c^2 = 0) :
    2*a = 0 ∧ 2*c = 0 := by
  revert a c
  decide

theorem mod_four (a b c d : ZMod 4)
    (h0 : a^2+4*b*d+2*c^2-8*c*d+8*d^2 = 0)
    (h1 : 2*a*b+4*b*d+2*c^2-4*c*d+4*d^2 = 0)
    (h2 : b^2+2*a*c+4*c*d-2*d^2 = 0)
    (h3 : 2*a*d+2*b*c-4*b*d-2*c^2+8*c*d-6*d^2 = 0) :
    2*a = 0 ∧ 2*b = 0 ∧ 2*c = 0 ∧ 2*d = 0 := by
  clear h1 h3
  have h4 : (4 : ZMod 4) = 0 := by decide
  have h8 : (8 : ZMod 4) = 0 := by decide
  have hneg : -(2 : ZMod 4) = 2 := by decide
  have hac := mod_four_pair a c (by
    simpa only [h4, h8, zero_mul, add_zero, sub_zero] using h0)
  have hbd := mod_four_pair b d (by
    have hh : b^2-2*d^2 = 0 := by
      simpa only [h4, hac.1, zero_mul, add_zero] using h2
    rwa [sub_eq_add_neg, ← neg_mul, hneg] at hh)
  exact ⟨hac.1, hbd.1, hac.2, hbd.2⟩

theorem clear_one (q : ℚ) : ∃ n : ℕ, (2:ℚ)^n*q ∈ oddDen := by
  by_cases hq : q = 0
  · subst q; exact ⟨0, by simp⟩
  have hpos : 0 < ‖(q : ℚ_[2])‖ := norm_pos_iff.mpr (Rat.cast_ne_zero.mpr hq)
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt 2 (inv_pos.mpr hpos)
  refine ⟨n, ?_⟩
  change ‖(((2:ℚ)^n*q : ℚ) : ℚ_[2])‖ ≤ 1
  push_cast
  rw [norm_mul]
  rw [show ‖(2 : ℚ_[2])^n‖ = (2:ℝ)^(-(n:ℤ)) from Padic.norm_p_pow n]
  exact le_of_lt ((mul_lt_mul_of_pos_right hn hpos).trans_eq (inv_mul_cancel₀ hpos.ne'))

theorem raise_clear {q : ℚ} {n m : ℕ} (h : (2:ℚ)^n*q ∈ oddDen) (hnm : n ≤ m) :
    (2:ℚ)^m*q ∈ oddDen := by
  have htwo : (2:ℚ) ∈ oddDen := by
    simpa only [Nat.cast_ofNat] using (natCast_mem oddDen 2)
  have hm := oddDen.mul_mem (oddDen.pow_mem htwo (m-n)) h
  rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hnm] at hm

theorem clear_base (θ : K)
    (hspan : ∀ x : K, ∃ a b c d : ℚ, x = (a:K)+b*θ+c*θ^2+d*θ^3)
    (x : K) : ∃ n : ℕ, ∃ a b c d : R, (2:K)^n*x = base θ a b c d := by
  obtain ⟨a,b,c,d,hx⟩ := hspan x
  obtain ⟨na, ha⟩ := clear_one a
  obtain ⟨nb, hb⟩ := clear_one b
  obtain ⟨nc, hc⟩ := clear_one c
  obtain ⟨nd, hd⟩ := clear_one d
  let n := na+nb+nc+nd
  refine ⟨n, ⟨_, raise_clear ha (show na ≤ n by dsimp [n]; omega)⟩,
    ⟨_, raise_clear hb (show nb ≤ n by dsimp [n]; omega)⟩,
    ⟨_, raise_clear hc (show nc ≤ n by dsimp [n]; omega)⟩,
    ⟨_, raise_clear hd (show nd ≤ n by dsimp [n]; omega)⟩, ?_⟩
  change (2:K)^n*x = (((2:ℚ)^n*a : ℚ):K) + (((2:ℚ)^n*b : ℚ):K)*θ +
    (((2:ℚ)^n*c : ℚ):K)*θ^2 + (((2:ℚ)^n*d : ℚ):K)*θ^3
  push_cast
  rw [hx]
  ring

theorem even_of_res_twice (a : R) (h : 2 * res 2 a = 0) : (2:R) ∣ a := by
  have hz : res 2 (2*a) = 0 := by simpa only [map_mul, map_ofNat] using h
  have hd := res_zero.mp hz
  rw [pow_two] at hd
  exact (mul_dvd_mul_iff_left (by norm_num : (2:R) ≠ 0)).mp hd

theorem square_coeff_even (a b c d : R)
    (h0 : (2:R)^2 ∣ a^2+4*b*d+2*c^2-8*c*d+8*d^2)
    (h1 : (2:R)^2 ∣ 2*a*b+4*b*d+2*c^2-4*c*d+4*d^2)
    (h2 : (2:R)^2 ∣ b^2+2*a*c+4*c*d-2*d^2)
    (h3 : (2:R)^2 ∣ 2*a*d+2*b*c-4*b*d-2*c^2+8*c*d-6*d^2) :
    (2:R) ∣ a ∧ (2:R) ∣ b ∧ (2:R) ∣ c ∧ (2:R) ∣ d := by
  have h0' := res_zero.mpr h0
  have h1' := res_zero.mpr h1
  have h2' := res_zero.mpr h2
  have h3' := res_zero.mpr h3
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at h0' h1' h2' h3'
  obtain ⟨ha, hb, hc, hd⟩ := mod_four (res 2 a) (res 2 b) (res 2 c) (res 2 d)
    h0' h1' h2' h3'
  exact ⟨even_of_res_twice a ha, even_of_res_twice b hb,
    even_of_res_twice c hc, even_of_res_twice d hd⟩

theorem integral_sqrt (θ : K) (hθ : θ^4+2*θ^3-2*θ-2=0)
    (hmin : (minpoly ℚ θ).natDegree = 4)
    (hspan : ∀ x : K, ∃ a b c d : ℚ, x = (a:K)+b*θ+c*θ^2+d*θ^3)
    (x : K) (a b c d : R) (h : x^2 = base θ a b c d) :
    ∃ e f g i : R, x = base θ e f g i := by
  obtain ⟨n,e,f,g,i,hn⟩ := clear_base θ hspan x
  induction n generalizing e f g i with
  | zero => exact ⟨e,f,g,i, by simpa using hn⟩
  | succ n ih =>
    have hs : (base θ e f g i)^2 =
        base θ ((2:R)^(2*(n+1))*a) ((2:R)^(2*(n+1))*b)
          ((2:R)^(2*(n+1))*c) ((2:R)^(2*(n+1))*d) := by
      rw [← hn, mul_pow, h, base_scale]
      simp only [map_pow, map_ofNat, Rat.cast_pow, Rat.cast_ofNat]
      congr 1
      ring
    rw [base_sq θ hθ] at hs
    obtain ⟨h0,h1,h2,h3⟩ := (base_inj θ hmin _ _ _ _ _ _ _ _).mp hs
    have hp : (2:R)^2 ∣ (2:R)^(2*(n+1)) := pow_dvd_pow 2 (by omega)
    have hd := square_coeff_even e f g i
      (h0.symm ▸ dvd_mul_of_dvd_left hp a) (h1.symm ▸ dvd_mul_of_dvd_left hp b)
      (h2.symm ▸ dvd_mul_of_dvd_left hp c) (h3.symm ▸ dvd_mul_of_dvd_left hp d)
    obtain ⟨⟨e',he⟩,⟨f',hf⟩,⟨g',hg⟩,⟨i',hi⟩⟩ := hd
    apply ih e' f' g' i'
    apply mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
    calc
      (2:K)*((2:K)^n*x) = (2:K)^(n+1)*x := by ring
      _ = base θ e f g i := hn
      _ = (2:K)*base θ e' f' g' i' := by
        rw [he,hf,hg,hi,base_scale]
        simp only [map_ofNat, Rat.cast_ofNat]

end CuboidBasis
end

section
open CuboidLocal

namespace CuboidResidue

/- 四元组、五个生成元，以及模四的有限非平方证书。 -/

structure Coeff (A : Type*) where
  a : A
  b : A
  c : A
  d : A
  deriving DecidableEq

def one {A : Type*} [CommRing A] : Coeff A := ⟨1, 0, 0, 0⟩

def mul {A : Type*} [CommRing A] (x y : Coeff A) : Coeff A :=
  ⟨x.a*y.a + 2*(x.b*y.d+x.c*y.c+x.d*y.b) - 4*(x.c*y.d+x.d*y.c) + 8*x.d*y.d,
   x.a*y.b+x.b*y.a + 2*(x.b*y.d+x.c*y.c+x.d*y.b) - 2*(x.c*y.d+x.d*y.c) + 4*x.d*y.d,
   x.a*y.c+x.b*y.b+x.c*y.a + 2*(x.c*y.d+x.d*y.c) - 2*x.d*y.d,
   x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a - 2*(x.b*y.d+x.c*y.c+x.d*y.b)
     + 4*(x.c*y.d+x.d*y.c) - 6*x.d*y.d⟩

def square {A : Type*} [CommRing A] (x : Coeff A) : Coeff A :=
  ⟨x.a^2+4*x.b*x.d+2*x.c^2-8*x.c*x.d+8*x.d^2,
   2*x.a*x.b+4*x.b*x.d+2*x.c^2-4*x.c*x.d+4*x.d^2,
   x.b^2+2*x.a*x.c+4*x.c*x.d-2*x.d^2,
   2*x.a*x.d+2*x.b*x.c-4*x.b*x.d-2*x.c^2+8*x.c*x.d-6*x.d^2⟩

theorem mul_self {A : Type*} [CommRing A] (x : Coeff A) :
    mul x x = square x := by
  unfold mul square
  congr 1 <;> ring

def map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (x : Coeff A) : Coeff B := ⟨f x.a, f x.b, f x.c, f x.d⟩

theorem map_mul {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (x y : Coeff A) : map f (mul x y) = mul (map f x) (map f y) := by
  simp [map, mul, map_ofNat]

theorem map_square {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (x : Coeff A) : map f (square x) = square (map f x) := by
  simp [map, square, map_ofNat]

abbrev Mask := Bool × Bool × Bool × Bool × Bool
def empty : Mask := (false, false, false, false, false)

def g0 {A : Type*} [CommRing A] : Coeff A := ⟨-1, 0, 0, 0⟩
def g1 {A : Type*} [CommRing A] : Coeff A := ⟨-1, 1, 0, 0⟩
def g2 {A : Type*} [CommRing A] : Coeff A := ⟨-1, -2, 1, 1⟩
def g3 {A : Type*} [CommRing A] : Coeff A := ⟨3, 5, 0, -1⟩
def g4 {A : Type*} [CommRing A] : Coeff A := ⟨0, 1, 0, 0⟩

def choose {A : Type*} [CommRing A] (b : Bool) (x : Coeff A) : Coeff A :=
  if b then x else one

def representative {A : Type*} [CommRing A] (e : Mask) : Coeff A :=
  mul (choose e.1 g0)
    (mul (choose e.2.1 g1)
      (mul (choose e.2.2.1 g2)
        (mul (choose e.2.2.2.1 g3) (choose e.2.2.2.2 g4))))

theorem mask_card : Fintype.card Mask = 32 := by decide

theorem representative_empty {A : Type*} [CommRing A] :
    representative (A := A) empty = one := by
  simp [representative, empty, choose, mul, one]

theorem map_representative {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (e : Mask) :
    map f (representative e) = representative (A := B) e := by
  simp only [representative, map_mul]
  have hc (b : Bool) (x : Coeff A) : map f (choose b x) = choose b (map f x) := by
    cases b <;> simp [choose, map, one]
  simp only [hc]
  simp [map, g0, g1, g2, g3, g4, map_ofNat]

variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

def eval (θ : K) (x : Coeff R) : K :=
  (rat x.a : K) + (rat x.b : K)*θ + (rat x.c : K)*θ^2 + (rat x.d : K)*θ^3

theorem eval_mul (θ : K) (hθ : θ^4 + 2*θ^3 - 2*θ - 2 = 0)
    (x y : Coeff R) : eval θ (mul x y) = eval θ x * eval θ y := by
  dsimp [eval, mul]
  simp only [_root_.map_add, _root_.map_sub, _root_.map_mul, _root_.map_pow,
    _root_.map_ofNat]
  push_cast
  linear_combination
    -((rat x.b : K)*(rat y.d : K) + (rat x.c : K)*(rat y.c : K)
      + (rat x.d : K)*(rat y.b : K)
      + ((rat x.c : K)*(rat y.d : K) + (rat x.d : K)*(rat y.c : K))*(θ-2)
      + (rat x.d : K)*(rat y.d : K)*(θ^2-2*θ+4)) * hθ

theorem eval_square (θ : K) (hθ : θ^4 + 2*θ^3 - 2*θ - 2 = 0)
    (x : Coeff R) : eval θ (square x) = (eval θ x)^2 := by
  rw [← mul_self, eval_mul θ hθ, pow_two]

theorem eval_one (θ : K) : eval θ one = 1 := by simp [eval, one]

theorem eval_choose (θ : K) (b : Bool) (x : Coeff R) :
    eval θ (choose b x) = if b then eval θ x else 1 := by
  cases b <;> simp [choose, eval_one]

theorem eval_representative (θ : K) (hθ : θ^4 + 2*θ^3 - 2*θ - 2 = 0)
    (e : Mask) :
    eval θ (representative e) =
      (if e.1 then (-1 : K) else 1) *
      ((if e.2.1 then θ-1 else 1) *
      ((if e.2.2.1 then θ^3+θ^2-2*θ-1 else 1) *
      ((if e.2.2.2.1 then 3+5*θ-θ^3 else 1) *
       (if e.2.2.2.2 then θ else 1)))) := by
  have h0 : eval θ g0 = -1 := by simp [eval, g0]
  have h1 : eval θ g1 = θ-1 := by simp [eval, g1]; ring
  have h2 : eval θ g2 = θ^3+θ^2-2*θ-1 := by simp [eval, g2, map_ofNat]; ring
  have h3 : eval θ g3 = 3+5*θ-θ^3 := by simp [eval, g3, map_ofNat]; ring
  have h4 : eval θ g4 = θ := by simp [eval, g4]
  simp only [representative, eval_mul θ hθ, eval_choose, h0, h1, h2, h3, h4]

end CuboidResidue
end

section
open CuboidLocal
namespace CuboidResidue

/- 模四的平方有两个简单的奇偶约束。剩下的单位平方还满足两个坐标等式。 -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma mask_test : ∀ e : Mask, e ≠ empty →
    let z := representative (A := ZMod 4) e
    2*z.b=0 → 2*z.d=0 → 2*z.a=2 ∧ 2*z.c=0 ∧ (z.a-z.b≠1 ∨ z.b≠z.d) := by
  rintro ⟨a,b,c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel

lemma coordinate_test (x : Coeff (ZMod 4)) (e : Mask) (he : e ≠ empty)
    (h : square x = representative e) : False := by
  have hm := mask_test e he
  dsimp only at hm
  rw [← h] at hm
  clear h
  obtain ⟨a,b,c,d⟩ := x
  simp only [square] at hm
  have h1 : ∀ a : ZMod 4, 2*a^2=2 → a^2=1 ∧ 2*a=2 := by decide
  have h0 : ∀ b : ZMod 4, 2*b^2=0 → 2*b=0 := by decide
  have hd : 2*d^2=2*d := (show ∀ d : ZMod 4, 2*d^2=2*d by decide) _
  obtain ⟨ha,hb,hn⟩ := hm (by clear * - a b c d; grind) (by clear * - a b c d; grind)
  obtain ⟨haa,ha'⟩ := h1 a (by clear * - ha; grind)
  have hb' := h0 b (by clear * - hb; grind)
  clear ha hb h0 h1 hm
  grind

theorem representative_not_square_mod_four (e : Mask) (he : e ≠ empty)
    (x : Coeff R) :
    map (res 2) (square x) ≠ map (res 2) (representative e) := by
  rw [map_square, map_representative]
  exact coordinate_test _ e he

end CuboidResidue
end

section
open CuboidLocal CuboidBasis CuboidResidue
namespace CuboidClasses

variable {K : Type} [Field K] [Algebra ℚ K]
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

def rep (θ : K) (e : Mask) := eval θ (representative e)

def combine (op : Bool → Bool → Bool) (e f : Mask) : Mask :=
  (op e.1 f.1, op e.2.1 f.2.1, op e.2.2.1 f.2.2.1, op e.2.2.2.1 f.2.2.2.1,
    op e.2.2.2.2 f.2.2.2.2)

lemma cancel_mask {e f : Mask} (h : combine xor e f = empty) : e = f := by
  have hx (a b : Bool) (hh : xor a b = false) : a = b := by
    cases a <;> cases b <;> first | rfl | contradiction
  simp only [combine,empty,Prod.mk.injEq] at h
  exact Prod.ext (hx _ _ h.1) (Prod.ext (hx _ _ h.2.1) (Prod.ext (hx _ _ h.2.2.1)
    (Prod.ext (hx _ _ h.2.2.2.1) (hx _ _ h.2.2.2.2))))

lemma rep_mul (θ : K) (hθ : θ^4+2*θ^3-2*θ-2=0) (e f : Mask) :
    rep θ e * rep θ f = rep θ (combine xor e f) * (rep θ (combine and e f))^2 := by
  have h (a b : Bool) (x : K) :
      (if a then x else 1)*(if b then x else 1) =
      (if xor a b then x else 1)*(if a && b then x else 1)^2 := by
    cases a <;> cases b <;> simp [sq]
  simp only [rep,eval_representative θ hθ,combine]
  rw [mul_mul_mul_comm, h, mul_mul_mul_comm (if e.2.1 then θ-1 else 1) _ (if f.2.1 then θ-1 else 1),
    h, mul_mul_mul_comm (if e.2.2.1 then θ^3+θ^2-2*θ-1 else 1) _
      (if f.2.2.1 then θ^3+θ^2-2*θ-1 else 1), h,
    mul_mul_mul_comm (if e.2.2.2.1 then 3+5*θ-θ^3 else 1) _
      (if f.2.2.2.1 then 3+5*θ-θ^3 else 1), h, h]
  ring

def ModTest : Prop := ∀ e : Mask, e ≠ empty → ∀ x : Coeff R,
  CuboidResidue.map (res 2) (square x) ≠ CuboidResidue.map (res 2) (representative e)

def near (z : Coeff R) : Coeff R := ⟨1+4*z.a,4*z.b,4*z.c,4*z.d⟩

lemma near_eval (θ : K) (z : Coeff R) : eval θ (near z) = 1+4*eval θ z := by
  simp only [near, eval, map_add, _root_.map_mul, map_ofNat, map_one]
  push_cast
  ring

lemma near_mul (z w : Coeff R) :
    CuboidResidue.map (res 2) (mul z (near w)) = CuboidResidue.map (res 2) z := by
  have hn : CuboidResidue.map (res 2) (near w) = one := by
    simp [CuboidResidue.map, near, one, map_ofNat, show (4:ZMod (2^2)) = 0 by decide]
  rw [CuboidResidue.map_mul,hn]
  simp [mul,one,CuboidResidue.map]

variable (θ : K)
  (hθ : θ^4+2*θ^3-2*θ-2=0)
  (hmin : (minpoly ℚ θ).natDegree=4)
  (hspan : ∀ x : K, ∃ a b c d : ℚ, x = (a:K)+b*θ+c*θ^2+d*θ^3)
  (htest : ModTest)

include hθ hmin hspan htest

theorem separate (e : Mask) (z : Coeff R)
    (hsq : IsSquare (rep θ e * (1+4*eval θ z))) : e = empty := by
  by_contra he
  let w := mul (representative e) (near z)
  obtain ⟨x,hx⟩ := hsq.exists_sq
  have hx' : x^2 = eval θ w := by
    rw [← hx]
    unfold w rep
    rw [eval_mul θ hθ,near_eval]
  obtain ⟨a,b,c,d,h⟩ := integral_sqrt θ hθ hmin hspan x w.a w.b w.c w.d hx'
  let t : Coeff R := ⟨a,b,c,d⟩
  have hh : eval θ (square t) = eval θ w := by
    rw [eval_square θ hθ]
    change (base θ a b c d)^2 = _
    rw [← h,hx']
  have hw : square t = w := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (base_inj θ hmin (square t).a (square t).b (square t).c
      (square t).d w.a w.b w.c w.d).mp hh
    exact (show square t = Coeff.mk w.a w.b w.c w.d from by
      rw [← h₁,← h₂,← h₃,← h₄])
  exact htest e he t (by rw [hw]; exact near_mul _ _)

theorem nonzero (e : Mask) : rep θ e ≠ 0 := by
  intro h
  have he := separate θ hθ hmin hspan htest e one (by rw [h,zero_mul]; exact ⟨0,by ring⟩)
  rw [he,rep,representative_empty,eval_one] at h
  exact one_ne_zero h

theorem distinct (e f : Mask) (h : IsSquare (rep θ e * rep θ f)) : e = f := by
  apply cancel_mask
  apply separate θ hθ hmin hspan htest _ ⟨0,0,0,0⟩
  have hn := nonzero θ hθ hmin hspan htest (combine and e f)
  obtain ⟨x,hx⟩ := h.exists_sq
  rw [rep_mul θ hθ] at hx
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨x/rep θ (combine and e f),?_⟩
  simp only [eval,map_zero,Rat.cast_zero,zero_mul,add_zero,mul_zero,mul_one]
  rw [div_pow, ← hx,mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)]

theorem exhaustive (r : Fin 32 → K)
    (hr : ∀ e : Mask, rep θ e ≠ 0 → ∃ j, ∃ y : K, rep θ e = r j * y^2)
    (x : K) (hx : ∃ j, ∃ y : K, x = r j * y^2)
    (z : Coeff R) (hz : x = 1+4*eval θ z) : IsSquare x := by
  choose f y hy using fun e => hr e (nonzero θ hθ hmin hspan htest e)
  have hf : Function.Injective f := by
    intro e g h
    apply distinct θ hθ hmin hspan htest
    exact ⟨r (f g)*y e*y g,by rw [hy e,hy g,h];ring⟩
  have hs := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by rw [mask_card,Fintype.card_fin]⟩).2
  obtain ⟨j,u,hu⟩ := hx
  obtain ⟨e,rfl⟩ := hs j
  have hh : IsSquare (rep θ e * x) := ⟨r (f e)*y e*u,by rw [hy e,hu];ring⟩
  have he := separate θ hθ hmin hspan htest e z (hz ▸ hh)
  rwa [he,rep,representative_empty,eval_one,one_mul] at hh

end CuboidClasses
end

section
open Polynomial CuboidLocal CuboidPoint CuboidMid CuboidQuartic
namespace CuboidCRT

def i : R →+* K := (algebraMap ℚ K).comp rat
def ev : R[X] →+* K := (aeval θ : ℚ[X] →ₐ[ℚ] K).toRingHom.comp (mapRingHom rat)

lemma ev_X : ev X = θ := by change aeval θ (X.map rat) = θ; simp
lemma ev_C (a : R) : ev (C a) = (rat a : K) := by
  change aeval θ ((C a).map rat) = _
  simp

lemma min_deg : (minpoly ℚ θ).natDegree = 4 := by rw [θ_minpoly,φ_natDegree]

lemma span4 (x : K) : ∃ a b c d : ℚ, x = (a:K)+b*θ+c*θ^2+d*θ^3 := by
  let v := powerBasis4.basis.repr x
  refine ⟨v 0,v 1,v 2,v 3,?_⟩
  have h : ∑ j : Fin 4, v j • θ^j.val = x := by
    refine Eq.trans ?_ (powerBasis4.basis.sum_repr x)
    refine Finset.sum_congr rfl ?_
    intro j _
    exact congrArg (fun z : K => v j • z) (powerBasis4.basis_eq_pow j).symm
  rw [Fin.sum_univ_four] at h
  simp only [Algebra.smul_def, Fin.coe_ofNat_eq_mod,
    Nat.reduceMod, pow_zero, mul_one, pow_one] at h
  exact h.symm

lemma θ_ne : θ ≠ 0 := by
  intro h
  have he := θ_equation
  rw [h] at he
  norm_num at he

lemma vanishes : ev F = 0 := by
  simp only [F,map_add,map_pow,map_sub,map_mul,map_ofNat,ev_X]
  linear_combination (θ-1)*θ_equation

lemma at_one : F.eval 1 = 0 := by norm_num [F]

lemma φ_dvd {p : R[X]} (hp : ev p = 0) : φ ∣ p.map rat := by
  rw [← θ_minpoly]
  exact minpoly.dvd ℚ θ hp

lemma low {p : R[X]} (hd : p.natDegree ≤ 4) (h₁ : p.eval 1 = 0) (h₂ : ev p = 0) :
    p = 0 := by
  have he : (p.map rat).eval 1 = 0 := by
    simpa only [map_one, h₁, map_zero] using (eval_map_apply (p:=p) rat 1)
  have h := eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le φ_monic (φ_dvd h₂)
    (by rw [φ_natDegree,natDegree_map_eq_of_injective rat_inj]; exact hd)
  have hh : φ.eval 1 = -1 := by norm_num [φ]
  rw [h,eval_mul,hh,eval_C,neg_one_mul,neg_eq_zero] at he
  apply Polynomial.map_injective rat rat_inj
  rw [h,he,map_zero,mul_zero,Polynomial.map_zero]

lemma test {p : R[X]} (h₁ : p.eval 1 = 0) (h₂ : ev p = 0) : F ∣ p := by
  apply (modByMonic_eq_zero_iff_dvd monicF).mp
  have hf : F ≠ 1 := by intro h; have hd := degreeF; simp [h] at hd
  apply low
  · have h := natDegree_modByMonic_lt p monicF hf
    rw [degreeF] at h
    omega
  · rw [modByMonic_eq_sub_mul_div,eval_sub,eval_mul,at_one,h₁,zero_mul,sub_zero]
  · rw [modByMonic_eq_sub_mul_div,map_sub,map_mul,vanishes,h₂,zero_mul,sub_zero]

lemma evG_ne (a b : R) : ev (G a b) ≠ 0 := by
  intro h
  have hn : (G a b).map rat ≠ 0 := ((monicG a b).map rat).ne_zero
  have hd := natDegree_le_of_dvd (φ_dvd h) hn
  rw [φ_natDegree,natDegree_map_eq_of_injective rat_inj,degreeG] at hd
  omega

lemma regular (a b : R) : Regular a b := by
  intro p hd hp
  obtain ⟨q,hq⟩ := hp
  apply low hd
  · have hu : (G a b).eval 1 ≠ 0 := by
      apply IsUnit.ne_zero
      apply unit_iff.mpr
      simp [G,lin,map_ofNat,show (8:ZMod 2)=0 by decide]
    have h := congrArg (Polynomial.eval 1) hq
    rw [eval_mul,eval_mul,eval_pow,eval_X,one_pow,one_mul,eval_mul,at_one,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hu
  · have h := congrArg ev hq
    rw [map_mul,map_mul,map_pow,ev_X,map_mul,vanishes,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (pow_ne_zero _ θ_ne) (evG_ne a b))

lemma assemble {a b s : R} (hs : 1+8*(a+b) = (1+4*s)^2)
    (p : R[X]) (hp : θ^2*(ev p-((rat a:K)*θ+rat b))+2*(ev p)^2 = 0) :
    CuboidMid.Root a b := by
  let g : R[X] := X^4+2*X^3-2*X-2
  have hg : g.eval 1 = -1 := by norm_num [g]
  have hg' : ev g = 0 := by
    simp only [g,map_add,map_sub,map_mul,map_pow,map_ofNat,ev_X]
    exact θ_equation
  let q := p+C (p.eval 1-s)*g
  have hq : q.eval 1 = s := by
    rw [show q = p+C (p.eval 1-s)*g from rfl,eval_add,eval_mul,hg,eval_C]
    ring
  have hq' : ev q = ev p := by simp [q,hg']
  refine ⟨q,test ?_ ?_⟩
  · simp only [lin,eval_add,eval_mul,eval_pow,eval_C,eval_sub,eval_X,eval_ofNat,hq]
    apply mul_left_cancel₀ (show (8:R) ≠ 0 by norm_num)
    linear_combination -hs
  · simpa only [lin,map_add,map_mul,map_pow,ev_C,map_sub,ev_X,map_ofNat,hq'] using hp

end CuboidCRT
end

section
open Polynomial CuboidLocal CuboidBasis

namespace CuboidExtract

/-- 模二平方恒等式，不枚举高模数的系数。 -/
theorem bit_sq (x : R) : (bit x)^2 = bit x := ZMod.pow_card _

theorem bit_cases (x : R) : bit x = 0 ∨ bit x = 1 := by
  have hz : bit x * (bit x - 1) = 0 := by linear_combination bit_sq x
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

/-- 三个平方系数方程强制平方根在模四下等于正负 θ²。 -/
theorem coeff_shape (A B C D b : R)
    (h0 : A^2+4*B*D+2*C^2-8*C*D+8*D^2 = 2)
    (h1 : 2*A*B+4*B*D+2*C^2-4*C*D+4*D^2 = 2)
    (h2 : B^2+2*A*C+4*C*D-2*D^2 = 8*b) :
    ∃ e f g h : R,
      (A=4*e ∧ B=4*f ∧ C=1+4*g ∧ D=4*h) ∨
      (-A=4*e ∧ -B=4*f ∧ -C=1+4*g ∧ -D=4*h) := by
  have z2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  have z4 : (4 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 4 2).mpr (by norm_num)
  have z8 : (8 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 8 2).mpr (by norm_num)
  have ha : bit A = 0 := by
    have hh := congrArg bit h0
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_one,
      bit_sq, z2, z4, z8, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
      zero_sub, neg_eq_zero] at hh
    exact hh
  have hb : bit B = 0 := by
    have hh := congrArg bit h2
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_one,
      bit_sq, z2, z4, z8, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
      zero_sub, neg_eq_zero] at hh
    exact hh
  obtain ⟨u, hu⟩ := bit_zero.mp ha
  obtain ⟨v, hv⟩ := bit_zero.mp hb
  have h0' : 2*u^2+4*v*D+C^2-4*C*D+4*D^2 = 1 := by
    apply mul_left_cancel₀ (by norm_num : (2:R) ≠ 0)
    rw [hu, hv] at h0
    linear_combination h0
  have h2' : 2*v^2+2*u*C+2*C*D-D^2 = 4*b := by
    apply mul_left_cancel₀ (by norm_num : (2:R) ≠ 0)
    rw [hu, hv] at h2
    linear_combination h2
  have hd : bit D = 0 := by
    have hh := congrArg bit h2'
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_one,
      bit_sq, z2, z4, z8, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
      zero_sub, neg_eq_zero] at hh
    exact hh
  have hc : bit C = 1 := by
    have hh := congrArg bit h0'
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_one,
      bit_sq, z2, z4, z8, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
      zero_sub, neg_eq_zero] at hh
    exact hh
  obtain ⟨w, hw⟩ := bit_zero.mp hd
  obtain ⟨t, ht⟩ := bit_zero.mp (show bit (C-1) = 0 by simp [hc])
  have hct : C = 1+2*t := by linear_combination ht
  have hu' : u^2+4*v*w+2*t+2*t^2-4*w-8*t*w+8*w^2 = 0 := by
    apply mul_left_cancel₀ (by norm_num : (2:R) ≠ 0)
    rw [hw, hct] at h0'
    linear_combination h0'
  have hue : bit u = 0 := by
    have hh := congrArg bit hu'
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_one,
      bit_sq, z2, z4, z8, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
      zero_sub, neg_eq_zero] at hh
    exact hh
  obtain ⟨e, he⟩ := bit_zero.mp hue
  have hA : A = 4*e := by rw [hu, he]; ring
  have hv' : v^2+2*e*C+2*C*w-2*w^2 = 2*b := by
    apply mul_left_cancel₀ (by norm_num : (4:R) ≠ 0)
    rw [hA, hv, hw] at h2
    linear_combination h2
  have hve : bit v = 0 := by
    have hh := congrArg bit hv'
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_one,
      bit_sq, z2, z4, z8, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
      zero_sub, neg_eq_zero] at hh
    exact hh
  obtain ⟨f, hf⟩ := bit_zero.mp hve
  have hB : B = 4*f := by rw [hv, hf]; ring
  have hw' : 4*e*f+4*f*w+t+t^2-w-2*t*w+2*w^2 = 0 := by
    apply mul_left_cancel₀ (by norm_num : (8:R) ≠ 0)
    rw [hA, hB, hct, hw] at h1
    linear_combination h1
  have hwe : bit w = 0 := by
    have htadd : bit t + bit t = 0 := by rw [← two_mul, z2, zero_mul]
    have hh := congrArg bit hw'
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_one,
      bit_sq, z2, z4, z8, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
      zero_sub, neg_eq_zero, htadd] at hh
    exact hh
  obtain ⟨h, hh⟩ := bit_zero.mp hwe
  have hD : D = 4*h := by rw [hw, hh]; ring
  rcases bit_cases t with ht0 | ht1
  · obtain ⟨g, hg⟩ := bit_zero.mp ht0
    refine ⟨e, f, g, h, Or.inl ⟨hA, hB, ?_, hD⟩⟩
    rw [hct, hg]
    ring
  · obtain ⟨g, hg⟩ := bit_zero.mp (show bit (t-1) = 0 by simp [ht1])
    refine ⟨-e, -f, -1-g, -h, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [hA]; ring
    · rw [hB]; ring
    · rw [hct]; linear_combination -2*hg
    · rw [hD]; ring

variable {K : Type} [Field K] [Algebra ℚ K]
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

theorem extract (θ : K) (hθ : θ^4+2*θ^3-2*θ-2=0)
    (hmin : (minpoly ℚ θ).natDegree=4)
    (hspan : ∀ x : K, ∃ a b c d : ℚ, x = (a:K)+b*θ+c*θ^2+d*θ^3)
    (a b : R) (hsq : IsSquare (θ^2*(θ^2+8*((rat a:K)*θ+rat b)))) :
    ∃ e f g h : R,
      θ^2*(base θ e f g h-((rat a:K)*θ+rat b))+2*(base θ e f g h)^2=0 := by
  obtain ⟨x, hx⟩ := hsq
  have hx2 : x^2 = θ^2*(θ^2+8*((rat a:K)*θ+rat b)) := by
    simpa only [pow_two] using hx.symm
  have hexpand : θ^2*(θ^2+8*((rat a:K)*θ+rat b)) =
      base θ 2 2 (8*b) (-2+8*a) := by
    simp only [base, map_add, map_neg, map_mul, map_ofNat]
    push_cast
    linear_combination hθ
  obtain ⟨A, B, C, D, hr⟩ := integral_sqrt θ hθ hmin hspan x
    2 2 (8*b) (-2+8*a) (hx2.trans hexpand)
  have hs : (base θ A B C D)^2 = base θ 2 2 (8*b) (-2+8*a) := by
    rw [← hr]
    exact hx2.trans hexpand
  rw [base_sq θ hθ] at hs
  obtain ⟨h0, h1, h2, _⟩ := (base_inj θ hmin _ _ _ _ _ _ _ _).mp hs
  obtain ⟨e, f, g, h, hc⟩ := coeff_shape A B C D b h0 h1 h2
  have hroot : x = θ^2+4*base θ e f g h ∨ -x = θ^2+4*base θ e f g h := by
    rcases hc with hc | hc
    · left
      rcases hc with ⟨rfl, rfl, rfl, rfl⟩
      rw [hr]
      simp only [base, map_add, map_mul, map_ofNat, map_one]
      push_cast
      ring
    · right
      rcases hc with ⟨hA, hB, hC, hD⟩
      have hbase : -base θ A B C D = base θ (-A) (-B) (-C) (-D) := by
        simp only [base, map_neg, Rat.cast_neg]
        ring
      rw [hr, hbase, hA, hB, hC, hD]
      simp only [base, map_add, map_mul, map_ofNat, map_one]
      push_cast
      ring
  have hsquare : (θ^2+4*base θ e f g h)^2 =
      θ^2*(θ^2+8*((rat a:K)*θ+rat b)) := by
    rcases hroot with hx | hx
    · rw [← hx]; exact hx2
    · rw [← hx, neg_sq]; exact hx2
  refine ⟨e, f, g, h, ?_⟩
  apply mul_left_cancel₀ (by norm_num : (8:K) ≠ 0)
  linear_combination hsquare

end CuboidExtract
end

section
open Polynomial CuboidLocal CuboidPoint CuboidQuartic CuboidCRT CuboidPrimes
open CuboidClasses CuboidBasis
open scoped NumberField

namespace CuboidGlobal

def Outside (x : K) : Prop :=
  ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
    v.valuation K θ = 1 ∧ v.valuation K γ = 1 → IsSquare (v.valuation K x)

theorem out_rep (e : CuboidResidue.Mask) : Outside (rep θ e) := by
  intro v hv
  obtain ⟨_,h₁,h₂,_⟩ := valuations v hv.1 hv.2
  have h₃ : v.valuation K (3+5*θ-θ^3) = 1 := hv.2
  have h₄ := hv.1
  have hi (b : Bool) (x : K) (h : v.valuation K x = 1) :
      v.valuation K (if b then x else 1) = 1 := by split <;> simp [h]
  rw [rep,CuboidResidue.eval_representative θ θ_equation,map_mul,map_mul,map_mul,map_mul,
    hi _ _ (show v.valuation K (-1) = 1 by simp), hi _ _ h₁,hi _ _ h₂,hi _ _ h₃,hi _ _ h₄]
  simp

lemma gθ (a b : R) : ev (G a b) = θ^2+8*((rat a:K)*θ+rat b) := by
  simp only [G,lin,map_add,map_pow,map_ofNat,map_mul,ev_C,ev_X]

lemma out_g (even : CuboidShift.EvenVal) {a b : R} (h : Pt a b) :
    Outside (ev (G a b)) := by
  intro v hv
  obtain ⟨h₂,h₁,_,hd⟩ := valuations v hv.1 hv.2
  have hf : θ^5+θ^4-2*θ^3-2*θ^2+2=0 := by linear_combination (θ-1)*θ_equation
  have hder : v.valuation K (5*θ^4+4*θ^3-6*θ^2-4*θ) = 1 := by
    have he : 5*θ^4+4*θ^3-6*θ^2-4*θ = (θ-1)*(4*θ^3+6*θ^2-2) := by
      linear_combination θ_equation
    rw [he,map_mul,h₁,hd,one_mul]
  have hi (u : R) : i u = (rat u : K) := by simp [i]
  have hh := CuboidShift.shift even i (v.valuation K) h₂ h θ hv.1.le hf hder
  rw [gθ]
  rw [map_mul,map_mul,map_ofNat,hi,hi] at hh
  convert hh using 2
  ring

lemma integral_class (a b : R) :
    ∃ z : CuboidResidue.Coeff R, θ^2*(1+4*CuboidResidue.eval θ z) = ev (G a b) := by
  refine ⟨CuboidResidue.mul ⟨2,2,-1,-1⟩ ⟨b,a,0,0⟩,?_⟩
  rw [CuboidResidue.eval_mul θ θ_equation,gθ]
  simp only [CuboidResidue.eval,map_zero,map_neg,map_ofNat,map_one]
  push_cast
  linear_combination -4*((rat a:K)*θ+rat b)*(θ-1)*θ_equation

theorem square (even : CuboidShift.EvenVal) (test : ModTest)
    {a b : R} (h : Pt a b) : IsSquare (θ^2 * ev (G a b)) := by
  obtain ⟨z,hz⟩ := integral_class a b
  let x := 1+4*CuboidResidue.eval θ z
  have hn : x ≠ 0 := by
    intro hx
    exact evG_ne a b (hz.symm.trans (mul_eq_zero_of_right _ hx))
  have hx : Outside x := by
    intro v hv
    have h' := out_g even h v hv
    rw [← hz,map_mul,map_pow,hv.1,one_pow,one_mul] at h'
    exact h'
  obtain ⟨r,hr⟩ := reps
  have hrep (e : CuboidResidue.Mask) (he : rep θ e ≠ 0) := hr _ he (out_rep e)
  obtain ⟨y,hy⟩ := (exhaustive θ θ_equation min_deg span4 test r hrep x
    (hr x hn hx) z rfl).exists_sq
  rw [← hz]
  change IsSquare (θ^2*(θ^2*x))
  exact ⟨θ^2*y,by rw [hy];ring⟩

theorem root (even : CuboidShift.EvenVal) (sq : CuboidShift.RationalSquare)
    (test : ModTest)
    (extract : ∀ a b : R, IsSquare (θ^2*(θ^2+8*((rat a:K)*θ+rat b))) →
      ∃ e f g h : R, θ^2*(base θ e f g h-((rat a:K)*θ+rat b))+2*(base θ e f g h)^2=0)
    {a b : R} (h : Pt a b) : CuboidMid.Root a b := by
  have hsq := square even test h
  rw [gθ] at hsq
  obtain ⟨e,f,g,k,hp⟩ := extract a b hsq
  have hc : Good (4*(2*a)) (4*(2*b)) := by
    rw [show (4:R)*(2*a)=8*a by ring,show (4:R)*(2*b)=8*b by ring]
    exact h
  obtain ⟨s,hs⟩ := (CuboidShift.rational even sq hc).2
  apply assemble (s:=s) (by linear_combination hs) (C e+C f*X+C g*X^2+C k*X^3)
  simp only [map_add,map_mul,map_pow,ev_C,ev_X]
  exact hp

end CuboidGlobal
end

section
namespace CuboidCases
open CuboidLocal


set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma rat_mem (x : R) : rat x ∈ oddDen := by
  change x.val ∈ oddDen
  exact x.property

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma sq_mem (x : ℚ) (h : x^2 ∈ oddDen) : x ∈ oddDen := by
  change ‖(x : ℚ_[2])‖ ≤ 1
  change ‖((x^2 : ℚ) : ℚ_[2])‖ ≤ 1 at h
  rw [Rat.cast_pow, norm_pow] at h
  nlinarith [norm_nonneg (x : ℚ_[2])]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma inverse_nonmem (x : ℚ) (h : x ∉ oddDen) :
    ∃ q : R, rat q = x⁻¹ ∧ (2:R) ∣ q := by
  have hn : 1 < ‖(x : ℚ_[2])‖ := by
    exact lt_of_not_ge h
  have hi : ‖((x⁻¹ : ℚ) : ℚ_[2])‖ < 1 := by
    rw [Rat.cast_inv, norm_inv]
    exact inv_lt_one_of_one_lt₀ hn
  let q : R := ⟨x⁻¹, hi.le⟩
  refine ⟨q, rfl, dvd_lift 2 q ?_⟩
  have hd := (PadicInt.norm_lt_one_iff_dvd (into q)).mp hi
  simpa only [map_ofNat, Nat.cast_ofNat] using hd

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma square_not_five (z : ZMod 8) : z^2 ≠ 5 := by
  fin_cases z <;> decide

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma square_not_neg_one (z : ZMod 4) : z^2 ≠ -1 := by
  fin_cases z <;> decide

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma u_mem (u t : ℚ)
    (ha : t^2-3*t*u^2+2*t*u+2*t+u^4-u^3-2*u^2+2*u=0) :
    u ∈ oddDen := by
  by_contra hu
  have hu0 : u ≠ 0 := by
    intro h; subst u; exact hu oddDen.zero_mem
  obtain ⟨q, hq, q2⟩ := inverse_nonmem u hu
  let z : ℚ := (2*t-3*u^2+2*u+2) / u^2
  have hz : z^2 = rat (5-8*q+4*q^4) := by
    dsimp [z]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hq]
    field_simp [hu0]
    nlinarith [ha]
  have hzmem : z ∈ oddDen := by
    apply sq_mem
    rw [hz]
    exact rat_mem (5-8*q+4*q^4)
  let Z : R := ⟨z,hzmem⟩
  have hZ : rat Z = z := rfl
  have he : Z^2 = 5-8*q+4*q^4 := by
    apply rat_inj
    simpa only [map_pow, hZ] using hz
  obtain ⟨r, hr⟩ := q2
  have he8 := congrArg (res 3) he
  rw [hr] at he8
  norm_num [map_ofNat, map_add, map_sub, map_mul, map_pow, mul_pow, ← mul_assoc] at he8
  simp only [show (16 : ZMod (2^3)) = 0 by decide,
    show (64 : ZMod (2^3)) = 0 by decide, zero_mul, sub_zero, add_zero] at he8
  exact square_not_five (res 3 Z) he8

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma monic_quad_mem (x : ℚ) (a b : R)
    (h : x^2+rat a*x+rat b=0) : x ∈ oddDen := by
  by_contra hx
  have hx0 : x ≠ 0 := by intro h; subst x; exact hx oddDen.zero_mem
  obtain ⟨q, hq, hq2⟩ := inverse_nonmem x hx
  have he : (1:R)+a*q+b*q^2 = 0 := by
    apply rat_inj
    simp only [map_add, map_mul, map_pow, map_one, map_zero, hq]
    field_simp [hx0]
    nlinarith [h]
  have hb := congrArg bit he
  simp only [map_add, map_mul, map_pow, map_one, map_zero, bit_zero.mpr hq2] at hb
  norm_num at hb

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma circle_mem (v w : ℚ) (hc : v^2+w^2=1) : v ∈ oddDen := by
  by_contra hv
  have hv0 : v ≠ 0 := by intro h; subst v; exact hv oddDen.zero_mem
  obtain ⟨q, hq, hq2⟩ := inverse_nonmem v hv
  have hz : (w/v)^2 = rat (q^2-1) := by
    simp only [map_sub, map_pow, map_one, hq]
    field_simp [hv0]
    nlinarith [hc]
  have hzmem : w/v ∈ oddDen := by
    apply sq_mem
    rw [hz]
    exact rat_mem (q^2-1)
  let Z : R := ⟨w/v, hzmem⟩
  have hZ : rat Z = w/v := rfl
  have he : Z^2 = q^2-1 := by
    apply rat_inj
    simpa only [map_pow, hZ] using hz
  obtain ⟨r, hr⟩ := hq2
  have he4 := congrArg (res 2) he
  rw [hr] at he4
  norm_num [map_ofNat, map_sub, map_mul, map_pow, mul_pow, ← mul_assoc] at he4
  simp only [show (4 : ZMod (2^2)) = 0 by decide, zero_mul, zero_sub] at he4
  exact square_not_neg_one (res 2 Z) he4

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma even_w_mod_four : ∀ u t w : ZMod 4,
    -2*t^2*u+t^2+t*u^3-t*u^2-2*t*u+2*t+2*w^2=0 → 2*w=0 := by
  decide

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma circle_mod_eight : ∀ v w : ZMod 8,
    v^2+w^2=1 → 4*w=0 → 2*w=0 := by
  decide

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma sign_mod_four : ∀ v : ZMod 4, v^2=1 → v-1=0 ∨ -v-1=0 := by
  decide

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma cases_mod_thirtytwo : ∀ u t : ZMod 32,
    t^2-3*t*u^2+2*t*u+2*t+u^4-u^3-2*u^2+2*u=0 →
    -2*t^2*u+t^2+t*u^3-t*u^2-2*t*u+2*t=0 →
    (2*u=0 ∧ 2*t=0) ∨ (2*u=0 ∧ 2*(t+2)=0) ∨
      (8*(u-1)=0 ∧ 8*t=0) := by
  decide

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma cancel_res (n k : ℕ) (x : R)
    (h : res (n+k) ((2:R)^k*x)=0) : (2:R)^n ∣ x := by
  have hd := res_zero.mp h
  rw [pow_add, mul_comm ((2:R)^n) ((2:R)^k)] at hd
  exact (mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num : (2:R) ≠ 0))).mp hd

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma w_four (V W U T : R)
    (hc : V^2+W^2=1)
    (hb : -2*T^2*U+T^2+T*U^3-T*U^2-2*T*U+2*T+2*W^2=0) :
    (4:R) ∣ W := by
  have hb4 := congrArg (res 2) hb
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero] at hb4
  have he := even_w_mod_four (res 2 U) (res 2 T) (res 2 W) hb4
  have hd : (2:R) ∣ W := by
    have h := cancel_res 1 1 W (by simpa [map_ofNat] using he)
    norm_num at h
    exact h
  obtain ⟨r, hr⟩ := hd
  have hc8 := congrArg (res 3) hc
  simp only [map_add, map_pow, map_one] at hc8
  have he8 : 4*res 3 W = 0 := by
    rw [hr]
    norm_num [map_ofNat, map_mul, ← mul_assoc]
    simp only [show (8 : ZMod (2^3)) = 0 by decide, zero_mul]
  have h8 := circle_mod_eight (res 3 V) (res 3 W) hc8 he8
  have h := cancel_res 2 1 W (by simpa [map_ofNat] using h8)
  norm_num at h
  exact h

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma choose_sign (V W : R) (hc : V^2+W^2=1) (hw : (4:R) ∣ W) :
    ∃ y : R, (rat y)^2=(rat V)^2 ∧ (4:R) ∣ y-1 := by
  obtain ⟨r, hr⟩ := hw
  have hc4 := congrArg (res 2) hc
  rw [hr] at hc4
  norm_num [map_ofNat, map_add, map_mul, map_pow, mul_pow] at hc4
  simp only [show (16 : ZMod (2^2)) = 0 by decide, zero_mul, add_zero] at hc4
  rcases sign_mod_four (res 2 V) hc4 with h | h
  · refine ⟨V, rfl, ?_⟩
    have hd : (2:R)^2 ∣ V-1 := res_zero.mp (by simpa using h)
    norm_num at hd
    exact hd
  · refine ⟨-V, by simp, ?_⟩
    have hd : (2:R)^2 ∣ -V-1 := res_zero.mp (by simpa using h)
    norm_num at hd
    exact hd

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma odd_mod_sixteen : ∀ a b c : ZMod 16,
    4*b^2+b-a+4*a^2=0 →
    -b^2-8*a*b^2-a*b+8*a^2*b+2*c^2=0 →
    8*a=0 ∧ 8*b=0 := by
  intro a b c ha
  revert c
  revert ha
  revert b a
  decide

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma odd_lift (W U T : R)
    (ha : T^2-3*T*U^2+2*T*U+2*T+U^4-U^3-2*U^2+2*U=0)
    (hb : -2*T^2*U+T^2+T*U^3-T*U^2-2*T*U+2*T+2*W^2=0)
    (hu : (4:R) ∣ U-1) (ht : (4:R) ∣ T) (hw : (4:R) ∣ W) :
    (8:R) ∣ U-1 ∧ (8:R) ∣ T := by
  obtain ⟨a, ha4⟩ := hu
  obtain ⟨b, ht4⟩ := ht
  obtain ⟨c, hw4⟩ := hw
  have hu4 : U=1+4*a := by linear_combination ha4
  have hA : 4*b^2+b-16*a*b-48*a^2*b-a+4*a^2+48*a^3+64*a^4=0 := by
    have he : (4:R)*(4*b^2+b-16*a*b-48*a^2*b-a+4*a^2+48*a^3+64*a^4)=0 := by
      rw [hu4, ht4] at ha
      linear_combination ha
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  have hB : -b^2-8*a*b^2-a*b+8*a^2*b+16*a^3*b+2*c^2=0 := by
    have he : (16:R)*(-b^2-8*a*b^2-a*b+8*a^2*b+16*a^3*b+2*c^2)=0 := by
      rw [hu4, ht4, hw4] at hb
      linear_combination hb
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  have hA16 := congrArg (res 4) hA
  have hB16 := congrArg (res 4) hB
  norm_num [map_ofNat, map_add, map_sub, map_mul, map_pow, map_neg] at hA16 hB16
  simp only [show (16 : ZMod (2^4)) = 0 by decide,
    show (48 : ZMod (2^4)) = 0 by decide,
    show (64 : ZMod (2^4)) = 0 by decide, zero_mul, sub_zero, add_zero] at hA16 hB16
  have hh := odd_mod_sixteen (res 4 a) (res 4 b) (res 4 c) hA16 hB16
  have ha2 : (2:R) ∣ a := by
    have h := cancel_res 1 3 a (by norm_num [map_ofNat]; exact hh.1)
    norm_num at h
    exact h
  have hb2 : (2:R) ∣ b := by
    have h := cancel_res 1 3 b (by norm_num [map_ofNat]; exact hh.2)
    norm_num at h
    exact h
  constructor
  · rw [ha4]
    convert mul_dvd_mul_left (4:R) ha2 using 1 <;> norm_num
  · rw [ht4]
    convert mul_dvd_mul_left (4:R) hb2 using 1 <;> norm_num

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
lemma classify_integral (V W U T : R)
    (hc : V^2+W^2=1)
    (ha : T^2-3*T*U^2+2*T*U+2*T+U^4-U^3-2*U^2+2*U=0)
    (hb : -2*T^2*U+T^2+T*U^3-T*U^2-2*T*U+2*T+2*W^2=0) :
    ∃ y : R, (rat y)^2=(rat V)^2 ∧ (4:R) ∣ y-1 ∧
    (((16:R) ∣ U ∧ (16:R) ∣ T) ∨
     ((16:R) ∣ U ∧ (16:R) ∣ T+2) ∨
     ((8:R) ∣ U-1 ∧ (8:R) ∣ T)) := by
  have hw4 := w_four V W U T hc hb
  obtain ⟨y, hy, hy4⟩ := choose_sign V W hc hw4
  refine ⟨y, hy, hy4, ?_⟩
  have ha32 := congrArg (res 5) ha
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at ha32
  have hb32 := congrArg (res 5) hb
  obtain ⟨r, hr⟩ := hw4
  rw [hr] at hb32
  norm_num [map_ofNat, map_add, map_sub, map_mul, map_pow, map_neg, mul_pow, ← mul_assoc] at hb32
  simp only [show (32 : ZMod (2^5)) = 0 by decide, zero_mul, add_zero] at hb32
  have h := cases_mod_thirtytwo (res 5 U) (res 5 T) ha32
    (by simpa only [neg_mul] using hb32)
  have d16 (x : R) (h : 2*res 5 x=0) : (16:R) ∣ x := by
    have hd := cancel_res 4 1 x (by simpa [map_ofNat] using h)
    norm_num at hd
    exact hd
  have d4 (x : R) (h : 8*res 5 x=0) : (4:R) ∣ x := by
    have hd := cancel_res 2 3 x (by norm_num [map_ofNat]; exact h)
    norm_num at hd
    exact hd
  rcases h with ⟨hu, ht⟩ | ⟨hu, ht⟩ | ⟨hu, ht⟩
  · exact Or.inl ⟨d16 U hu, d16 T ht⟩
  · exact Or.inr (Or.inl ⟨d16 U hu, d16 (T+2) (by simpa [map_ofNat] using ht)⟩)
  · exact Or.inr (Or.inr (odd_lift W U T ha hb
      (d4 (U-1) (by simpa using hu)) (d4 T ht) ⟨r, hr⟩))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 100000 in
theorem classify (v w u t : ℚ) (hv : v ≠ 0) (hw : w ≠ 0) (hc : v^2+w^2=1)
    (ha : t^2-3*t*u^2+2*t*u+2*t+u^4-u^3-2*u^2+2*u=0)
    (hb : -2*t^2*u+t^2+t*u^3-t*u^2-2*t*u+2*t+2*w^2=0) :
    ∃ y U T : R, (rat y)^2=v^2 ∧ rat U=u ∧ rat T=t ∧ (4:R) ∣ y-1 ∧
    (((16:R) ∣ U ∧ (16:R) ∣ T) ∨ ((16:R) ∣ U ∧ (16:R) ∣ T+2) ∨
      ((8:R) ∣ U-1 ∧ (8:R) ∣ T)) := by
  let U : R := ⟨u, u_mem u t ha⟩
  have hU : rat U = u := rfl
  have ht : t ∈ oddDen := by
    apply monic_quad_mem t (-3*U^2+2*U+2) (U^4-U^3-2*U^2+2*U)
    simpa only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hU] using
      (show t^2+(-3*u^2+2*u+2)*t+(u^4-u^3-2*u^2+2*u)=0 by nlinarith [ha])
  let T : R := ⟨t,ht⟩
  let V : R := ⟨v,circle_mem v w hc⟩
  let W : R := ⟨w,circle_mem w v (by nlinarith [hc])⟩
  have hT : rat T = t := rfl
  have hV : rat V = v := rfl
  have hW : rat W = w := rfl
  have hcR : V^2+W^2=1 := by
    apply rat_inj
    simpa only [map_add, map_pow, map_one, hV, hW] using hc
  have haR : T^2-3*T*U^2+2*T*U+2*T+U^4-U^3-2*U^2+2*U=0 := by
    apply rat_inj
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, hT, hU] using ha
  have hbR : -2*T^2*U+T^2+T*U^3-T*U^2-2*T*U+2*T+2*W^2=0 := by
    apply rat_inj
    simpa only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero, hT, hU, hW] using hb
  obtain ⟨y, hy, hy4, hh⟩ := classify_integral V W U T hcR haR hbR
  exact ⟨y, U, T, by simpa only [hV] using hy, hU, hT, hy4, hh⟩

end CuboidCases
end

section
namespace CuboidMove
open Polynomial CuboidLocal CuboidPoint

set_option maxHeartbeats 800000 in
lemma equations {a t y : R}
    (hg : X^2+lin (1+a) t ∣ F - 2*(C y)^2) :
    t-a+t^2-3*t*a^2-4*t*a+a^4+3*a^3+a^2 = 0 ∧
    2-2*y^2+t*(-2*t*a-t+a^3+2*a^2-a) = 0 := by
  let L := t-a+t^2-3*t*a^2-4*t*a+a^4+3*a^3+a^2
  let K := 2-2*y^2+t*(-2*t*a-t+a^3+2*a^2-a)
  let Q : R[X] := X^3-C a*X^2+C (a^2+a-t-2)*X+C (-a^3-2*a^2+a+2*a*t+t)
  have hid : F-2*(C y)^2 = (X^2+lin (1+a) t)*Q + lin L K := by
    dsimp [F, lin, Q, L, K]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, map_zero]
    ring
  have hd : X^2+lin (1+a) t ∣ lin L K := by
    rw [hid] at hg
    obtain ⟨D,hD⟩ := hg
    refine ⟨D-Q,?_⟩
    linear_combination hD
  have hz : lin L K = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt hd
    have hdg : (X^2+lin (1+a) t).natDegree = 2 := by unfold lin; compute_degree!
    rw [hdg]
    unfold lin
    compute_degree!
  have hL := congrArg (fun p : R[X] => p.coeff 1) hz
  have hK := congrArg (fun p : R[X] => p.coeff 0) hz
  have hL' : L = 0 := by
    simpa only [lin,coeff_add,coeff_C_mul_X,coeff_C,coeff_zero,
      ite_true,ite_false,Nat.one_ne_zero,add_zero] using hL
  have hK' : K = 0 := by
    simpa only [lin,coeff_add,coeff_C_mul_X,coeff_C,coeff_zero,
      ite_true,ite_false,Nat.zero_ne_one,zero_add] using hK
  exact ⟨hL',hK'⟩

set_option maxHeartbeats 800000 in
lemma unit_of_even {x : R} (h : (2:R) ∣ x) : IsUnit (1+x) := by
  apply unit_iff.mpr
  rw [map_add, map_one, bit_zero.mpr h, add_zero]
  exact one_ne_zero

set_option maxHeartbeats 800000 in
lemma unit_cancel_dvd {a b u : R} (hu : IsUnit u) (h : a ∣ b*u) : a ∣ b := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨w, hw⟩ := h
  refine ⟨w*v,?_⟩
  calc
    b = (b*u)*v := by rw [mul_assoc,hv,mul_one]
    _ = a*(w*v) := by rw [hw]; ring

set_option maxHeartbeats 800000 in
lemma parameters {a t y : R} (ha : 8 ∣ a) (ht : 8 ∣ t)
    (hy : 4 ∣ y-1) (hne : y^2 ≠ 1)
    (hg : X^2+lin (1+a) t ∣ F - 2*(C y)^2) :
    ∃ d p j v : R, a = 8*d ∧ IsUnit j ∧ a ≠ 0 ∧ t ≠ 0 ∧ t-a ≠ 0 ∧
      t*(2*p) = 1-y ∧ t-a = 2*a^2*j*v ∧ 2*v = 1+y+(t-a)*(2*p) := by
  obtain ⟨hL,hK⟩ := equations hg
  have ht0 : t ≠ 0 := by
    intro h
    apply hne
    rw [h] at hK
    nlinarith [hK]
  have he0 : t-a ≠ 0 := by
    intro h
    have hz : (X^2+lin (1+a) t : R[X]).eval (-1) = 0 := by
      simp [lin]
      linear_combination h
    have hh := eval_eq_zero_of_dvd_of_eval_eq_zero hg hz
    simp [F] at hh
    apply hne
    nlinarith [hh]
  have ha2 : bit a = 0 := bit_zero.mpr (dvd_trans (show (2:R) ∣ 8 from ⟨4,by ring⟩) ha)
  have ht2 : bit t = 0 := bit_zero.mpr (dvd_trans (show (2:R) ∣ 8 from ⟨4,by ring⟩) ht)
  have hU : IsUnit (1+t-3*a^2-4*a) := by
    apply unit_iff.mpr
    norm_num [map_add, map_sub, map_mul, map_pow, ha2, ht2]
  have hUV : t*(1+t-3*a^2-4*a) = a*(1-a-3*a^2-a^3) := by
    linear_combination hL
  have hat : a ∣ t := unit_cancel_dvd hU ⟨1-a-3*a^2-a^3, hUV⟩
  obtain ⟨b,htb⟩ := hat
  have ha0 : a ≠ 0 := by intro h; apply ht0; simp [htb,h]
  have hb : b*(1+t-3*a^2-4*a) = 1-a-3*a^2-a^3 := by
    apply mul_left_cancel₀ ha0
    linear_combination hUV - (1+t-3*a^2-4*a)*(htb)
  have ha8 : res 3 a = 0 := res_zero.mpr (by simpa only [show (2:R)^3 = 8 by norm_num] using ha)
  have ht8 : res 3 t = 0 := res_zero.mpr (by simpa only [show (2:R)^3 = 8 by norm_num] using ht)
  have hb8 : res 3 b = 1 := by
    have hh := congrArg (res 3) hb
    norm_num [map_add, map_sub, map_mul, map_pow, ha8, ht8] at hh
    exact hh
  have hbc8 : (8:R) ∣ b-1 := by
    have hh : res 3 (b-1) = 0 := by simp [map_sub, hb8]
    simpa only [show (2:R)^3 = 8 by norm_num] using res_zero.mp hh
  obtain ⟨c,hc⟩ := hbc8
  have hbc : b = 1+8*c := by linear_combination hc
  obtain ⟨d,had⟩ := ha
  obtain ⟨f,hyf⟩ := hy
  have hyf' : y = 1+4*f := by linear_combination hyf
  let w : R := 1+8*c-32*c^2+12*a*c-32*d^2
  have hw : IsUnit w := by
    have hw' : w = 1+2*(4*c-16*c^2+6*a*c-16*d^2) := by
      dsimp [w]
      ring
    rw [hw']
    exact unit_of_even (dvd_mul_right _ _)
  have hbrel : b-1+a*(b^2-4*b+1)+a^2*(-3*b+3)+a^3 = 0 := by
    apply mul_left_cancel₀ ha0
    rw [htb] at hL
    linear_combination hL
  have he : t-a = 2*a^2*w := by
    rw [htb]
    dsimp [w]
    rw [hbc, had] at hbrel ⊢
    linear_combination (8*d)*hbrel
  let qd : R := -64*d^3-16*d^2+d+2*d*t
  obtain ⟨td,htt⟩ := ht
  have hq0 : -a^3-2*a^2+a+2*a*t+t = 8*(qd+td) := by
    dsimp [qd]
    rw [had, htt]
    ring
  have hsmall : (1+2*f)*(1-y) = 2*t*(qd+td) := by
    have hh : 4*((1+2*f)*(1-y)-2*t*(qd+td)) = 0 := by
      linear_combination hK + t*hq0 - 2*(1-y)*hyf'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num))
  have hfunit : IsUnit (1+2*f) := unit_of_even (dvd_mul_right _ _)
  have htp : 2*t ∣ 1-y := unit_cancel_dvd hfunit (by
    refine ⟨qd+td, ?_⟩
    linear_combination hsmall)
  obtain ⟨p,hp⟩ := htp
  have htp' : t*(2*p) = 1-y := by linear_combination -hp
  let v : R := 1+2*f+(t-a)*p
  have hv : IsUnit v := by
    have hv' : v = 1+2*(f+a^2*w*p) := by
      dsimp [v]
      rw [he]
      ring
    rw [hv']
    exact unit_of_even (dvd_mul_right _ _)
  obtain ⟨vi,hvi⟩ := hv.exists_right_inv
  let j := w*vi
  have hj : IsUnit j := hw.mul (IsUnit.of_mul_eq_one_right v hvi)
  refine ⟨d,p,j,v,had,hj,ha0,ht0,he0,htp',?_,?_⟩
  · dsimp [j]
    calc t-a = 2*a^2*w := he
         _ = 2*a^2*(w*vi)*v := by rw [show 2*a^2*(w*vi)*v = 2*a^2*w*(v*vi) by ring, hvi, mul_one]
  · dsimp [v]
    linear_combination -hyf'

set_option maxHeartbeats 800000 in
lemma quotient_identity {a t y : R}
    (hg : X^2+lin (1+a) t ∣ F-2*(C y)^2) :
    F = (X^2+lin (1+a) t) *
      (X^3-C a*X^2+C (a^2+a-t-2)*X+C (-a^3-2*a^2+a+2*a*t+t)) +
      2*(C y)^2 := by
  obtain ⟨hL,hK⟩ := equations hg
  have hLC := congrArg (C : R →+* R[X]) hL
  have hKC := congrArg (C : R →+* R[X]) hK
  simp only [map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_zero,map_one] at hLC hKC
  dsimp [F,lin]
  simp only [map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_zero,map_one]
  linear_combination X*hLC+hKC

set_option maxHeartbeats 800000 in
lemma transport {a t y k z q : R} (ht0 : t ≠ 0) (he0 : t-a ≠ 0)
    (hkk : 2*q = k^2) (hz : t*z = k*(1-y))
    (he : k*(1+y)+(t-a)*z = t-a)
    (hg : X^2+lin (1+a) t ∣ F-2*(C y)^2) :
    X^2+lin (a-q+2*z) (t-a+2*a*z+z^2+(1+a)*q) ∣
      (C k*C y+(X^2+lin (1+a) t)*(X+C z))^2-C q*F := by
  let g : R[X] := X^2+lin (1+a) t
  let Q : R[X] := X^3-C a*X^2+C (a^2+a-t-2)*X+C (-a^3-2*a^2+a+2*a*t+t)
  let Y : R[X] := C k*C y+g*(X+C z)
  let H : R[X] := X^2+lin (a-q+2*z) (t-a+2*a*z+z^2+(1+a)*q)
  let S : R[X] := g*(X+C z)^2+2*C (k*y)*(X+C z)-C q*Q
  have hF : F = g*Q+2*(C y)^2 := quotient_identity hg
  have hkkC : 2*C q = (C k)^2 := by
    simpa only [map_mul,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) hkk
  have hYS : Y^2-C q*F = g*S := by
    rw [hF]
    dsimp [Y,S]
    rw [map_mul]
    linear_combination -(C y)^2*hkkC
  have hY0 : Y.eval 0 = k := by
    dsimp [Y,g]
    simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X,lin]
    simp only [eval_add,eval_mul,eval_C,eval_X,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
    linear_combination hz
  have hYm : Y.eval (-1) = -k := by
    dsimp [Y,g,lin]
    simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X]
    linear_combination he
  have hS0 : S.eval 0 = 0 := by
    have hh := congrArg (fun p : R[X] => p.eval 0) hYS
    simp only [eval_sub,eval_pow,eval_mul,eval_C,hY0] at hh
    norm_num [F,g,lin] at hh
    apply (mul_eq_zero.mp (show t*S.eval 0 = 0 by linear_combination -hh-hkk)).resolve_left ht0
  have hSm : S.eval (-1) = 0 := by
    have hh := congrArg (fun p : R[X] => p.eval (-1)) hYS
    simp only [eval_sub,eval_pow,eval_mul,eval_C,hYm] at hh
    norm_num [F,g,lin] at hh
    apply (mul_eq_zero.mp (show (t-a)*S.eval (-1) = 0 by linear_combination -hh-hkk)).resolve_left he0
  have hSH : S = X*(X+1)*H+lin (S.eval 0-S.eval (-1)) (S.eval 0) := by
    dsimp [S,g,H,Q,lin]
    simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat,eval_zero,eval_one,eval_neg,
      map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_zero,map_one]
    ring
  rw [hS0,hSm] at hSH
  simp only [sub_self,lin,map_zero,mul_zero,zero_mul,add_zero] at hSH
  change H ∣ Y^2-C q*F
  refine ⟨g*X*(X+1),?_⟩
  rw [hYS,hSH]
  ring

set_option maxHeartbeats 800000 in
lemma descend {H Y V : R[X]} {k q : R} (hH : H.Monic) (hk : k ≠ 0)
    (hkk : 2*q=k^2) (hd : H ∣ Y^2-C q*F)
    (hYV : Y = H*(X+1)+C k*V) : H ∣ F-2*V^2 := by
  have hkkC : 2*C q = (C k)^2 := by
    simpa only [map_mul,map_ofNat,map_pow] using congrArg (C : R →+* R[X]) hkk
  have he : C (k^2)*(F-2*V^2) =
      H*(2*(X+1)*(Y+C k*V))-2*(Y^2-C q*F) := by
    rw [map_pow]
    linear_combination 2*(Y+C k*V)*hYV-F*hkkC
  have hd2 : H ∣ C (k^2)*(F-2*V^2) := by
    rw [he]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd 2)
  apply (modByMonic_eq_zero_iff_dvd hH).mp
  have hh := (modByMonic_eq_zero_iff_dvd hH).mpr hd2
  rw [← smul_eq_C_mul,smul_modByMonic,smul_eq_C_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by simp [hk])

set_option maxHeartbeats 800000 in
theorem move {a t y : R} (ha : 8 ∣ a) (ht : 8 ∣ t) (hy : 4 ∣ y-1)
    (hne : y^2 ≠ 1) (hg : X^2+lin (1+a) t ∣ F-2*(C y)^2) :
    ∃ r s : R, Pt r s ∧ r ≠ 0 ∧ 2*r ∣ s := by
  obtain ⟨d,p,j,v,had,hj,ha0,ht0,he0,htz,he,hden⟩ := parameters ha ht hy hne hg
  let k : R := a^2*j
  let z0 : R := 2*p
  let z : R := k*z0
  let qk : R := 32*d^2*j
  let q : R := k*qk
  let A : R := a-q+2*z
  let B : R := t-a+2*a*z+z^2+(1+a)*q
  let bh : R := v+2*a*p+2*k*p^2+(1+a)*16*d^2*j
  let U : R := 1-a*j*qk+4*a*j*p
  let r : R := d*U
  let s : R := 16*d^2*j*bh
  let H : R[X] := X^2+lin A B
  let Y : R[X] := C k*C y+(X^2+lin (1+a) t)*(X+C z)
  let V : R[X] := C (qk-z0)*X^2+
    C (-(1+a)*z0-k*z0^2-a*qk)*X+C (1-2*bh)
  have hek : t-a = 2*k*v := by dsimp [k]; linear_combination he
  have hk : k ≠ 0 := mul_ne_zero (pow_ne_zero _ ha0) hj.ne_zero
  have hkk : 2*q = k^2 := by
    dsimp [q,qk,k]
    rw [had]
    ring
  have hz : t*z = k*(1-y) := by
    dsimp [z,z0]
    linear_combination k*htz
  have hem : k*(1+y)+(t-a)*z = t-a := by
    dsimp [z,z0]
    linear_combination -k*hden-hek
  have hB : B = 2*k*bh := by
    dsimp [B,z,z0,q,qk,bh]
    linear_combination hek
  have hYV : Y = H*(X+1)+C k*V := by
    have htzC := congrArg (C : R →+* R[X]) htz
    have hBC := congrArg (C : R →+* R[X]) hB
    dsimp [B,z,z0,q] at hBC
    dsimp [Y,H,V,A,B,z,z0,q]
    simp only [lin,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_zero,map_one] at htzC hBC ⊢
    linear_combination (C k)*htzC-hBC
  have hH : H.Monic := by dsimp [H,lin]; monicity!
  have hd : H ∣ Y^2-C q*F := transport ht0 he0 hkk hz hem hg
  have hdf : H ∣ F-2*V^2 := descend hH hk hkk hd hYV
  have ha2 : bit a = 0 := bit_zero.mpr (dvd_trans (show (2:R) ∣ 8 from ⟨4,by ring⟩) ha)
  have hU : IsUnit U := by
    apply unit_iff.mpr
    dsimp [U]
    norm_num [map_add,map_sub,map_mul,ha2]
  have hd0 : d ≠ 0 := by intro hh; apply ha0; simp [had,hh]
  have hr : r ≠ 0 := mul_ne_zero hd0 hU.ne_zero
  have hAr : A = 8*r := by
    dsimp [A,q,z,z0,k,r,U]
    rw [had]
    ring
  have hBs : B = 8*s := by
    rw [hB]
    dsimp [k,s]
    rw [had]
    ring
  refine ⟨r,s,?_,hr,?_⟩
  · unfold Pt Good
    refine ⟨V,?_⟩
    change X^2+lin (8*r) (8*s) ∣ F-2*V^2
    rw [← hAr,← hBs]
    exact hdf
  · obtain ⟨ui,hui⟩ := hU.exists_right_inv
    refine ⟨8*d*j*bh*ui,?_⟩
    dsimp [s,r]
    calc 16*d^2*j*bh = (16*d^2*j*bh)*(U*ui) := by rw [hui,mul_one]
         _ = 2*(d*U)*(8*d*j*bh*ui) := by ring

end CuboidMove
end

section
open Polynomial CuboidLocal CuboidPoint CuboidStep
namespace CuboidBranch

theorem quad (hs : Closed Pt) (v w : ℚ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hc : v^2+w^2=1) (u t : ℚ) (ha : CuboidReduction.A u t = 0) :
    CuboidReduction.B u t + 2*w^2 ≠ 0 := by
  intro hb
  obtain ⟨y,U,T,hy,hU,hT,hy4,hh⟩ := CuboidCases.classify v w u t hv hw hc ha hb
  have hn : y^2 ≠ 1 := by
    intro he
    have hr := congrArg rat he
    rw [map_pow,map_one,hy] at hr
    exact hw (sq_eq_zero_iff.mp (by linear_combination hc - hr))
  have hA : A U T = 0 := by
    apply rat_inj
    unfold A
    simp only [map_add,map_pow,map_mul,map_sub,map_ofNat,map_zero,hU,hT]
    exact ha
  have hB : B U T+2-2*y^2 = 0 := by
    apply rat_inj
    unfold B
    simp only [map_add,map_pow,map_mul,map_sub,map_ofNat,map_neg,map_zero,hU,hT,hy]
    unfold CuboidReduction.B at hb
    linear_combination hb - 2*hc
  rcases hh with ⟨⟨r,hr⟩,⟨s,ht⟩⟩ | ⟨⟨r,hr⟩,⟨s,ht⟩⟩ | ⟨hu,ht⟩
  · rw [hr,ht] at hA hB
    exact hn (near_zero hs hA hB)
  · rw [hr,eq_sub_of_add_eq ht] at hA hB
    exact hn (near_minus_two hs hA hB hy4)
  · have hg : X^2+lin (1+(U-1)) T ∣ F-2*(C y)^2 := by
      rw [show (1:R)+(U-1)=U by ring]
      exact ⟨Q _ _,factor hA hB⟩
    obtain ⟨r,s,hp,hr,hd⟩ := CuboidMove.move hu ht hy4 hn hg
    exact hr (vertical hs hp hd)

end CuboidBranch

open CuboidQuartic CuboidCRT

theorem OMA.solution : type_of% @EulerBrick.cuboidTwo := by
  have even : CuboidShift.EvenVal := @CuboidParity.even_val
  have sq : CuboidShift.RationalSquare := CuboidRat.at_one
  have test : CuboidClasses.ModTest := CuboidResidue.representative_not_square_mod_four
  have cl : Closed Pt := CuboidClosed.closed CuboidMatrix.solve (@CuboidJ.exists_j)
    regular (@CuboidGlobal.root even sq test (CuboidExtract.extract θ θ_equation min_deg span4))
    (fun h => (CuboidShift.rational even sq h).1)
  exact CuboidReduction.reduction
    (CuboidLinear.lin CuboidTriangle.no_square_progression) (CuboidBranch.quad cl)
end
