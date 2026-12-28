import OMAStatements.S_mo_325127

/-!
格点等腰三角形的幂次上界。思路取自 Samuel Korsky,
*A Power Saving for Isosceles-Free Grids*, Hexagon 2612.01615v1,
https://hexagonmath.org/pdf/2612.01615v1 。

对 x - az、x + az、x + bJz 三点计数，其中 J 是逆时针直角旋转。
这里把 a 和 b 的取值尺度分开，用有限区间的差取样。这样在顶点频率靠近
小分母有理点时，可以将底边两端的实频率分别处理，获得半正定核。
只需对 N = k^2500 证明上界，便能否定题目中关于所有充分大 N 的断言。
-/

open Finset ComplexConjugate
open scoped BigOperators
noncomputable section
namespace Grid325127

abbrev G (m : ℕ) := ZMod m × ZMod m
variable {m : ℕ} [NeZero m]

-- 有限环面上的字符。Fourier 系数用平均归一化，反演用求和。
def chi (t x : G m) : ℂ := ZMod.stdAddChar (t.1 * x.1 + t.2 * x.2)

@[simp] lemma chi0 (x : G m) : chi 0 x = 1 := by simp [chi]

lemma chi_symm (t x : G m) : chi t x = chi x t := by simp [chi, mul_comm]

lemma chi_add (t u x : G m) : chi (t + u) x = chi t x * chi u x := by
  unfold chi
  simp only [Prod.fst_add, Prod.snd_add, add_mul, add_add_add_comm (t.1 * x.1) (u.1 * x.1)]
  rw [AddChar.map_add_eq_mul]

lemma chi_shift (t x y : G m) : chi t (x + y) = chi t x * chi t y := by
  rw [chi_symm, chi_add, chi_symm x, chi_symm y]

@[simp] lemma chi_norm (t x : G m) : ‖chi t x‖ = 1 :=
  AddChar.norm_apply _ _

lemma chi_neg (t x : G m) : chi (-t) x = conj (chi t x) := by
  simp only [chi, Prod.fst_neg, Prod.snd_neg, neg_mul, ← neg_add, AddChar.map_neg_eq_inv,
    AddChar.inv_apply_eq_conj]

lemma chi_sub (t u x : G m) : chi (t - u) x = chi t x * conj (chi u x) := by
  rw [sub_eq_add_neg, chi_add, chi_neg]

lemma orth (t : G m) : (𝔼 x, chi t x) = if t = 0 then 1 else 0 := by
  by_cases h : t = 0
  · simp [h]
  have hz : ∃ y, chi t y ≠ 1 := by
    by_contra! hn
    apply h
    ext
    · apply ZMod.injective_stdAddChar; simpa [chi] using hn (1,0)
    · apply ZMod.injective_stdAddChar; simpa [chi] using hn (0,1)
  obtain ⟨y,hy⟩ := hz
  have e : chi t y * (𝔼 x, chi t x) = 1 * (𝔼 x, chi t x) := by
    rw [mul_expect, one_mul]
    simp_rw [← chi_shift]
    exact Fintype.expect_equiv (Equiv.addLeft y) _ _ (fun _ => rfl)
  rw [if_neg h]
  exact (mul_eq_mul_right_iff.mp e).resolve_left hy

lemma ce {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    conj (𝔼 i ∈ s, f i) = 𝔼 i ∈ s, conj (f i) := by
  simp [expect_eq_sum_div_card]

lemma nexp {ι : Type} {s : Finset ι} {f : ι → ℂ} :
    ‖𝔼 i ∈ s, f i‖ ≤ 𝔼 i ∈ s, ‖f i‖ := by
  simp only [expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

def cf (f : G m → ℝ) (t : G m) : ℂ := 𝔼 x, (f x : ℂ) * conj (chi t x)
def syn (c : G m → ℂ) (x : G m) := ∑ t, c t * chi t x

lemma invf (f : G m → ℝ) (x : G m) : syn (cf f) x = f x := by
  unfold syn cf
  simp_rw [expect_mul, ← expect_sum_comm]
  have aux (y : G m) :
      (∑ t, (f y : ℂ) * conj (chi t y) * chi t x) =
        (f y : ℂ) * (if y = x then (Fintype.card (G m) : ℂ) else 0) := by
    have ht := orth (x-y)
    rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card (G m) : ℂ) ≠ 0)] at ht
    simp only [sub_eq_zero, eq_comm (a := x)] at ht
    simp_rw [mul_assoc, mul_comm (conj _), ← chi_sub_right, ← mul_sum, ht]
    split <;> simp
  simp_rw [aux]
  rw [Fintype.expect_eq_sum_div_card]
  simp [mul_ite, NeZero.ne m]
  where
    chi_sub_right (x y t : G m) : chi (x-y) t = chi t x * conj (chi t y) := by
      rw [chi_sub, chi_symm x, chi_symm y]

lemma nc (z : ℂ) : conj z * z = (↑(‖z‖ ^ 2) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma unit_orth (t u : G m) : (𝔼 x, conj (chi t x) * chi u x) = if t = u then 1 else 0 := by
  simp_rw [mul_comm (conj _), ← chi_sub, orth, sub_eq_zero, eq_comm (a := u)]

lemma parse (c : G m → ℂ) : (𝔼 x, ‖syn c x‖ ^ 2) = ∑ t, ‖c t‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_expect, Complex.ofReal_sum, ← nc, syn, map_sum, map_mul,
    sum_mul, mul_sum, expect_sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have h (u : G m) (x : G m) :
      conj (c t) * conj (chi t x) * (c u * chi u x) =
      conj (c t) * c u * (conj (chi t x) * chi u x) := by ring
  simp_rw [h, ← mul_expect, unit_orth]
  simp [mul_ite]

def Bdd (f : G m → ℝ) := ∀ x, 0 ≤ f x ∧ f x ≤ 1

lemma energy {f : G m → ℝ} (hf : Bdd f) : ∑ t, ‖cf f t‖ ^ 2 ≤ 1 := by
  rw [← parse]
  apply expect_le univ_nonempty
  intro x _
  rw [invf, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  nlinarith [(hf x).1, (hf x).2]

-- 把三点计数写成二次型。删除零频所在的行列后，剩余部分仍然非负。
def quad {ι : Type} [Fintype ι] (W : ι → ι → ℂ) (v : ι → ℂ) :=
  (∑ t, ∑ u, conj (v t) * v u * W t u).re

def Pos {ι : Type} [Fintype ι] (W : ι → ι → ℂ) := ∀ v, 0 ≤ quad W v

def form (f : G m → ℝ) (W : G m → G m → ℂ) :=
  (∑ t, ∑ u, conj (cf f t) * cf f u * cf f (t-u) * W t u).re

lemma form_eq (f : G m → ℝ) (W : G m → G m → ℂ) :
    form f W = 𝔼 x, f x * quad W (fun t => cf f t * chi t x) := by
  unfold form quad
  simp_rw [← Complex.re_ofReal_mul, ← Complex.re_expect, mul_sum, expect_sum_comm]
  congr 1
  refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
  rw [show cf f (t-u) = 𝔼 x, (f x : ℂ) * conj (chi (t-u) x) from rfl, mul_expect, expect_mul]
  refine expect_congr rfl fun x _ => ?_
  simp only [chi_sub, map_mul, starRingEnd_self_apply]
  ring

lemma form_pos {f : G m → ℝ} (hf : Bdd f) {W : G m → G m → ℂ} (hW : Pos W) :
    0 ≤ form f W := by
  rw [form_eq]
  exact expect_nonneg fun x _ => mul_nonneg (hf x).1 (hW _)

lemma form_bound {f : G m → ℝ} (hf : Bdd f) {W : G m → G m → ℂ} (hW : Pos W) :
    form f W ≤ ∑ t, ‖cf f t‖ ^ 2 * (W t t).re := by
  rw [form_eq]
  refine (expect_le_expect (g := fun x => quad W (fun t => cf f t * chi t x))
    (fun x _ => mul_le_of_le_one_left (hW _) (hf x).2)).trans_eq ?_
  unfold quad
  rw [← Complex.re_expect]
  simp only [expect_sum_comm, map_mul]
  have eqn (t u x : G m) :
      conj (cf f t) * conj (chi t x) * (cf f u * chi u x) * W t u =
      conj (cf f t) * cf f u * W t u * (conj (chi t x) * chi u x) := by ring
  simp_rw [eqn, ← mul_expect, unit_orth]
  simp [mul_ite, nc, Complex.re_sum, -Complex.ofReal_pow]

lemma Pos.mask {ι : Type} [Fintype ι] {W : ι → ι → ℂ} (h : Pos W)
    (P : ι → Prop) [DecidablePred P] :
    Pos (fun t u => if P t ∧ P u then W t u else 0) := by
  intro v
  convert h (fun t => if P t then v t else 0) using 1
  unfold quad
  congr 1
  refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
  by_cases ht : P t <;> by_cases hu : P u <;> simp [ht,hu]

lemma cf_neg (f : G m → ℝ) (t : G m) : cf f (-t) = conj (cf f t) := by
  simp [cf, ce, chi_neg]

lemma cf_zero (f : G m → ℝ) : cf f 0 = ↑(𝔼 x, f x) := by
  simp [cf, Complex.ofReal_expect]

lemma form_lower {f : G m → ℝ} (hf : Bdd f) {W : G m → G m → ℂ} (hW : Pos W)
    (h00 : W 0 0 = 1) (h0 : ∀ t, 0 ≤ (W 0 t).re ∧ 0 ≤ (W t 0).re) :
    (𝔼 x, f x) ^ 3 ≤ form f W := by
  have h := form_pos hf (hW.mask (fun t => t ≠ 0))
  refine (le_add_of_nonneg_left h).trans ?_
  have hp : 0 ≤ 𝔼 x, f x := expect_nonneg fun x _ => (hf x).1
  unfold form
  rw [show (𝔼 x, f x) ^ 3 = ∑ t : G m, ∑ u : G m,
      if t = 0 ∧ u = 0 then (𝔼 x, f x) ^ 3 else 0 by simp [ite_and]]
  simp only [Complex.re_sum, ← sum_add_distrib]
  refine sum_le_sum fun t _ => sum_le_sum fun u _ => ?_
  by_cases ht : t = 0
  · subst t
    by_cases hu : u = 0
    · subst u
      simp [cf_zero, h00, pow_succ]
    simp only [hu, ne_eq, not_true_eq_false, false_and, and_false, if_false, zero_sub,
      cf_neg, cf_zero, Complex.conj_ofReal, mul_zero, Complex.zero_re, add_zero]
    rw [mul_assoc _ (cf f u), Complex.mul_conj, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    exact mul_nonneg (mul_nonneg hp (Complex.normSq_nonneg _)) (h0 u).1
  by_cases hu : u = 0
  · subst u
    simp only [ht, ne_eq, not_true_eq_false, and_false, false_and, if_false, sub_zero,
      cf_zero, mul_zero, Complex.zero_re, add_zero]
    rw [mul_comm _ (↑(𝔼 x, f x) : ℂ), mul_assoc _ (conj _), nc,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    exact mul_nonneg (mul_nonneg hp (sq_nonneg _)) (h0 t).2
  simp [ht,hu]

open Filter

-- 对固定正整数 k，约数个数的 k 次幂至多是原数的常数倍。
lemma div_bound (k : ℕ) (hk : k ≠ 0) : ∃ C : ℕ, ∀ n : ℕ, n.divisors.card ^ k ≤ C * n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  let B := (N+1)^k
  have hb : 0 < B := by unfold B; positivity
  have hp (p : ℕ) (h : Nat.Prime p) (n : ℕ) :
      (n+1)^k ≤ (if p < 2^k then B else 1) * p^n := by
    split
    · by_cases hn : n+1 < N
      · exact (Nat.pow_le_pow_left (by omega : n+1 ≤ N+1) k).trans
          (Nat.le_mul_of_pos_right _ (pow_pos h.pos _))
      have H := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^(n+1))).1 (hN (n+1) (by omega))
      rw [pow_succ] at H
      have H' : (n+1)^k ≤ 2^n := by
        have : ((↑(n+1 : ℕ) : ℝ))^k ≤ 2^n := by linarith
        exact_mod_cast this
      exact H'.trans ((Nat.pow_le_pow_left h.two_le _).trans (Nat.le_mul_of_pos_left _ hb))
    · next hn =>
      rw [one_mul]
      have l := Nat.lt_two_pow_self (n := n)
      exact (Nat.pow_le_pow_left (show n+1 ≤ 2^n by omega) k).trans
        (by rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left (le_of_not_gt hn) _)
  refine ⟨B ^ (2^k), fun n => ?_⟩
  let D (n : ℕ) := n.primeFactors ∩ range (2^k)
  refine le_trans (b := B ^ (D n).card * n) ?_
    (Nat.mul_le_mul_right n (Nat.pow_le_pow_right hb
      ((card_le_card inter_subset_right).trans_eq (card_range _))))
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [hk]
  | one => simp [D]
  | prime_pow p n h hn =>
    rw [Nat.divisors_prime_pow h, card_map, card_range]
    simpa [D, Nat.primeFactors_pow _ hn.ne', h.primeFactors, singleton_inter,
      mem_range, apply_ite Finset.card, ite_pow, apply_ite (B ^ ·)] using hp p h n
  | coprime a b _ _ hab ha hb =>
    have hd : D (a*b) = D a ∪ D b := by
      unfold D
      rw [hab.primeFactors_mul, union_inter_distrib_right]
    rw [hab.card_divisors_mul, mul_pow, hd,
      card_union_of_disjoint (hab.disjoint_primeFactors.mono inter_subset_left
        inter_subset_left), pow_add, mul_mul_mul_comm]
    exact Nat.mul_le_mul ha hb

lemma Pos.label {ι β : Type} [Fintype ι] {W : ι → ι → ℂ} (h : Pos W)
    (l : ι → β) [DecidableEq β] :
    Pos (fun t u => if l t = l u then W t u else 0) := by
  intro v
  have aux : ∑ b ∈ univ.image l, quad
      (fun t u => if l t = b ∧ l u = b then W t u else 0) v =
      quad (fun t u => if l t = l u then W t u else 0) v := by
    unfold quad
    rw [← Complex.re_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    simp [ite_and, mul_ite, eq_comm (a := l u)]
  rw [← aux]
  exact sum_nonneg fun b _ => h.mask (fun t => l t = b) v

lemma Pos.factor {ι : Type} [Fintype ι] {W : ι → ι → ℂ} (h : Pos W) (g : ι → ℂ) :
    Pos (fun t u => conj (g t) * g u * W t u) := by
  intro v
  convert h (fun t => v t * g t) using 1
  unfold quad
  congr 1
  refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
  simp only [map_mul]
  ring

lemma Pos.avg {ι β : Type} [Fintype ι] (s : Finset β) {W : β → ι → ι → ℂ}
    (h : ∀ b ∈ s, Pos (W b)) : Pos (fun t u => 𝔼 b ∈ s, W b t u) := by
  intro v
  unfold quad
  simp_rw [mul_expect, ← expect_sum_comm, Complex.re_expect]
  exact expect_nonneg fun b hb => h b hb v

-- 放大高分母部分，再用二次型的对角和控制截断误差。
def cut (W : G m → G m → ℂ) (P : G m → Prop) [DecidablePred P] (t u : G m) :=
  if P t ∧ P u then W t u else 0

def amp (W : G m → G m → ℂ) (P : G m → Prop) [DecidablePred P] (a : ℝ)
    (t u : G m) : ℂ :=
  conj (if P t then 1 else (a : ℂ)) * (if P u then 1 else (a : ℂ)) * W t u

lemma form_amp (f : G m → ℝ) (W : G m → G m → ℂ) (P : G m → Prop) [DecidablePred P]
    (a : ℝ) :
    form f (amp W P a) = form f (cut W P) +
      a * (form f W - form f (cut W P)) + (a^2-a) * form f (cut W (fun t => ¬ P t)) := by
  unfold form
  simp only [Complex.re_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
  by_cases ht : P t <;> by_cases hu : P u <;>
    simp [amp, cut, ht, hu, Complex.mul_re, Complex.mul_im] <;> ring

lemma cut_error {f : G m → ℝ} (hf : Bdd f) {W : G m → G m → ℂ} (hW : Pos W)
    (P : G m → Prop) [DecidablePred P] (T : ℝ) (ht : 1 ≤ T)
    (hd : ∀ t, (W t t).re ≤ 1) :
    T * |form f W - form f (cut W P)| ≤
      1 + T^2 * ∑ t, if P t then 0 else ‖cf f t‖ ^ 2 * (W t t).re := by
  let E := ∑ t, if P t then 0 else ‖cf f t‖ ^ 2 * (W t t).re
  have hu (a : ℝ) : form f (amp W P a) ≤ 1 + a^2 * E := by
    refine (form_bound hf (hW.factor (fun t => if P t then 1 else (a : ℂ)))).trans ?_
    refine le_trans ?_ (add_le_add_left (energy hf) (a^2 * E))
    unfold E
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    by_cases h : P t
    · simpa [h] using mul_le_of_le_one_right (sq_nonneg ‖cf f t‖) (hd t)
    · simp [h, Complex.mul_re, Complex.mul_im]
      nlinarith [sq_nonneg ‖cf f t‖]
  have h₁ := hu T
  have h₂ := hu (-T)
  rw [form_amp] at h₁
  rw [form_amp, neg_sq] at h₂
  have hx : 0 ≤ form f (cut W P) := form_pos hf (hW.mask P)
  have hy : 0 ≤ form f (cut W (fun t => ¬ P t)) := form_pos hf (hW.mask _)
  rw [← abs_of_nonneg (show 0 ≤ T by linarith), ← abs_mul, abs_le]
  change - (1 + |T|^2 * E) ≤ _ ∧ _ ≤ 1 + |T|^2 * E
  rw [sq_abs]
  constructor
  · linarith [mul_nonneg (show 0 ≤ T^2 - -T by nlinarith) hy]
  · linarith [mul_nonneg (show 0 ≤ T^2 - T by nlinarith) hy]

open ArithmeticFunction

lemma inversion_bound (F H : ℕ → ℝ)
    (h : ∀ n > 0, ∑ i ∈ n.divisors, F i = H n)
    (T B : ℝ) (ht : 0 ≤ T)
    (hu : ∀ n, T * |H n| ≤ B) (n : ℕ) (hn : 0 < n) :
    T * |F n| ≤ n.divisors.card * B := by
  rw [← sum_eq_iff_sum_mul_moebius_eq.mp h n hn, ← Nat.map_div_right_divisors, sum_map]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ht).trans ?_
  rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d _ => ?_
  simp only [abs_mul, ← Int.cast_abs]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast abs_moebius_le_one)) ht) (hu _)

lemma form_sum {ι : Type} (f : G m → ℝ) (s : Finset ι) (W : ι → G m → G m → ℂ) :
    (∑ i ∈ s, form f (W i)) = form f (fun t u => ∑ i ∈ s, W i t u) := by
  unfold form
  rw [← Complex.re_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  simp_rw [mul_sum]

lemma form_diff (f : G m → ℝ) (W V : G m → G m → ℂ) :
    form f W - form f V = form f (fun t u => W t u - V t u) := by
  simp [form, mul_sub, sum_sub_distrib]

lemma form_avg {ι : Type} (f : G m → ℝ) (s : Finset ι) (W : ι → G m → G m → ℂ) :
    (𝔼 i ∈ s, form f (W i)) = form f (fun t u => 𝔼 i ∈ s, W i t u) := by
  unfold form
  simp_rw [← Complex.re_expect, expect_sum_comm, mul_expect]

section
variable {D : Type} [AddCommGroup D] (l : G m → D)

def ord (t u : G m) := addOrderOf (l t - l u)
def trunc (W : G m → G m → ℂ) (Q : ℕ) (t u : G m) :=
  if ord l t u ≤ Q then W t u else 0

lemma ord_dvd (t u : G m) (d : ℕ) :
    ord l t u ∣ d ↔ d • l t = d • l u := by
  rw [ord, addOrderOf_dvd_iff_nsmul_eq_zero, smul_sub, sub_eq_zero]

lemma ord_le (t u : G m) (hp : 0 < addOrderOf (l t)) (hq : 0 < addOrderOf (l u)) :
    ord l t u ≤ addOrderOf (l t) * addOrderOf (l u) := by
  apply Nat.le_of_dvd (Nat.mul_pos hp hq)
  rw [ord_dvd, mul_smul, smul_comm, addOrderOf_nsmul_eq_zero, mul_smul,
      addOrderOf_nsmul_eq_zero, smul_zero, smul_zero]

def tailE (f : G m → ℝ) (l : G m → D) (R j : ℕ) :=
  ∑ t, if R < addOrderOf (l t) ∧ addOrderOf (l t) ∣ 2*j then ‖cf f t‖ ^ 2 else 0

-- 对精确的差分母作 Möbius 反演。每个整除条件都对应一个按标签分块的核。
set_option maxHeartbeats 1000000 in
lemma tail_single {f : G m → ℝ} (hf : Bdd f) (hl : ∀ t, 0 < addOrderOf (l t))
    (W : G m → G m → ℂ) (hW : Pos W)
    (hd : ∀ t, (W t t).re ≤ 1) (hj : ℕ) (hp : 0 < hj)
    (hs : ∀ t u, W t u ≠ 0 → ord l t u ∣ hj ∧ addOrderOf (l t) ∣ 2*hj)
    (R : ℕ) (T : ℝ) (ht : 1 ≤ T) :
    T * |form f W - form f (trunc l W (R*R))| ≤
      (hj.divisors.card : ℝ)^2 * (1 + T^2 * tailE f l R hj) := by
  classical
  let P := fun t => addOrderOf (l t) ≤ R
  let U := fun t u => W t u - cut W P t u
  let F := fun n => form f (fun t u => if ord l t u = n then U t u else 0)
  let H := fun n : ℕ => form f (fun t u => if n • l t = n • l u then U t u else 0)
  have hsum : ∀ n > 0, ∑ d ∈ Nat.divisors n, F d = H n := by
    intro n hn
    unfold F H
    rw [form_sum]
    congr 1
    funext t u
    simp [Nat.mem_divisors, hn.ne', ord_dvd]
  let B := 1 + T^2 * tailE f l R hj
  have hT : 0 ≤ T := by linarith
  have hB : 0 ≤ B := by unfold B tailE; positivity
  have hu (n : ℕ) : T * |H n| ≤ B := by
    let V := fun t u => if n • l t = n • l u then W t u else 0
    have hv : Pos V := hW.label (fun t => n • l t)
    have eq : H n = form f V - form f (cut V P) := by
      rw [form_diff]
      unfold H
      congr 1
      funext t u
      by_cases a : n • l t = n • l u <;> by_cases b : P t ∧ P u <;> simp [U, V, cut, a, b]
    rw [eq]
    refine (cut_error hf hv P T ht (by simpa [V] using hd)).trans ?_
    refine add_le_add_right (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_)
      (sq_nonneg T)) _
    simp only [V, P, if_true]
    by_cases h : addOrderOf (l t) ≤ R
    · simp [h, not_lt_of_ge h]
    by_cases h' : W t t = 0
    · simp [h, h']; split <;> positivity
    simp [h, lt_of_not_ge h, (hs t t h').2, mul_le_of_le_one_right (sq_nonneg _) (hd t)]
  have he : form f W - form f (trunc l W (R*R)) =
      ∑ n ∈ hj.divisors, if R*R < n then F n else 0 := by
    rw [form_diff, ← sum_filter]
    unfold F
    rw [form_sum]
    congr 1
    funext t u
    simp only [sum_ite_eq, mem_filter, Nat.mem_divisors, trunc, U, cut]
    by_cases w : W t u = 0
    · simp [w]
    have h := (hs t u w).1
    by_cases hq : ord l t u ≤ R * R
    · simp [h, hq, not_lt_of_ge hq]
    have hk : ¬ (P t ∧ P u) := fun e => hq
      ((ord_le l t u (hl t) (hl u)).trans (Nat.mul_le_mul e.1 e.2))
    simp [h, hq, lt_of_not_ge hq, hk, hp.ne']
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hT).trans ?_
  rw [mul_sum, sq (hj.divisors.card : ℝ), mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun n hn => ?_
  split
  · exact (inversion_bound F H hsum T B hT hu n (Nat.pos_of_mem_divisors hn)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        (Nat.divisors_subset_of_dvd hp.ne' (Nat.dvd_of_mem_divisors hn)))) hB)
  · rw [abs_zero, mul_zero]
    positivity
end

lemma many_dvd (r J : ℕ) :
    #{i ∈ range J | r ∣ 2*(i+1)} * r ≤ 2 * J := by
  have h : #{i ∈ range J | r ∣ 2*(i+1)} ≤ #{i ∈ range (2*J) | r ∣ i+1} := by
    refine card_le_card_of_injOn (fun i => 2*i+1) ?_ ?_
    · intro i hi
      simp only [mem_coe, mem_filter, mem_range] at hi ⊢
      rw [show 2*i+1+1 = 2*(i+1) by omega]
      exact ⟨by omega,hi.2⟩
    · intro x _ y _ e
      dsimp at e
      omega
  rw [Nat.card_multiples] at h
  exact (Nat.mul_le_mul_right r h).trans (Nat.div_mul_le_self _ _)

lemma tail_avg {f : G m → ℝ} (hf : Bdd f) {D : Type} [AddCommGroup D]
    (l : G m → D) (R J : ℕ) (hj : 0 < J) :
    (R : ℝ) * (𝔼 i ∈ range J, tailE f l R (i+1)) ≤ 2 := by
  unfold tailE
  rw [expect_sum_comm, mul_sum]
  refine le_trans ?_ (show (∑ t, 2 * ‖cf f t‖^2) ≤ 2 by rw [← mul_sum]; linarith [energy hf])
  refine sum_le_sum fun t _ => ?_
  let r := addOrderOf (l t)
  by_cases hr : R < r
  · simp only [show R < addOrderOf (l t) from hr, true_and, expect_eq_sum_div_card,
      card_range, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc]
    rw [div_le_iff₀ (by positivity)]
    have h : (R : ℝ) * #{i ∈ range J | r ∣ 2*(i+1)} ≤ 2 * (J:ℝ) := by
      exact_mod_cast (show R * #{i ∈ range J | r ∣ 2*(i+1)} ≤ 2 * J by
        rw [mul_comm]; exact (Nat.mul_le_mul_left _ hr.le).trans (many_dvd r J))
    convert mul_le_mul_of_nonneg_right h (sq_nonneg ‖cf f t‖) using 1 <;> ring
  · simp [show ¬ R < addOrderOf (l t) from hr]

set_option maxHeartbeats 600000 in
lemma model_lower {f : G m → ℝ} (hf : Bdd f) {D : Type} [AddCommGroup D]
    (l : G m → D) (hl : ∀ t, 0 < addOrderOf (l t))
    (W : ℕ → G m → G m → ℂ) (hW : ∀ j, Pos (W j))
    (hd : ∀ j t, (W j t t).re ≤ 1) (h00 : ∀ j, W j 0 0 = 1)
    (h0 : ∀ j t, 0 ≤ (W j 0 t).re ∧ 0 ≤ (W j t 0).re)
    (hs : ∀ j t u, W j t u ≠ 0 → ord l t u ∣ j ∧ addOrderOf (l t) ∣ 2*j)
    (R J : ℕ) (hj : 0 < J) (T L : ℝ) (ht : 1 ≤ T) (hr : T^2 ≤ (R:ℝ))
    (hL : 0 ≤ L) (hdiv : ∀ j : ℕ, j ≤ J → (j.divisors.card : ℝ)^2 ≤ L) :
    T * ((𝔼 x, f x)^3 - form f (fun t u => 𝔼 i ∈ range J, trunc l (W (i+1)) (R*R) t u)) ≤
      L * 3 := by
  have ht0 : 0 ≤ T := by linarith
  rw [← form_avg f (range J) (fun i => trunc l (W (i+1)) (R*R))]
  have he := tail_avg hf l R J hj
  have hh : (𝔼 i ∈ range J, L * (1 + T^2 * tailE f l R (i+1))) ≤ L * 3 := by
    rw [← mul_expect, expect_add_distrib, expect_const (nonempty_range_iff.mpr hj.ne'),
        ← mul_expect]
    apply mul_le_mul_of_nonneg_left _ hL
    have hnn : 0 ≤ 𝔼 i ∈ range J, tailE f l R (i+1) := by unfold tailE; positivity
    linarith [mul_le_mul_of_nonneg_right hr hnn]
  refine le_trans ?_ hh
  conv_lhs => arg 2; arg 1; rw [← expect_const (nonempty_range_iff.mpr hj.ne') ((𝔼 x, f x)^3)]
  rw [← expect_sub_distrib, mul_expect]
  refine expect_le_expect fun i hi => ?_
  have hh' := tail_single l hf hl (W (i+1)) (hW _) (hd _) (i+1) (by omega) (hs _) R T ht
  refine le_trans (mul_le_mul_of_nonneg_left ((sub_le_sub (form_lower hf (hW (i+1)) (h00 _) (h0 _)) (le_refl (form f (trunc l (W (i+1)) (R*R))))).trans (le_abs_self _)) ht0) ?_
  exact hh'.trans (mul_le_mul_of_nonneg_right (hdiv _ (mem_range.mp hi))
    (by unfold tailE; positivity))

abbrev V := ℝ × ℝ
abbrev Z := ℤ × ℤ
abbrev C1 := AddCircle (1:ℝ)
abbrev Tor := C1 × C1

def cl (x : V) : Tor := (x.1, x.2)
def len (x : V) : ℝ := x.1^2 + x.2^2
def rot (x : V) : V := (-x.2, x.1)

lemma cl_add (x y : V) : cl (x+y) = cl x + cl y := by
  simp [cl]
lemma cl_sub (x y : V) : cl (x-y) = cl x - cl y := by
  simp [cl]
lemma cl_int (x : V) (n : ℤ) : cl (n • x) = n • cl x := by
  simp only [cl, Prod.smul_fst, Prod.smul_snd, AddCircle.coe_zsmul, Prod.smul_mk]
lemma cl_nat (x : V) (n : ℕ) : cl (n • x) = n • cl x := by
  simp only [cl, Prod.smul_fst, Prod.smul_snd, AddCircle.coe_nsmul, Prod.smul_mk]
lemma cl0 (x : V) : cl x = 0 ↔ (∃ n : ℤ, (n:ℝ) = x.1) ∧ (∃ n : ℤ, (n:ℝ) = x.2) := by
  simp only [cl, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
lemma cl_rot (x : V) : cl (rot x) = 0 ↔ cl x = 0 := by
  simp [rot, cl, Prod.ext_iff, and_comm]

-- 对阶为 q 的向量 v，qv 的两个坐标与 q 合起来互素。
lemma primitive (v : V) (q : ℕ) (hq : addOrderOf (cl v) = q) (hp : 0 < q)
    (P Q : ℤ) (hP : (P:ℝ) = q*v.1) (hQ : (Q:ℝ) = q*v.2) :
    ∃ c d e : ℤ, c*P + d*Q + e*q = 1 := by
  let g := Int.gcd P Q
  let h := Int.gcd g q
  have hpos : 0 < h := Int.gcd_pos_of_ne_zero_right _ (by positivity)
  have hd : (h:ℤ) ∣ g := Int.gcd_dvd_left _ _
  obtain ⟨a, ha⟩ := hd.trans (Int.gcd_dvd_left P Q)
  obtain ⟨b, hb⟩ := hd.trans (Int.gcd_dvd_right P Q)
  obtain ⟨k, hk⟩ : h ∣ q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
  have hk0 : k ≠ 0 := by intro e; simp [e] at hk; omega
  have hqk : q ∣ k := by
    rw [← hq, addOrderOf_dvd_iff_nsmul_eq_zero, ← cl_nat, cl0]
    simp only [Prod.smul_fst, Prod.smul_snd]
    simp only [nsmul_eq_mul]
    rw [ha, hk] at hP
    rw [hb, hk] at hQ
    push_cast at hP hQ
    rw [mul_assoc] at hP hQ
    exact ⟨⟨a,mul_left_cancel₀ (by positivity : (h:ℝ) ≠ 0) hP⟩,
      ⟨b,mul_left_cancel₀ (by positivity : (h:ℝ) ≠ 0) hQ⟩⟩
  have h1 : h = 1 := by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hqk
    have : h*k ≤ 1*k := by simpa only [← hk, one_mul]
    exact le_antisymm (Nat.le_of_mul_le_mul_right this (Nat.pos_of_ne_zero hk0)) hpos
  refine ⟨Int.gcdA P Q * Int.gcdA g q, Int.gcdB P Q * Int.gcdA g q, Int.gcdB g q, ?_⟩
  have e : (h:ℤ) = _ := Int.gcd_eq_gcd_ab g q
  rw [h1, Nat.cast_one] at e
  have a' : (g:ℤ) = _ := Int.gcd_eq_gcd_ab P Q
  linear_combination -e - Int.gcdA g q * a'

def dot (x y : V) := x.1*y.1 + x.2*y.2

set_option maxHeartbeats 800000 in
lemma perp_iff (v X : V) (q : ℕ) (hq : addOrderOf (cl v) = q) (hp : 0 < q) :
    (∃ b : ℤ, cl (X - b • rot v) = 0) ↔
    cl (q • X) = 0 ∧ ∃ k : ℤ, (k:ℝ) = q * dot v X := by
  have hz : cl (q • v) = 0 := by rw [cl_nat, ← hq, addOrderOf_nsmul_eq_zero]
  obtain ⟨⟨P,hP⟩,⟨Q,hQ⟩⟩ := (cl0 _).mp hz
  simp only [Prod.smul_fst, Prod.smul_snd] at hP hQ
  simp only [nsmul_eq_mul] at hP hQ
  rw [cl0]
  simp only [Prod.smul_fst, Prod.smul_snd]
  simp only [nsmul_eq_mul]
  constructor
  · rintro ⟨b, h⟩
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := (cl0 _).mp h
    simp only [rot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd] at hi hj
    simp only [zsmul_eq_mul] at hi hj
    refine ⟨⟨⟨q*i-b*Q,?_⟩,⟨q*j+b*P,?_⟩⟩,⟨P*i+Q*j,?_⟩⟩ <;>
      push_cast <;> simp only [hP, hQ, hi, hj, dot] <;> ring
  · rintro ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,⟨k,hk⟩⟩
    obtain ⟨c,d,e,he⟩ := primitive v q hq hp P Q hP hQ
    have eh : (c:ℝ)*P + d*Q + e*q = 1 := by exact_mod_cast he
    rw [hP,hQ] at eh
    refine ⟨c*j-d*i, (cl0 _).mpr ⟨⟨c*k+e*i,?_⟩, ⟨d*k+e*j,?_⟩⟩⟩ <;>
      simp only [rot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd] <;> simp only [zsmul_eq_mul] <;> push_cast <;> rw [hi,hj,hk] <;> unfold dot
    · linear_combination X.1 * eh
    · linear_combination X.2 * eh

-- 前两项限制允许的行列，后两项给出需要相等的标签。
def tag (x y : V) : Tor × Tor × Tor × C1 :=
  (2 • cl x, 2 • cl y, cl x - cl y, ((len x - len y : ℝ) : C1))

def per (x y : V) := addOrderOf (tag x y)

lemma per_dvd (x y : V) (j : ℤ) :
    (per x y : ℤ) ∣ j ↔ (2*j) • cl x = 0 ∧ (2*j) • cl y = 0 ∧ j • cl x = j • cl y ∧
      ∃ k : ℤ, (k:ℝ) = j * (len x - len y) := by
  rw [per, addOrderOf_dvd_iff_zsmul_eq_zero]
  simp only [tag, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero,
    ← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one, two_smul,
    smul_sub, sub_eq_zero, smul_add, two_mul, add_smul]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, mul_sub]

def hit (x y : V) (a b : ℤ) := cl (a • (x+y) - b • rot (x-y)) = 0

lemma hit_ex (x y : V) (q : ℕ) (hq : addOrderOf (cl (x-y)) = q) (hp : 0 < q) (a : ℤ) :
    (∃ b, hit x y a b) ↔ (per x y : ℤ) ∣ (q:ℤ)*a := by
  unfold hit
  rw [perp_iff _ _ q hq hp, per_dvd]
  have h1 : ((q:ℤ)*a) • cl x = ((q:ℤ)*a) • cl y := by
    rw [← sub_eq_zero, ← smul_sub, ← cl_sub, ← addOrderOf_dvd_iff_zsmul_eq_zero, hq]
    exact dvd_mul_right _ _
  have h2 : (q:ℝ) * dot (x-y) (a • (x+y)) = ((↑((q:ℤ)*a) : ℝ)) * (len x - len y) := by
    simp only [dot,len,Prod.smul_fst, Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
      Prod.fst_add,Prod.snd_add]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  have h3 : cl (q • a • (x+y)) = ((q:ℤ)*a) • cl x + ((q:ℤ)*a) • cl y := by
    rw [cl_nat, cl_int, cl_add, ← smul_add, mul_smul, natCast_zsmul]
  rw [h2, h3, mul_smul (2:ℤ), mul_smul (2:ℤ), h1, two_smul]
  tauto

lemma hit_translate (x y : V) (q : ℕ) (hq : addOrderOf (cl (x-y)) = q)
    (a b : ℤ) (h : hit x y a b) (i : ℤ) : hit x y a i ↔ (q:ℤ) ∣ i-b := by
  simp only [hit, cl_sub, sub_eq_zero, cl_int] at h ⊢
  rw [h, eq_comm, ← sub_eq_zero, ← sub_smul, ← cl_int,
    show (i-b) • rot (x-y) = rot ((i-b) • (x-y)) by ext <;> simp [rot] <;> ring, cl_rot,
    cl_int, ← addOrderOf_dvd_iff_zsmul_eq_zero, hq]

lemma q_dvd_per (x y : V) : addOrderOf (cl (x-y)) ∣ per x y := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, cl_sub, smul_sub, sub_eq_zero]
  have e := ((per_dvd x y (per x y)).mp dvd_rfl).2.2.1
  simpa only [natCast_zsmul] using e

-- 平移后的连续区间中，单个剩余类的频率误差至多为区间长度的倒数。
lemma interval_mod (p J : ℕ) (hJ : 0 < J) (a : ℤ) :
    |(𝔼 i ∈ range J, if (p:ℤ) ∣ a + i then (1:ℝ) else 0) - (p:ℝ)⁻¹| ≤ (J:ℝ)⁻¹ := by
  rw [expect_eq_sum_div_card, card_range]
  by_cases h : p = 0
  · subst p
    simp only [Nat.cast_zero, zero_dvd_iff, inv_zero, sub_zero, ← sum_filter, sum_const,
      nsmul_eq_mul, mul_one]
    rw [abs_of_nonneg (by positivity), ← one_div]
    exact div_le_div_of_nonneg_right (by
      norm_cast
      apply card_le_one.mpr
      intro x hx y hy
      simp only [mem_filter] at hx hy
      omega) (by positivity)
  have hp : 0 < (p:ℤ) := by positivity
  have step (x : ℤ) :
      (if (p:ℤ) ∣ x then (p:ℤ) else 0) = 1 + ((x-1)%p - x%p) := by
    have he : (x-1)%(p:ℤ) = (x%p + (-1))%p := by
      rw [Int.emod_add_emod]; ring_nf
    rw [he]
    simp only [Int.dvd_iff_emod_eq_zero]
    have h0 := Int.emod_nonneg x hp.ne'
    have h1 := Int.emod_lt_of_pos x hp
    split
    · next hx =>
      rw [hx, zero_add, ← Int.add_mul_emod_self_left (-1) p 1, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  let g := fun i : ℕ => ((↑((a+(i:ℤ)-1)%(p:ℤ)) : ℝ))
  have eqn (i : ℕ) :
      (p:ℝ) * (if (p:ℤ) ∣ a + i then (1:ℝ) else 0) = 1 + (g i - g (i+1)) := by
    unfold g
    rw [show a + ((↑(i+1:ℕ)):ℤ) - 1 = a+i by omega, mul_ite, mul_one, mul_zero]
    exact_mod_cast step (a+i)
  have hb (i) : 0 ≤ g i ∧ g i ≤ p := by
    unfold g
    exact_mod_cast And.intro (Int.emod_nonneg (a+i-1) hp.ne') (Int.emod_lt_of_pos (a+i-1) hp).le
  have hs := sum_congr (s₁ := range J) rfl (fun i _ => eqn i)
  rw [← mul_sum, sum_add_distrib, sum_range_sub', sum_const, card_range, nsmul_eq_mul, mul_one] at hs
  rw [abs_le]
  constructor <;> field_simp <;> linarith [(hb 0).1,(hb 0).2,(hb J).1,(hb J).2]

open scoped Classical in
lemma hit_avg (x y : V) (q : ℕ) (hq : addOrderOf (cl (x-y)) = q) (hp : 0 < q)
    (J : ℕ) (hJ : 0 < J) (a b : ℤ) :
    |(𝔼 i ∈ range J, 𝔼 k ∈ range J, if hit x y (a+i) (b+k) then (1:ℝ) else 0)
      - (per x y : ℝ)⁻¹| ≤ (J:ℝ)⁻¹ + (J:ℝ)⁻¹ := by
  obtain ⟨d,hd⟩ : q ∣ per x y := hq ▸ q_dvd_per x y
  let g := fun i : ℕ => (if (d:ℤ) ∣ a + i then (1:ℝ) else 0) * (q:ℝ)⁻¹
  refine (abs_sub_le _ (𝔼 i ∈ range J, g i) _).trans (add_le_add ?_ ?_)
  · rw [← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le (nonempty_range_iff.mpr hJ.ne') fun i _ => ?_)
    have e : (∃ c, hit x y (a+i) c) ↔ (d:ℤ) ∣ a+i := by
      rw [hit_ex _ _ q hq hp, hd, Nat.cast_mul, mul_dvd_mul_iff_left (by positivity : (q:ℤ) ≠ 0)]
    by_cases h : (d:ℤ) ∣ a+i
    · obtain ⟨c,hc⟩ := e.mpr h
      have he (k : ℕ) : hit x y (a+i) (b+k) ↔ (q:ℤ) ∣ (b-c)+k := by
        rw [hit_translate x y q hq _ _ hc, show b+(k:ℤ)-c = b-c+k by ring]
      simp only [he, g, if_pos h, one_mul]
      exact interval_mod q J hJ (b-c)
    · have he : ∀ c, ¬ hit x y (a+i) c := not_exists.mp (mt e.mp h)
      simp [g,h,he]
  · unfold g
    rw [← expect_mul, hd, Nat.cast_mul, mul_inv_rev, ← sub_mul, abs_mul,
        abs_of_pos (by positivity : 0 < (q:ℝ)⁻¹)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀
      (by exact_mod_cast hp : (1:ℝ) ≤ q))).trans (interval_mod d J hJ a)

def cyl (x : C1) : ℂ := AddCircle.toCircle x
@[simp] lemma cyl_zero : cyl 0 = 1 := by simp [cyl]
@[simp] lemma cyl_norm (x : C1) : ‖cyl x‖ = 1 := Circle.norm_coe _
lemma cyl_add (x y : C1) : cyl (x+y) = cyl x * cyl y := by
  simp [cyl, AddCircle.toCircle_add]
lemma cyl_neg (x : C1) : cyl (-x) = conj (cyl x) := by
  apply mul_left_cancel₀ (show cyl x ≠ 0 from norm_ne_zero_iff.mp (by simp))
  rw [← cyl_add, add_neg_cancel, cyl_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq, cyl_norm]
  simp
lemma cyl_sub (x y : C1) : cyl (x-y) = cyl x * conj (cyl y) := by
  rw [sub_eq_add_neg, cyl_add, cyl_neg]

lemma repr1 (t : C1) : ∃ x : ℝ, (x : C1) = t ∧ |x| = ‖t‖ := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ)) t
  change ∃ a : ℝ, (a:C1) = (x:C1) ∧ |a| = ‖(x:C1)‖
  have h : ((↑(round x) : ℝ) : C1) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨round x,by simp⟩
  exact ⟨x-round x,by rw [AddCircle.coe_sub,h,sub_zero],by simp [AddCircle.norm_eq]⟩

lemma repr2 (t : Tor) : ∃ x : V, cl x = t ∧ ‖x‖ = ‖t‖ := by
  obtain ⟨x,hx,nx⟩ := repr1 t.1
  obtain ⟨y,hy,ny⟩ := repr1 t.2
  exact ⟨(x,y),Prod.ext hx hy,by simp [Prod.norm_def,Real.norm_eq_abs,nx,ny]⟩

lemma cyl_est (t : C1) : 2 * ‖t‖ ≤ ‖cyl t - 1‖ ∧ ‖cyl t - 1‖ ≤ 8 * ‖t‖ := by
  obtain ⟨x,rfl,hx⟩ := repr1 t
  have hx' : |x| ≤ 1/2 := by
    rw [hx]
    simpa using AddCircle.norm_le_half_period 1 (x := (x:C1)) (by norm_num : (1:ℝ) ≠ 0)
  have e : cyl (x:C1) = Complex.exp (Complex.I * (↑(2 * Real.pi * x) : ℂ)) := by
    unfold cyl
    rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, mul_comm]
  rw [e, ← hx]
  have hp := Real.pi_pos
  constructor
  · rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<2), show 2*Real.pi*x/2 = Real.pi*x by ring]
    have hl := Real.mul_abs_le_abs_sin (x := Real.pi*x)
      (by rw [abs_mul,abs_of_pos hp]; nlinarith)
    rw [abs_mul,abs_of_pos hp, ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at hl
    linarith [abs_nonneg x]
  · refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

def wave (x : Tor) (z : Z) := cyl (z.1 • x.1 + z.2 • x.2)
@[simp] lemma wave_norm (x : Tor) (z : Z) : ‖wave x z‖ = 1 := cyl_norm _
@[simp] lemma wave_zero (z : Z) : wave 0 z = 1 := by simp [wave]
lemma wave_add (x y : Tor) (z : Z) : wave (x+y) z = wave x z * wave y z := by
  simp only [wave,Prod.fst_add,Prod.snd_add,smul_add]
  rw [add_add_add_comm, cyl_add]
lemma wave_sub (x y : Tor) (z : Z) : wave (x-y) z = wave x z * conj (wave y z) := by
  simp only [wave,Prod.fst_sub,Prod.snd_sub,smul_sub]
  rw [sub_add_sub_comm, cyl_sub]

lemma cl_le (v : V) : ‖cl v‖ ≤ ‖v‖ :=
  max_le_max (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1:ℝ)) (m := v.1))
    (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1:ℝ)) (m := v.2))

lemma cl_small (v : V) (h : ‖v‖ ≤ 1/2) : ‖cl v‖ = ‖v‖ := by
  have ha : |v.1| ≤ |(1:ℝ)|/2 ∧ |v.2| ≤ |(1:ℝ)|/2 := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using h
  simp only [Prod.norm_def, cl, Real.norm_eq_abs,
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr ha.1,
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr ha.2]

lemma cl_sep (v : V) (h : cl v = 0) (h' : ‖v‖ ≤ 1/2) : v = 0 :=
  norm_eq_zero.mp (by rw [← cl_small v h', h, norm_zero])

lemma norm_nv (v : V) (n : ℕ) : ‖n • v‖ = (n:ℝ)*‖v‖ := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg (by positivity)]

lemma tor_sep (x : Tor) (d : ℕ) (hd : 0 < d) (h : d • x = 0) (hne : x ≠ 0) :
    1/2 < (d:ℝ) * ‖x‖ := by
  obtain ⟨v,rfl,hv⟩ := repr2 x
  by_contra! he
  have h0 := cl_sep (d • v) (by rw [cl_nat,h]) (by rw [norm_nv,hv]; exact he)
  have hn := congrArg norm h0
  rw [norm_nv,hv,norm_zero] at hn
  exact (mul_pos (Nat.cast_pos.mpr hd) (norm_pos_iff.mpr hne)).ne' hn

def box (N : ℕ) := range N ×ˢ range N
def vec (z : ℕ × ℕ) : Z := (z.1,z.2)
def av (N : ℕ) (x : Tor) := 𝔼 z ∈ box N, wave x (vec z)

lemma box_ne {N : ℕ} (h : 0 < N) : (box N).Nonempty :=
  (nonempty_range_iff.mpr h.ne').product (nonempty_range_iff.mpr h.ne')

lemma bavg {ι : Type} {s : Finset ι} (hs : s.Nonempty) {f : ι → ℂ} {b : ℝ}
    (h : ∀ i ∈ s, ‖f i‖ ≤ b) : ‖𝔼 i ∈ s, f i‖ ≤ b := nexp.trans (expect_le hs h)
lemma davg {ι : Type} {s : Finset ι} (hs : s.Nonempty) {f g : ι → ℂ} {b : ℝ}
    (h : ∀ i ∈ s, ‖f i - g i‖ ≤ b) : ‖(𝔼 i ∈ s, f i) - (𝔼 i ∈ s, g i)‖ ≤ b := by
  rw [← expect_sub_distrib]
  exact bavg hs h

lemma av_le (N : ℕ) (x : Tor) : ‖av N x‖ ≤ 1 := by
  rcases N.eq_zero_or_pos with h|h
  · simp [av,box,h]
  exact bavg (box_ne h) fun _ _ => (wave_norm ..).le

def line (N : ℕ) (x : C1) := 𝔼 i ∈ range N, cyl (i • x)

lemma line_le (N : ℕ) (x : C1) : ‖line N x‖ ≤ 1 := by
  rcases N.eq_zero_or_pos with h|h
  · simp [line,h]
  exact bavg (nonempty_range_iff.mpr h.ne') fun _ _ => (cyl_norm ..).le

lemma line_est (N : ℕ) (x : C1) : ‖line N x‖ * (N:ℝ) * ‖x‖ ≤ 1 := by
  by_cases hn : N = 0
  · simp [hn]
  have he : (line N x * (N:ℂ)) * (cyl x - 1) = cyl (N • x) - cyl (0 • x) := by
    rw [line, expect_eq_sum_div_card, card_range, div_mul_cancel₀ _ (by exact_mod_cast hn),
      sum_mul, ← sum_range_sub (fun i : ℕ => cyl (i • x))]
    exact sum_congr rfl fun i _ => by rw [succ_nsmul, cyl_add, mul_sub, mul_one]
  have h := norm_sub_le (cyl (N • x)) (cyl (0 • x))
  rw [← he, norm_mul,norm_mul,Complex.norm_natCast,cyl_norm,cyl_norm] at h
  linarith [mul_le_mul_of_nonneg_left (cyl_est x).1
    (show 0 ≤ ‖line N x‖ * (N:ℝ) by positivity)]

lemma av_est (N : ℕ) (x : Tor) : ‖av N x‖ * (N:ℝ) * ‖x‖ ≤ 1 := by
  have e : av N x = line N x.1 * line N x.2 := by
    simp only [av,box,expect_product,wave,vec,natCast_zsmul,cyl_add,line,expect_mul,mul_expect]
    rw [expect_comm]
  rw [Prod.norm_def, e, norm_mul, mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (line_le N x.2)) (by positivity))
      (norm_nonneg _)) (line_est N x.1)
  · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (line_le N x.1)) (by positivity))
      (norm_nonneg _)) (line_est N x.2)

lemma wave_lip {N : ℕ} {z : ℕ × ℕ} (hz : z ∈ box N) (x y : Tor) :
    ‖wave x (vec z) - wave y (vec z)‖ ≤ 16*N*‖x-y‖ := by
  have hw : (wave x (vec z) - wave y (vec z)) * conj (wave y (vec z)) =
      wave (x-y) (vec z) - 1 := by
    rw [sub_mul, wave_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, wave_norm]; simp
  have hh := congrArg norm hw
  rw [norm_mul, Complex.norm_conj,wave_norm,mul_one] at hh
  rw [hh]
  refine (cyl_est _).2.trans ?_
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  simp only [vec,natCast_zsmul]
  have h1 := mul_le_mul (show (z.1:ℝ) ≤ N by exact_mod_cast (mem_range.mp hi).le)
    (show ‖(x-y).1‖ ≤ ‖x-y‖ from le_max_left _ _) (norm_nonneg _) (by positivity)
  have h2 := mul_le_mul (show (z.2:ℝ) ≤ N by exact_mod_cast (mem_range.mp hj).le)
    (show ‖(x-y).2‖ ≤ ‖x-y‖ from le_max_right _ _) (norm_nonneg _) (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_nsmul_le.trans h1) (norm_nsmul_le.trans h2))) (by norm_num)) (by linarith)

-- 将主频表示成阶至多为 P 的点与一个小实向量之和。
def Major (x : Tor) (P : ℕ) (E : ℝ) :=
  ∃ e : V, ‖e‖ ≤ E ∧ ∃ q : ℕ, 0 < q ∧ q ≤ P ∧ q • (x - cl e) = 0

def coeff (n : ℕ) (x : Tor) (z : Z) := 𝔼 i ∈ range n, wave (i • x) z

lemma coeff_le {n : ℕ} (hn : 0 < n) (x : Tor) (z : Z) : ‖coeff n x z‖ ≤ 1 :=
  bavg (nonempty_range_iff.mpr hn.ne') fun _ _ => (wave_norm ..).le

lemma coeff_sq (n : ℕ) (x : Tor) (z : Z) :
    (↑(‖coeff n x z‖^2) : ℂ) =
      𝔼 i ∈ range n, 𝔼 j ∈ range n, wave ((i:ℕ) • x - (j:ℕ) • x) z := by
  rw [← nc,mul_comm]
  unfold coeff
  rw [ce,expect_mul]
  simp_rw [mul_expect,wave_sub]

lemma coeff_av (n M : ℕ) (x : Tor) :
    (𝔼 z ∈ box M, ‖coeff n x (vec z)‖^2) =
      𝔼 i ∈ range n, 𝔼 j ∈ range n, (av M ((i:ℕ) • x - (j:ℕ) • x)).re := by
  conv_lhs => arg 2; ext z; rw [← Complex.ofReal_re (‖coeff n x (vec z)‖^2), coeff_sq]
  simp only [Complex.re_expect, av]
  rw [expect_comm]
  exact expect_congr rfl fun i _ => expect_comm _ _ _

lemma coeff_decay {M P C : ℕ} (hp : 0 < P) (hc : 0 < C) (x : Tor)
    (h : ∀ d : ℕ, C ≤ d → d ≤ P*C → (P:ℝ) ≤ M * ‖d • x‖) :
    (𝔼 z ∈ box M, ‖coeff (P*C) x (vec z)‖ ^ 2) ≤ 3 / (P:ℝ) := by
  rw [coeff_av]
  refine expect_le (nonempty_range_iff.mpr (Nat.mul_pos hp hc).ne') fun i hi => ?_
  let s := Icc (i+1-C) (i+C-1)
  have hn : s.card ≤ 2*C := by unfold s; rw [Nat.card_Icc]; omega
  have he (i j : ℕ) (hij : i ∈ range (P*C)) (hji : j + C ≤ i) :
      ‖av M (i • x - j • x)‖ ≤ (P:ℝ)⁻¹ := by
    rw [sub_eq_add_neg, ← sub_nsmul x (by omega : j ≤ i)]
    have ha := h (i-j) (by omega) (by have := mem_range.mp hij; omega)
    rw [← one_div, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans (by
      rw [← mul_assoc]; exact av_est ..)
  have hub (j : ℕ) (hj : j ∈ range (P*C)) :
      (av M (i • x - j • x)).re ≤ (if j ∈ s then 1 else 0) + (P:ℝ)⁻¹ := by
    refine (Complex.re_le_norm _).trans ?_
    split
    · exact (av_le ..).trans (le_add_of_nonneg_right (by positivity))
    next hjs =>
      rw [zero_add]
      by_cases hh : j+C ≤ i
      · exact he i j hi hh
      have hji : i+C ≤ j := by simp only [s, mem_Icc] at hjs; omega
      have hn : ‖av M (i • x - j • x)‖ = ‖av M (j • x - i • x)‖ := by
        conv_rhs => rw [← Complex.norm_conj]
        simp only [av,ce,wave_sub,map_mul,starRingEnd_self_apply,mul_comm]
      rw [hn]
      exact he j i hj hji
  refine (expect_le_expect hub).trans ?_
  rw [expect_add_distrib, expect_const (nonempty_range_iff.mpr (Nat.mul_pos hp hc).ne'),
    expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,card_range, Nat.cast_mul]
  have hb : (↑((range (P*C)).filter (· ∈ s)).card : ℝ) ≤ 2*C := by
    exact_mod_cast (card_le_card (show (range (P*C)).filter (· ∈ s) ⊆ s
      from fun j hj => (mem_filter.mp hj).2)).trans hn
  field_simp
  linarith

def coef (P N : ℕ) (x : Tor) (z : Z) := coeff P x z * coeff N x z

lemma coef_le {P N : ℕ} (hp : 0 < P) (hn : 0 < N) (x : Tor) (z : Z) :
    ‖coef P N x z‖ ≤ 1 := by
  rw [coef,norm_mul]
  exact mul_le_one₀ (coeff_le hp ..) (norm_nonneg _) (coeff_le hn ..)

-- 短区间检测小分母。若检测到小分母，长区间进一步控制与有理点的偏差。
set_option maxHeartbeats 800000 in
lemma minor {M P C : ℕ} (hm : 0 < M) (hp : 0 < P) (hc : 0 < C)
    (hsize : (P*C:ℕ) * (P:ℝ) ≤ (M:ℝ)/2)
    (x : Tor) (h : ¬Major x P ((P:ℝ)/(C*M))) :
    (𝔼 z ∈ box M, ‖coef P (P*C) x (vec z)‖ ^ 2) ≤ 3 / (P:ℝ) := by
  by_cases hy : ∀ d : ℕ, 1 ≤ d → d ≤ P → (P:ℝ) ≤ M * ‖d • x‖
  · have h1 := coeff_decay hp (by decide : 0 < 1) x (by simpa using hy)
    rw [mul_one] at h1
    refine le_trans (expect_le_expect fun z _ => ?_) h1
    rw [coef,norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _)
      (coeff_le (Nat.mul_pos hp hc) ..)) _
  push Not at hy
  obtain ⟨q,hq,hqp,hx⟩ := hy
  obtain ⟨v,hv,hn⟩ := repr2 (q • x)
  let e : V := (q:ℝ)⁻¹ • v
  have he : q • e = v := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ (by positivity : (q:ℝ) ≠ 0) v
  have hvq : ‖v‖ = (q:ℝ) * ‖e‖ := by rw [← norm_nv,he]
  have he0 : (P:ℝ)/(C*M) < ‖e‖ := by
    by_contra! he'
    apply h
    exact ⟨e, he', q,hq,hqp,by rw [smul_sub, ← cl_nat, he, hv, sub_self]⟩
  have he1 (d : ℕ) (hd : C ≤ d) (hd' : d ≤ P*C) : (P:ℝ) ≤ M * ‖d • x‖ := by
    have hs : ‖d • v‖ ≤ 1/2 := by
      rw [norm_nv,hn]
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (M:ℝ))
      have hh := mul_le_mul (Nat.cast_le.mpr hd' : (d:ℝ) ≤ ↑(P*C:ℕ)) hx.le
        (by positivity) (by positivity)
      linarith
    have hq' : (d:ℝ)*‖e‖ ≤ ‖d • x‖ := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (q:ℝ))
      have hl : ‖d • v‖ ≤ (q:ℝ) * ‖d • x‖ := by
        rw [← cl_small _ hs,cl_nat,hv,smul_comm]
        exact norm_nsmul_le
      rw [norm_nv,hvq] at hl
      linarith
    have hlo := (div_lt_iff₀ (by positivity : 0 < (C:ℝ)*M)).mp he0
    have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd : (C:ℝ) ≤ d) (norm_nonneg e)
    linarith [mul_le_mul_of_nonneg_left (hh.trans hq') (Nat.cast_nonneg (α := ℝ) M)]
  refine le_trans (expect_le_expect fun z _ => ?_) (coeff_decay hp hc x he1)
  rw [coef,norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (coeff_le hp ..)) _

def freq (t : G m) : Tor := (ZMod.toAddCircle t.1, ZMod.toAddCircle t.2)
def red (m : ℕ) (x : Z) : G m := (x.1,x.2)
@[simp] lemma freq_zero : freq (0:G m) = 0 := by simp [freq]
lemma freq_add (t u : G m) : freq (t+u) = freq t + freq u := by simp [freq]
lemma freq_sub (t u : G m) : freq (t-u) = freq t - freq u := by simp [freq]
lemma freq_nat (t : G m) (q : ℕ) : freq (q • t) = q • freq t := by
  simp only [freq, Prod.smul_fst,Prod.smul_snd, map_nsmul, Prod.smul_mk]
lemma chi_red (t : G m) (x : Z) : chi t (red m x) = wave (freq t) x := by
  have e (a : ZMod m) (n : ℤ) : ZMod.toAddCircle (a * (n:ZMod m)) = n • ZMod.toAddCircle a := by
    rw [mul_comm, ← zsmul_eq_mul, map_zsmul]
  change cyl (ZMod.toAddCircle (t.1 * (x.1:ZMod m) + t.2 * (x.2:ZMod m))) = _
  rw [map_add,e,e]
  rfl

lemma small_red (t : ZMod m) (K : ℕ) (ht : (m:ℝ)*‖ZMod.toAddCircle t‖ ≤ K) :
    ∃ j : ℤ, j ∈ Icc (-(K:ℤ)) (K:ℤ) ∧ (j : ZMod m) = t := by
  obtain ⟨x,hx,h⟩ := repr1 (ZMod.toAddCircle t)
  have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have he : ((↑((m:ℝ) * x)) : C1) = 0 := by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul, hx, ← map_nsmul, nsmul_eq_mul]
    simp
  obtain ⟨j,hj⟩ := (AddCircle.coe_eq_zero_iff _).mp he
  rw [zsmul_eq_mul,mul_one] at hj
  refine ⟨j, mem_Icc.mpr (abs_le.mp ?_), ?_⟩
  · have h1 : |(j:ℝ)| ≤ K := by rw [hj,abs_mul,abs_of_pos hm,h]; exact ht
    exact_mod_cast h1
  · apply ZMod.toAddCircle_injective m
    rw [ZMod.toAddCircle_intCast,hj,mul_div_cancel_left₀ _ hm.ne',hx]

open scoped Classical in
def majors (m : ℕ) [NeZero m] (P : ℕ) (E : ℝ) : Finset (G m) :=
  univ.filter fun t => Major (freq t) P E

@[simp] lemma mem_majors {t : G m} {P : ℕ} {E : ℝ} :
    t ∈ majors m P E ↔ Major (freq t) P E := by classical simp [majors]

lemma major_card [Fact m.Prime] (P K : ℕ) (E : ℝ) (_he : 0 ≤ E) (hp : P < m)
    (hk : (m:ℝ) * (P * E) ≤ K) :
    (majors m P E).card ≤ (P+1) * ((2*K+1)*(2*K+1)) := by
  let I := Icc (-(K:ℤ)) (K:ℤ)
  let r := fun a : ℕ × Z => (((a.1:ZMod m)⁻¹ * (a.2.1:ZMod m)),
      (a.1:ZMod m)⁻¹ * (a.2.2:ZMod m))
  have hs : majors m P E ⊆ ((range (P+1)) ×ˢ (I ×ˢ I)).image r := by
    intro t ht
    obtain ⟨e,he',q,hq,hp',h⟩ := mem_majors.mp ht
    rw [smul_sub,sub_eq_zero,← freq_nat,← cl_nat] at h
    have hw : (m:ℝ)*‖freq (q • t)‖ ≤ K := by
      rw [h]
      refine le_trans (mul_le_mul_of_nonneg_left ((cl_le _).trans ?_) (by positivity)) hk
      rw [norm_nv]
      exact mul_le_mul (Nat.cast_le.mpr hp') he' (norm_nonneg _) (by positivity)
    obtain ⟨i,hi,hi'⟩ := small_red (q • t).1 K (le_trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hw)
    obtain ⟨j,hj,hj'⟩ := small_red (q • t).2 K (le_trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hw)
    have h0 : (q:ZMod m) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hq (hp'.trans_lt hp)
    refine mem_image.mpr ⟨(q,i,j),mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),
      mem_product.mpr ⟨hi,hj⟩⟩,?_⟩
    simp only [r,hi',hj',Prod.smul_fst,Prod.smul_snd]
    simp [nsmul_eq_mul,h0]
  have hi : I.card = 2*K+1 := by unfold I; rw [Int.card_Icc];omega
  exact (card_le_card hs).trans (card_image_le.trans (by rw [card_product,card_product,card_range,hi]))

def turn (t : Tor) : Tor := (-t.2,t.1)
lemma turn_cl (x : V) : turn (cl x) = cl (rot x) := by simp [rot,cl,turn]
lemma turn_add (x y : Tor) : turn (x+y) = turn x + turn y := by simp [turn,add_comm]
lemma turn_sub (x y : Tor) : turn (x-y) = turn x - turn y := by simp [turn,sub_eq_add_neg,add_comm]
lemma turn_n (x : Tor) (a : ℕ) : turn (a • x) = a • turn x := by simp [turn]
@[simp] lemma turn_zero (x : Tor) : turn x = 0 ↔ x = 0 := by simp [turn,Prod.ext_iff,and_comm]
@[simp] lemma turn_norm (x : Tor) : ‖turn x‖ = ‖x‖ := by simp [turn,Prod.norm_def,max_comm]
@[simp] lemma rot_norm (x : V) : ‖rot x‖ = ‖x‖ := by simp [rot,Prod.norm_def,max_comm]

lemma major_turn {x : Tor} {P : ℕ} {E : ℝ} (h : Major (turn x) P E) : Major x P E := by
  obtain ⟨v,hv,q,hq,hq',he⟩ := h
  refine ⟨-rot v,by simpa using hv,q,hq,hq',?_⟩
  rw [← turn_zero, turn_n, turn_sub,turn_cl,show rot (-rot v) = v by simp [rot]]
  exact he

abbrev Draw := (ℕ × ℕ) × (ℕ × ℕ)
def roll (P N : ℕ) := (range P ×ˢ range N) ×ˢ (range P ×ˢ range N)
def rv (d : Draw) : ℤ := (d.1.1:ℤ) + d.1.2 - (d.2.1 + (d.2.2:ℤ))

lemma roll_ne {P N : ℕ} (hp : 0 < P) (hn : 0 < N) : (roll P N).Nonempty := by
  have h := (nonempty_range_iff.mpr hp.ne').product (nonempty_range_iff.mpr hn.ne')
  exact h.product h
lemma rv_bd {P N : ℕ} (h : P ≤ N) {d : Draw} (hd : d ∈ roll P N) : |rv d| ≤ 2*(N:ℤ) := by
  simp only [roll,mem_product,mem_range] at hd
  unfold rv
  rw [abs_le]
  omega

lemma roll_wave (P N : ℕ) (x : Tor) (z : Z) :
    (𝔼 d ∈ roll P N, wave (rv d • x) z) = ↑(‖coef P N x z‖ ^ 2) := by
  have h : coef P N x z =
      𝔼 i ∈ range P ×ˢ range N, wave (((i.1:ℤ)+i.2) • x) z := by
    rw [expect_product,coef,coeff,coeff,expect_mul]
    simp only [mul_expect,add_smul,natCast_zsmul,wave_add]
  rw [h,← nc,mul_comm,roll,ce,expect_mul,expect_product]
  simp only [rv,sub_smul,wave_sub,mul_expect]

lemma wave_conj (x : Tor) (z : Z) : conj (wave x z) = wave (-x) z := by
  rw [← zero_sub x,wave_sub,wave_zero,one_mul]

-- M 是方向向量 z 的边长，A、B 分别是 a、b 的尺度，J 是附加平移区间的长度。
structure Data where
  P : ℕ
  C : ℕ
  H : ℕ
  D : ℕ
  M : ℕ
  J : ℕ
  p : 0 < P
  c : 0 < C
  h : 0 < H
  d : 0 < D
  m : 0 < M
  j : 0 < J

namespace Data
variable (s : Data)

def A := s.H*s.D
def B := s.P*s.C
lemma a : 0 < s.A := Nat.mul_pos s.h s.d
lemma b : 0 < s.B := Nat.mul_pos s.p s.c
def da := roll s.H s.A ×ˢ roll s.H s.A
def db := roll s.P s.B
def ia := s.da ×ˢ range s.J
def ib := s.db ×ˢ range s.J
def va (u : Draw × Draw) := rv u.1 + rv u.2
def wa (u : (Draw × Draw) × ℕ) := va u.1 + u.2
def wb (v : Draw × ℕ) := rv v.1 + v.2
lemma da_ne : s.da.Nonempty := (roll_ne s.h s.a).product (roll_ne s.h s.a)
lemma db_ne : s.db.Nonempty := roll_ne s.p s.b
lemma j_ne : (range s.J).Nonempty := nonempty_range_iff.mpr s.j.ne'
lemma ia_ne : s.ia.Nonempty := s.da_ne.product s.j_ne
lemma ib_ne : s.ib.Nonempty := s.db_ne.product s.j_ne
lemma M_ne : (box s.M).Nonempty := box_ne s.m

lemma va_bd {u : Draw × Draw} (hu : u ∈ s.da) : |va u| ≤ 4*(s.A:ℤ) := by
  have h : s.H ≤ s.A := Nat.le_mul_of_pos_right _ s.d
  have := abs_le.mp <| rv_bd h (mem_product.mp hu).1
  have := abs_le.mp <| rv_bd h (mem_product.mp hu).2
  unfold va; rw [abs_le]; omega
lemma vb_bd {v : Draw} (hv : v ∈ s.db) : |rv v| ≤ 2*(s.B:ℤ) :=
  rv_bd (Nat.le_mul_of_pos_right _ s.c) hv
lemma wa_bd {u} (hu : u ∈ s.ia) : |wa u| ≤ 4*(s.A:ℤ) + s.J := by
  have h := abs_le.mp <| s.va_bd (mem_product.mp hu).1
  have := mem_range.mp (mem_product.mp hu).2
  unfold wa; rw [abs_le]; omega
lemma wb_bd {v} (hv : v ∈ s.ib) : |wb v| ≤ 2*(s.B:ℤ) + s.J := by
  have h := abs_le.mp <| s.vb_bd (mem_product.mp hv).1
  have := mem_range.mp (mem_product.mp hv).2
  unfold wb; rw [abs_le]; omega

def ca (x : Tor) (z : Z) : ℝ := ‖coef s.H s.A x z‖^2
def cb (x : Tor) (z : Z) : ℝ := ‖coef s.P s.B x z‖^2
lemma ca_bd (x : Tor) (z : Z) : 0 ≤ s.ca x z ∧ s.ca x z ≤ 1 :=
  ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) (coef_le s.h s.a ..)⟩
lemma cb_bd (x : Tor) (z : Z) : 0 ≤ s.cb x z ∧ s.cb x z ≤ 1 :=
  ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) (coef_le s.p s.b ..)⟩

lemma da_wave (x : Tor) (z : Z) :
    (𝔼 u ∈ s.da, wave (va u • x) z) = (s.ca x z:ℂ) * (s.ca x z:ℂ) := by
  rw [da,expect_product,ca,← roll_wave,expect_mul]
  simp only [va, add_smul,wave_add,mul_expect]

lemma db_wave (x : Tor) (z : Z) :
    (𝔼 v ∈ s.db, wave (rv v • x) z) = (s.cb x z:ℂ) := roll_wave ..

lemma ia_wave (x : Tor) (z : Z) :
    ‖𝔼 u ∈ s.ia, wave (wa u • x) z‖ ≤ s.ca x z := by
  rw [ia,expect_product]
  simp only [wa,add_smul,natCast_zsmul,wave_add,← mul_expect,← expect_mul,
    da_wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (s.ca_bd x z).1]
  exact (mul_le_of_le_one_right (by have := (s.ca_bd x z).1; positivity)
    (coeff_le s.j x z)).trans (mul_le_of_le_one_right (s.ca_bd x z).1 (s.ca_bd x z).2)

lemma ib_wave (x : Tor) (z : Z) :
    ‖𝔼 v ∈ s.ib, wave (wb v • x) z‖ ≤ s.cb x z := by
  rw [ib,expect_product]
  simp only [wb,add_smul,natCast_zsmul,wave_add,← mul_expect,← expect_mul,
    db_wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (s.cb_bd x z).1]
  exact mul_le_of_le_one_right (s.cb_bd x z).1 (coeff_le s.j x z)

def ker (x y : Tor) := 𝔼 u ∈ s.ia, 𝔼 v ∈ s.ib, av s.M (wa u • x - wb v • y)

def ea := (s.H:ℝ) / (s.D * (s.M:ℝ))
def eb := (s.P:ℝ) / (s.C * (s.M:ℝ))

lemma ker_minor (hsize : (s.A:ℝ)*s.H ≤ (s.M:ℝ)/2)
    (x y : Tor) (h : ¬Major x s.H s.ea) : ‖s.ker x y‖ ≤ 3 / (s.H:ℝ) := by
  have hm := minor s.m s.h s.d hsize x h
  unfold ker av
  simp_rw [wave_sub]
  have e : (𝔼 u ∈ s.ia, 𝔼 v ∈ s.ib, 𝔼 z ∈ box s.M,
      wave (wa u • x) (vec z) * conj (wave (wb v • y) (vec z))) =
      𝔼 z ∈ box s.M, (𝔼 u ∈ s.ia, wave (wa u • x) (vec z)) *
        conj (𝔼 v ∈ s.ib, wave (wb v • y) (vec z)) := by
    simp_rw [ce,expect_mul,mul_expect]
    rw [expect_comm (box s.M)]
    refine expect_congr rfl fun _ _ => ?_
    rw [expect_comm]
  rw [e]
  refine nexp.trans ((expect_le_expect fun z _ => ?_).trans hm)
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((s.ib_wave ..).trans (s.cb_bd ..).2)).trans
    (s.ia_wave ..)
end Data

-- 一维帐篷函数等于两个单位区间的重叠长度。逐坐标相乘保持半正定性。
open MeasureTheory in
lemma Pos.tent {ι : Type} [Fintype ι] {W : ι → ι → ℂ} (h : Pos W) (a : ι → ℝ) :
    Pos (fun t u => (↑(max (1 - |a t - a u|) 0) : ℂ) * W t u) := by
  classical
  intro v
  let I := fun t => Set.Icc (a t) (a t + 1)
  let g := fun t u => (I t ∩ I u).indicator
    (fun _ => (conj (v t) * v u * W t u).re)
  have hi (t u) : Integrable (g t u) := by
    unfold g I
    rw [Set.Icc_inter_Icc]
    exact (integrable_indicator_iff measurableSet_Icc).mpr continuous_const.integrableOn_Icc
  have he (t u) : (∫ x, g t u x) = (conj (v t) * v u *
      ((↑(max (1 - |a t - a u|) 0) : ℂ) * W t u)).re := by
    unfold g I
    rw [Set.Icc_inter_Icc,integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc,smul_eq_mul,mul_left_comm,Complex.re_ofReal_mul]
    congr 2
    rw [abs_eq_max_neg]
    simp only [min_def,max_def] <;> split_ifs <;> linarith
  unfold quad
  simp only [Complex.re_sum,← he]
  simp_rw [← integral_finsetSum _ (fun u _ => hi _ u)]
  rw [← integral_finsetSum _ (fun t _ => integrable_finsetSum _ (fun u _ => hi t u))]
  apply integral_nonneg
  intro x
  have h1 := h.mask (fun t => x ∈ I t) v
  unfold quad at h1
  simp only [Complex.re_sum] at h1
  change (0:ℝ) ≤ ∑ t, ∑ u, g t u x
  convert h1 using 1
  refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
  by_cases b : x ∈ I t ∧ x ∈ I u <;> simp [g,b]

def tent (L : ℝ) (u : V) :=
  max (1 - |L*u.1|) 0 * max (1 - |L*u.2|) 0

lemma tent_bd (L : ℝ) (u : V) : 0 ≤ tent L u ∧ tent L u ≤ 1 := by
  unfold tent
  exact ⟨by positivity,mul_le_one₀ (max_le (sub_le_self _ (abs_nonneg _)) zero_le_one) (by positivity)
    (max_le (sub_le_self _ (abs_nonneg _)) zero_le_one)⟩

lemma tent_lip {L : ℝ} (hl : 0 ≤ L) (u : V) : 1 - tent L u ≤ 2 * L * ‖u‖ := by
  have ha : |L*u.1| ≤ L*‖u‖ := by
    rw [abs_mul,abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (by simp [Prod.norm_def]) hl
  have hb : |L*u.2| ≤ L*‖u‖ := by
    rw [abs_mul,abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (by simp [Prod.norm_def]) hl
  unfold tent
  have hx := le_max_left (1-|L*u.1|) 0
  have hy := le_max_left (1-|L*u.2|) 0
  have ha' := max_le (show 1-|L*u.1| ≤ 1 by exact sub_le_self _ (abs_nonneg _)) zero_le_one
  have hb' := max_le (show 1-|L*u.2| ≤ 1 by exact sub_le_self _ (abs_nonneg _)) zero_le_one
  nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')]

lemma tent_support {L : ℝ} (hl : 0 < L) {u : V} (h : tent L u ≠ 0) : ‖u‖ ≤ L⁻¹ := by
  unfold tent at h
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  simp only [← one_div, le_div_iff₀ hl]
  simp only [abs_mul,abs_of_pos hl,ne_eq,mul_eq_zero,not_or] at h
  constructor
  · by_contra! hh; exact h.1 (max_eq_right (by linarith))
  · by_contra! hh; exact h.2 (max_eq_right (by linarith))

lemma pos_one {ι : Type} [Fintype ι] : Pos (fun _ _ : ι => (1:ℂ)) := by
  intro v
  have h := nc (∑ t, v t)
  rw [map_sum,sum_mul] at h
  simp_rw [mul_sum] at h
  unfold quad
  simp only [mul_one,h,Complex.ofReal_re,sq_nonneg]

lemma per_label (x y : V) (j : ℕ) :
    per x y ∣ j ↔ ((2*j) • cl x = 0 ∧ (2*j) • cl y = 0) ∧
      (j • cl x, j • (↑(len x) : C1)) = (j • cl y, j • (↑(len y) : C1)) := by
  rw [per, addOrderOf_dvd_iff_nsmul_eq_zero]
  simp only [tag,AddCircle.coe_sub,Prod.smul_mk,smul_sub,Prod.mk_eq_zero,
    Prod.mk.injEq,sub_eq_zero, two_mul,add_smul,two_smul,smul_add,and_assoc]

lemma Pos.period {ι : Type} [Fintype ι] {W : ι → ι → ℂ} (h : Pos W)
    (c : ι → V) (j : ℕ) :
    Pos (fun t u => if per (c t) (c u) ∣ j then W t u else 0) := by
  classical
  have e := (h.label (fun t => (j • cl (c t), j • (↑(len (c t)) : C1)))).mask
    (fun t => (2*j) • cl (c t) = 0)
  simpa only [← ite_and,← per_label] using e

namespace Data
variable (s : Data)

-- 实频率的核。给定 z 后，两个端点因子分离，顶点因子只依赖频率差。
def soft (u v : V) := 𝔼 z ∈ box s.M,
    s.ca (2 • cl u) (vec z) * s.ca (2 • cl v) (vec z) *
    s.cb (turn (cl (u-v))) (vec z)

lemma soft_bd (u v : V) : 0 ≤ s.soft u v ∧ s.soft u v ≤ 1 := by
  unfold soft
  constructor
  · exact expect_nonneg fun z _ => mul_nonneg
      (mul_nonneg (s.ca_bd ..).1 (s.ca_bd ..).1) (s.cb_bd ..).1
  exact expect_le s.M_ne fun z _ =>
    mul_le_one₀ (mul_le_one₀ (s.ca_bd ..).2 (s.ca_bd ..).1 (s.ca_bd ..).2)
      (s.cb_bd ..).1 (s.cb_bd ..).2

lemma coef_zero {P N : ℕ} (hp : 0 < P) (hn : 0 < N) (z : Z) :
    coef P N 0 z = 1 := by
  simp [coef,coeff, expect_const (nonempty_range_iff.mpr hp.ne'),
    expect_const (nonempty_range_iff.mpr hn.ne')]

lemma soft_zero : s.soft 0 0 = 1 := by
  have h : cl 0 = 0 := by simp [cl]
  simp only [soft,sub_zero,h,smul_zero,(turn_zero 0).mpr rfl,ca,cb,
    coef_zero s.h s.a,coef_zero s.p s.b,norm_one,one_pow,one_mul,expect_const s.M_ne]

lemma cb_pos {ι : Type} [Fintype ι] (u : ι → V) (z : Z) :
    Pos (fun t w => (s.cb (turn (cl (u t-u w))) z : ℂ)) := by
  simp_rw [← db_wave]
  refine Pos.avg s.db (fun d _ => ?_)
  have h := (pos_one (ι := ι)).factor
    (fun t => conj (wave (rv d • turn (cl (u t))) z))
  simp only [starRingEnd_self_apply,mul_one] at h
  simpa only [cl_sub,turn_sub,smul_sub,wave_sub] using h

lemma soft_pos {ι : Type} [Fintype ι] (u : ι → V) (L : ℝ) :
    Pos (fun t w => (↑(tent L (u t-u w) * s.soft (u t) (u w)) : ℂ)) := by
  have h : Pos (fun t w => (s.soft (u t) (u w) : ℂ)) := by
    simp only [soft,Complex.ofReal_expect]
    refine Pos.avg (box s.M) (fun z _ => ?_)
    simpa only [Complex.ofReal_mul,Complex.conj_ofReal] using
      (s.cb_pos u (vec z)).factor (fun t => (s.ca (2 • cl (u t)) (vec z):ℂ))
  simpa only [tent,Prod.fst_sub,Prod.snd_sub,mul_sub,Complex.ofReal_mul,mul_assoc] using
    (h.tent (fun t => L*(u t).2)).tent (fun t => L*(u t).1)

open scoped Classical
def model (c u : G m → V) (S : G m → Prop) (L : ℝ) (j : ℕ) (t w : G m) : ℂ :=
  if S t ∧ S w then
    if per (c t) (c w) ∣ j then ↑(tent L (u t-u w) * s.soft (u t) (u w)) else 0
  else 0

lemma model_pos (c u : G m → V) (S : G m → Prop) (L : ℝ) (j : ℕ) :
    Pos (s.model c u S L j) := ((s.soft_pos u L).period c j).mask S

lemma model_bd (c u : G m → V) (S : G m → Prop) (L : ℝ) (j : ℕ) (t w : G m) :
    0 ≤ (s.model c u S L j t w).re ∧ (s.model c u S L j t w).re ≤ 1 := by
  unfold model
  split_ifs <;> simp only [Complex.ofReal_re, Complex.zero_re] <;>
    first | exact ⟨mul_nonneg (tent_bd ..).1 (s.soft_bd ..).1,
      mul_le_one₀ (tent_bd ..).2 (s.soft_bd ..).1 (s.soft_bd ..).2⟩ | norm_num

lemma model_support (c u : G m → V) (S : G m → Prop) (L : ℝ) (j : ℕ) (t w : G m)
    (h : s.model c u S L j t w ≠ 0) :
    ord (fun t => cl (c t)) t w ∣ j ∧ addOrderOf (cl (c t)) ∣ 2*j := by
  unfold model at h
  split_ifs at h <;> try contradiction
  next h₁ h₂ =>
    have e := (per_label ..).mp h₂
    exact ⟨(ord_dvd ..).mpr (congrArg Prod.fst e.2),
      addOrderOf_dvd_of_nsmul_eq_zero e.1.1⟩

end Data

lemma norm_iv (n : ℤ) (v : V) : ‖n • v‖ = |(n:ℝ)| * ‖v‖ := by
  rw [norm_zsmul ℝ,Real.norm_eq_abs]

lemma av_lip {M : ℕ} (hm : 0 < M) (x y : V) :
    ‖av M (cl x) - av M (cl y)‖ ≤ 16*M*‖x-y‖ := by
  refine davg (box_ne hm) fun z hz => (wave_lip hz _ _).trans ?_
  rw [← cl_sub]
  exact mul_le_mul_of_nonneg_left (cl_le _) (by positivity)

lemma av_small {M R : ℕ} (hm : 0 < M) (_hR : 0 < R)
    (t : Tor) (d : ℕ) (hd : 0 < d) (hd' : d ≤ R*R) (ht : d • t = 0) (h : t ≠ 0)
    (v : V) (hv : (R:ℝ)^2 * ‖v‖ ≤ 1/4) :
    ‖av M (t + cl v)‖ ≤ 4*(R:ℝ)^2 / M := by
  have ha : 1/2 < (R:ℝ)^2 * ‖t‖ := (tor_sep t d hd ht h).trans_le
    (mul_le_mul_of_nonneg_right (by rw [sq]; exact_mod_cast hd') (norm_nonneg _))
  have he : 1/4 ≤ (R:ℝ)^2 * ‖t + cl v‖ := by
    have := mul_le_mul_of_nonneg_left (show ‖t‖ ≤ ‖t+cl v‖ + ‖t - (t + cl v)‖ by simpa using norm_add_le (t+cl v) (t-(t+cl v)))
      (sq_nonneg (R:ℝ))
    rw [show t - (t+cl v) = -cl v by abel,norm_neg] at this
    linarith [mul_le_mul_of_nonneg_left (cl_le v) (sq_nonneg (R:ℝ))]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < M)).mpr
  have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ ‖av M (t+cl v)‖*(M:ℝ) by positivity)
  linarith [mul_le_mul_of_nonneg_left (av_est M (t+cl v)) (sq_nonneg (R:ℝ))]

namespace Data
variable (s : Data)

def R := 2*s.H*s.P
lemma r : 0 < s.R := Nat.mul_pos (Nat.mul_pos (by decide) s.h) s.p
lemma ea_pos : 0 < s.ea := div_pos (by exact_mod_cast s.h)
  (mul_pos (by exact_mod_cast s.d) (by exact_mod_cast s.m))

def noiseErr (L : ℝ) :=
  16*s.M*(4*s.A*L⁻¹ + 4*s.J*s.ea) + 4*(s.R:ℝ)^2/s.M

def realArg (u v : V) (i : Draw × Draw) (j : Draw) :=
  rv i.1 • (2 • u) + rv i.2 • (2 • v) - rv j • rot (u-v)

def delta (u v : V) (a b : ℤ) := a • (u+v) - b • rot (u-v)

lemma delta_bd (hAB : s.A ≤ s.B) (hJB : s.J ≤ s.B)
    {a b : ℤ} (ha : |a| ≤ 4*(s.A:ℤ)+s.J) (hb : |b| ≤ 2*(s.B:ℤ)+s.J)
    {u v : V} (hu : ‖u‖ ≤ s.ea) (hv : ‖v‖ ≤ s.ea) :
    ‖delta u v a b‖ ≤ 16*s.B*s.ea := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_iv,norm_iv,rot_norm]
  have a' : |(a:ℝ)| ≤ 5*(s.B:ℝ) := by exact_mod_cast (show |a| ≤ 5*(s.B:ℤ) by omega)
  have b' : |(b:ℝ)| ≤ 3*(s.B:ℝ) := by exact_mod_cast (show |b| ≤ 3*(s.B:ℤ) by omega)
  have ax := mul_le_mul a' ((norm_add_le u v).trans (add_le_add hu hv)) (norm_nonneg _) (by positivity)
  have bx := mul_le_mul b' ((norm_sub_le u v).trans (add_le_add hu hv)) (norm_nonneg _) (by positivity)
  linarith

set_option maxHeartbeats 800000 in
lemma delta_err (L : ℝ) {u v : V} (hu : ‖u‖ ≤ s.ea) (hv : ‖v‖ ≤ s.ea)
    (hd : ‖u-v‖ ≤ L⁻¹) {i : Draw × Draw} {j : Draw} {k l : ℕ}
    (hi : i ∈ s.da) (hk : k ∈ range s.J) (hl : l ∈ range s.J) :
    ‖delta u v (va i+k) (rv j+l) - realArg u v i j‖ ≤ 4*s.A*L⁻¹ + 4*s.J*s.ea := by
  have h : delta u v (va i+k) (rv j+l) - realArg u v i j =
      (rv i.2 - rv i.1) • (u-v) + ((k:ℤ) • (u+v) - (l:ℤ) • rot (u-v)) := by
    unfold realArg delta va
    simp only [add_smul,sub_smul,two_smul,smul_add,smul_sub]
    abel
  rw [h]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_sub_le _ _)).trans ?_)
  rw [norm_iv,norm_iv,norm_iv,rot_norm]
  have ha : s.H ≤ s.A := Nat.le_mul_of_pos_right _ s.d
  have h1 := rv_bd ha (mem_product.mp hi).1
  have h2 := rv_bd ha (mem_product.mp hi).2
  have h3 : |(((rv i.2 - rv i.1 : ℤ)):ℝ)| ≤ 4*(s.A:ℝ) := by
    exact_mod_cast (show |rv i.2-rv i.1| ≤ 4*(s.A:ℤ) by
      rw [abs_le] at h1 h2 ⊢; omega)
  have h4 : |(↑(k:ℤ):ℝ)| ≤ s.J := by simpa using (Nat.cast_le (α := ℝ)).mpr (mem_range.mp hk).le
  have h5 : |(↑(l:ℤ):ℝ)| ≤ s.J := by simpa using (Nat.cast_le (α := ℝ)).mpr (mem_range.mp hl).le
  linarith [mul_le_mul h3 hd (norm_nonneg _) (by positivity),
    mul_le_mul h4 ((norm_add_le u v).trans (add_le_add hu hv)) (norm_nonneg _) (by positivity),
    mul_le_mul h5 ((norm_sub_le u v).trans (add_le_add hu hv)) (norm_nonneg _) (by positivity)]

lemma soft_av (u v : V) :
    (𝔼 i ∈ s.da, 𝔼 j ∈ s.db, av s.M (cl (realArg u v i j))) = ↑(s.soft u v) := by
  unfold av soft
  simp_rw [Complex.ofReal_expect,Complex.ofReal_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [expect_comm]
  rw [expect_comm]
  refine expect_congr rfl fun z _ => ?_
  simp only [realArg,cl_sub,cl_add,cl_int,cl_nat,← turn_cl,wave_sub,wave_add]
  simp_rw [← mul_expect,← ce, s.db_wave,Complex.conj_ofReal,← expect_mul]
  rw [da,expect_product]
  simp_rw [← mul_expect,← expect_mul,roll_wave]
  rfl

structure Params (s : Data) (L : ℝ) : Prop where
  l : 0 < L
  ab : s.A ≤ s.B
  jb : s.J ≤ s.B
  sep : (s.R:ℝ)^2 * (16*s.B*s.ea) ≤ 1/4
  small : L⁻¹ ≤ s.ea
  noise : s.eb ≤ L⁻¹
  aMinor : (s.A:ℝ)*s.H ≤ (s.M:ℝ)/2
  bMinor : (s.B:ℝ)*s.P ≤ (s.M:ℝ)/2

def Cen (x : V) := 0 < addOrderOf (cl x) ∧ addOrderOf (cl x) ≤ s.R

lemma both {x y : V} (hx : s.Cen x) (hy : s.Cen y) :
    ∃ d : ℕ, 0 < d ∧ d ≤ s.R*s.R ∧ d • cl x = 0 ∧ d • cl y = 0 := by
  refine ⟨_,Nat.mul_pos hx.1 hy.1,Nat.mul_le_mul hx.2 hy.2,?_,?_⟩
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_right ..)
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_left ..)

lemma delta_cl (a b : ℤ) (x y u v : V) :
    a • (cl (x+u) + cl (y+v)) - b • turn (cl (x+u)-cl (y+v)) =
      cl (delta x y a b) + cl (delta u v a b) := by
  simp only [delta,cl_sub,cl_int,← turn_cl,cl_add,turn_sub,turn_add,smul_add,smul_sub]
  abel

open scoped Classical

set_option maxHeartbeats 700000 in
lemma point_est {L : ℝ} (hp : Params s L) {x y u v : V} (hx : s.Cen x) (hy : s.Cen y)
    (hu : ‖u‖ ≤ s.ea) (hv : ‖v‖ ≤ s.ea) (hd : ‖u-v‖ ≤ L⁻¹)
    {i : Draw × Draw} {j : Draw} {k l : ℕ}
    (hi : i ∈ s.da) (hj : j ∈ s.db) (hk : k ∈ range s.J) (hl : l ∈ range s.J) :
    ‖av s.M ((va i+k) • (cl (x+u)+cl (y+v)) - (rv j+l) • turn (cl (x+u)-cl (y+v))) -
        (↑(if hit x y (va i+k) (rv j+l) then (1:ℝ) else 0) : ℂ) *
          av s.M (cl (realArg u v i j))‖ ≤ s.noiseErr L := by
  rw [delta_cl]
  unfold noiseErr
  split
  · next h =>
    change cl (delta x y (va i+k) (rv j+l)) = 0 at h
    rw [h,zero_add,Complex.ofReal_one,one_mul]
    exact le_add_of_le_of_nonneg ((av_lip s.m ..).trans (mul_le_mul_of_nonneg_left
      (s.delta_err L hu hv hd hi hk hl) (by positivity))) (by positivity)
  next h =>
    rw [Complex.ofReal_zero,zero_mul,sub_zero]
    obtain ⟨d,h1,h2,h3,h4⟩ := s.both hx hy
    have ha := abs_le.mp (s.va_bd hi)
    have hb := abs_le.mp (s.vb_bd hj)
    have hk' := mem_range.mp hk
    have hl' := mem_range.mp hl
    have hn := s.delta_bd hp.ab hp.jb (a := va i+k) (b := rv j+l)
      (by rw [abs_le]; omega) (by rw [abs_le]; omega) hu hv
    change cl (delta x y (va i+k) (rv j+l)) ≠ 0 at h
    refine le_add_of_nonneg_of_le (by have := hp.l; have := s.ea_pos; positivity)
      (av_small s.m s.r _ d h1 h2 ?_ h _ ((mul_le_mul_of_nonneg_left hn
        (sq_nonneg (s.R:ℝ))).trans hp.sep))
    simp only [delta,cl_sub,cl_int,cl_add,← turn_cl,smul_sub,smul_add]
    simp only [smul_comm d (va i+(k:ℤ)), smul_comm d (rv j+(l:ℤ)),← turn_n,smul_sub,h3,h4,smul_zero,add_zero,sub_zero,(turn_zero 0).mpr rfl]

def den (x y : V) : ℝ := 𝔼 i ∈ range s.J, if per x y ∣ i+1 then (1:ℝ) else 0

lemma den_est (x y : V) : |s.den x y - (per x y:ℝ)⁻¹| ≤ (s.J:ℝ)⁻¹ := by
  have h := interval_mod (per x y) s.J s.j 1
  simpa only [den, add_comm (1:ℕ), ← Nat.cast_one (R := ℤ), ← Nat.cast_add,
    Int.natCast_dvd_natCast] using h

lemma ker_reorder (X Y : Tor) :
    s.ker X Y = 𝔼 i ∈ s.da, 𝔼 j ∈ s.db, 𝔼 k ∈ range s.J, 𝔼 l ∈ range s.J,
      av s.M ((va i+k) • X - (rv j+l) • Y) := by
  simp only [ker,ia,ib,expect_product,wa,wb]
  refine expect_congr rfl fun _ _ => ?_
  rw [expect_comm]

-- 用附加平移平均剩余类，再用实向量的小扰动估计取代原核。
set_option maxHeartbeats 800000 in
lemma ker_major {L : ℝ} (hp : Params s L) {x y u v : V} (hx : s.Cen x) (hy : s.Cen y)
    (hu : ‖u‖ ≤ s.ea) (hv : ‖v‖ ≤ s.ea) (hd : ‖u-v‖ ≤ L⁻¹) :
    ‖s.ker (cl (x+u)+cl (y+v)) (turn (cl (x+u)-cl (y+v))) -
      ↑(s.den x y * s.soft u v)‖ ≤ s.noiseErr L + 3*(s.J:ℝ)⁻¹ := by
  have hq : 0 < addOrderOf (cl (x-y)) := by
    obtain ⟨d,h1,h2,h3,h4⟩ := s.both hx hy
    exact Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero
      (by rw [cl_sub,smul_sub,h3,h4,sub_zero])) h1
  rw [ker_reorder,Complex.ofReal_mul,← soft_av,mul_expect]
  refine davg s.da_ne fun i hi => ?_
  rw [mul_expect]
  refine davg s.db_ne fun j hj => ?_
  let p := fun k l : ℕ => if hit x y (va i+k) (rv j+l) then (1:ℝ) else 0
  let w := av s.M (cl (realArg u v i j))
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((↑(𝔼 k ∈ range s.J, 𝔼 l ∈ range s.J, p k l) : ℂ) * w) _).trans (add_le_add ?_ ?_)
  · simp only [Complex.ofReal_expect,expect_mul]
    exact davg s.j_ne fun k hk => davg s.j_ne fun l hl => s.point_est hp hx hy hu hv hd hi hj hk hl
  · change ‖_ * w - _ * w‖ ≤ _
    rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (av_le ..)).trans ?_
    have h := hit_avg x y _ rfl hq s.J s.j (va i) (rv j)
    have h' := s.den_est x y
    unfold p
    exact (abs_sub_le _ ((per x y:ℝ)⁻¹) _).trans (by rw [abs_sub_comm _ (s.den x y)]; linarith)
end Data

open scoped Classical

def residual (x : Tor) (P : ℕ) (E : ℝ) : V :=
  if h : Major x P E then h.choose else 0
def centre (x : Tor) (P : ℕ) (E : ℝ) : V :=
  if Major x P E then (repr2 (x-cl (residual x P E))).choose else 0

lemma res_bound (x : Tor) (P : ℕ) {E : ℝ} (hE : 0 ≤ E) : ‖residual x P E‖ ≤ E := by
  unfold residual
  split
  · next h => exact h.choose_spec.1
  · simpa using hE

lemma centre_spec (x : Tor) (P : ℕ) (E : ℝ) (h : Major x P E) :
    x = cl (centre x P E + residual x P E) ∧
    ∃ q : ℕ, 0 < q ∧ q ≤ P ∧ q • cl (centre x P E) = 0 := by
  have hc : cl (centre x P E) = x - cl (residual x P E) := by
    rw [centre,if_pos h]
    exact (repr2 _).choose_spec.1
  rw [cl_add,hc,sub_add_cancel,residual,dif_pos h]
  exact ⟨rfl,h.choose_spec.2⟩

lemma unique_res {x : Tor} {P : ℕ} {E F : ℝ} (h : Major x P E) {v : V}
    (hv : ‖v‖ ≤ F) (d : ℕ) (hd : 0 < d) (hx : d • (x-cl v) = 0)
    (hs : (P:ℝ)*d*(E+F) ≤ 1/2) : residual x P E = v := by
  obtain ⟨hr,q,hq,hp,hq'⟩ : ‖residual x P E‖ ≤ E ∧
      ∃ q : ℕ, 0 < q ∧ q ≤ P ∧ q • (x-cl (residual x P E)) = 0 := by
    rw [residual,dif_pos h]
    exact h.choose_spec
  let e := residual x P E - v
  have he : ‖(q*d) • e‖ ≤ 1/2 := by
    rw [norm_nv,Nat.cast_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) (by positivity))
      ((norm_sub_le _ _).trans (add_le_add hr hv)) (norm_nonneg _) (by positivity)).trans hs
  have hz : cl ((q*d) • e) = 0 := by
    rw [cl_nat,show cl e = (x-cl v) - (x-cl (residual x P E)) by unfold e;rw [cl_sub];abel,
      smul_sub,mul_smul,hx,mul_smul,smul_comm q d,hq',smul_zero,smul_zero,sub_zero]
  have hh := congrArg norm (cl_sep _ hz he)
  rw [norm_nv,norm_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity)))

lemma major_zero (P : ℕ) (hp : 0 < P) (E : ℝ) (he : 0 ≤ E) : Major 0 P E :=
  ⟨0, by simpa using he,1,by decide,hp,by simp [cl]⟩

lemma major_half {x y : Tor} {P H : ℕ} {E F : ℝ}
    (h : Major (x-y) P E) (h' : Major (x+y) H F) (hef : E ≤ F) :
    Major x (2*H*P) F ∧ Major y (2*H*P) F := by
  obtain ⟨u,hu,p,hp,hp',h1⟩ := h
  obtain ⟨v,hv,q,hq,hq',h2⟩ := h'
  have h3 : (q*p) • (x-y-cl u) = 0 := by rw [mul_smul,h1,smul_zero]
  have h4 : (q*p) • (x+y-cl v) = 0 := by rw [mul_smul,smul_comm,h2,smul_zero]
  have hm : q*p*2 ≤ 2*H*P := by
    rw [mul_comm, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hq' hp')
  have half (w : V) : 2 • ((2:ℝ)⁻¹ • w) = w := by
    rw [two_smul,← add_smul,show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]
  constructor
  · refine ⟨(2:ℝ)⁻¹ • (v+u),?_,_,by positivity,hm,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2⁻¹)]
      linarith [norm_add_le v u]
    rw [mul_smul,smul_sub,← cl_nat,half,cl_add,two_smul,
      show x+x-(cl v+cl u) = x+y-cl v+(x-y-cl u) by abel,smul_add,h4,h3,add_zero]
  · refine ⟨(2:ℝ)⁻¹ • (v-u),?_,_,by positivity,hm,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2⁻¹)]
      linarith [norm_sub_le v u]
    rw [mul_smul,smul_sub,← cl_nat,half,cl_sub,two_smul,
      show y+y-(cl v-cl u) = x+y-cl v-(x-y-cl u) by abel,smul_sub,h4,h3,sub_zero]

namespace Data
variable (s : Data)
def good (t : G m) := Major (freq t) s.R s.ea
def cen (t : G m) := centre (freq t) s.R s.ea
def rem (t : G m) := residual (freq t) s.R s.ea

lemma rem_le (t : G m) : ‖s.rem t‖ ≤ s.ea := res_bound _ _ s.ea_pos.le

lemma cen_le (t : G m) : s.Cen (s.cen t) := by
  by_cases h : s.good t
  · obtain ⟨d,hd,hd',he⟩ := (centre_spec _ _ _ h).2
    have hh := addOrderOf_dvd_of_nsmul_eq_zero he
    exact ⟨Nat.pos_of_dvd_of_pos hh hd,(Nat.le_of_dvd hd hh).trans hd'⟩
  change ¬ Major (freq t) s.R s.ea at h
  rw [Cen,cen,centre,if_neg h,show cl 0 = 0 by simp [cl],addOrderOf_zero]
  exact ⟨by decide,s.r⟩

lemma parts (t : G m) (ht : s.good t) : freq t = cl (s.cen t+s.rem t) :=
  (centre_spec _ _ _ ht).1

lemma zeroes {L : ℝ} (hp : Params s L) :
    s.good (0:G m) ∧ s.rem (0:G m) = 0 ∧ cl (s.cen (0:G m)) = 0 := by
  have h : s.good (0:G m) := by rw [good,freq_zero]; exact major_zero _ s.r _ s.ea_pos.le
  have h1 : (s.R:ℝ)*1*(s.ea+0) ≤ 1/2 := by
    have hr : (1:ℝ) ≤ s.R := by exact_mod_cast s.r
    have hb : (1:ℝ) ≤ s.B := by exact_mod_cast s.b
    have he := s.ea_pos
    have h2 : (s.R:ℝ) * s.ea ≤ (s.R:ℝ)^2 * (16*s.B*s.ea) :=
      mul_le_mul (by nlinarith) (by nlinarith) he.le (sq_nonneg _)
    linarith [hp.sep]
  have hu : s.rem (0:G m) = 0 :=
    unique_res h (by simp : ‖(0:V)‖ ≤ 0) 1 (by decide) (by simp [cl]) (by simpa using h1)
  exact ⟨h,hu,by simpa only [freq_zero,hu,add_zero] using (s.parts 0 h).symm⟩

def wt (L : ℝ) (x : Tor) : ℝ :=
  if Major x s.P L⁻¹ then tent L (residual x s.P L⁻¹) else 0

lemma wt_bd (L : ℝ) (x : Tor) : 0 ≤ s.wt L x ∧ s.wt L x ≤ 1 := by
  unfold wt
  split
  · exact tent_bd ..
  norm_num

lemma wt_near {L : ℝ} (hp : Params s L) {x : Tor} (h : Major x s.P s.eb) :
    1 - s.wt L x ≤ 2*L*s.eb := by
  obtain ⟨v,hv,q,hq,hq',e⟩ := h
  have h1 : Major x s.P L⁻¹ := ⟨v,hv.trans hp.noise,q,hq,hq',e⟩
  have hP : s.P ≤ s.R := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) s.h)
  have hb : (1:ℝ) ≤ s.B := by exact_mod_cast s.b
  have h2 : (s.P:ℝ)*q*(L⁻¹+s.eb) ≤ 1/2 := by
    have ha : (s.P:ℝ)*q ≤ (s.R:ℝ)^2 := by rw [sq];exact_mod_cast Nat.mul_le_mul hP (hq'.trans hP)
    have he := s.ea_pos
    have hl := hp.l
    have h3 : L⁻¹ + s.eb ≤ 16*s.B*s.ea := by nlinarith [hp.noise,hp.small]
    exact (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (s.P:ℝ)*q)).trans
      ((mul_le_mul_of_nonneg_right ha (by positivity)).trans (hp.sep.trans (by norm_num)))
  rw [wt,if_pos h1, unique_res h1 hv q hq e h2]
  exact (tent_lip hp.l.le _).trans (mul_le_mul_of_nonneg_left hv (by have := hp.l;positivity))

-- 将分母标签核乘上实频率核和截断权重，再对标签参数求平均。
def lab (t : G m) := cl (s.cen t)
def predK (L : ℝ) (t w : G m) :=
  𝔼 i ∈ range s.J, trunc s.lab (s.model s.cen s.rem s.good L (i+1)) s.P t w

def orig (t w : G m) := s.ker (freq t+freq w) (turn (freq t-freq w))

lemma diff_dvd {t w : G m} (ht : s.good t) (hw : s.good w) (d : ℕ)
    (hd : d • (s.lab t - s.lab w) = 0) :
    d • (freq (t-w)-cl (s.rem t - s.rem w)) = 0 := by
  rw [freq_sub,s.parts t ht,s.parts w hw,cl_add,cl_add,cl_sub]
  convert hd using 2
  unfold lab
  abel

lemma wt_eq {L : ℝ} (hp : Params s L) {t w : G m} (ht : s.good t) (hw : s.good w)
    (h : Major (freq (t-w)) s.P L⁻¹) :
    residual (freq (t-w)) s.P L⁻¹ = s.rem t-s.rem w ∧ ord s.lab t w ≤ s.P := by
  obtain ⟨d,hd,hD,dh,dw⟩ := s.both (s.cen_le t) (s.cen_le w)
  have hz := s.diff_dvd ht hw d (by rw [smul_sub];exact sub_eq_zero.mpr (dh.trans dw.symm))
  have hb : s.P ≤ s.B := Nat.le_mul_of_pos_right _ s.c
  have h1 : (s.P:ℝ)*d*(L⁻¹+(s.ea+s.ea)) ≤ 1/2 := by
    have ha : (s.P:ℝ)*d ≤ s.B*(s.R:ℝ)^2 := by rw [sq];exact_mod_cast Nat.mul_le_mul hb hD
    have he := s.ea_pos
    have h2 : (s.B:ℝ)*(s.R:ℝ)^2*(16*s.ea) ≤ 1/4 := by
      convert hp.sep using 1; ring
    have h3 := mul_le_mul ha (show L⁻¹+(s.ea+s.ea) ≤ 16*s.ea by linarith [hp.small])
      (by have := hp.l;positivity) (by positivity)
    linarith
  have hu := unique_res h ((norm_sub_le _ _).trans (add_le_add (s.rem_le t) (s.rem_le w))) d hd hz h1
  refine ⟨hu,?_⟩
  obtain ⟨hc,q,hq,hq',he⟩ := centre_spec _ _ _ h
  rw [cl_add,hu] at hc
  conv_lhs at hc => rw [freq_sub,s.parts t ht,s.parts w hw,cl_add,cl_add]
  rw [cl_sub] at hc
  refine (Nat.le_of_dvd hq (addOrderOf_dvd_of_nsmul_eq_zero ?_)).trans hq'
  unfold lab
  rw [show cl (s.cen t)-cl (s.cen w) = cl (centre (freq (t-w)) s.P L⁻¹) by
    apply (add_left_inj (cl (s.rem t)-cl (s.rem w))).mp
    rw [← hc]; abel]
  exact he

lemma predK_in (L : ℝ) {t w : G m} (ht : s.good t) (hw : s.good w)
    (hd : ord s.lab t w ≤ s.P) :
    s.predK L t w = (tent L (s.rem t-s.rem w) : ℂ) *
      ↑(s.den (s.cen t) (s.cen w) * s.soft (s.rem t) (s.rem w)) := by
  simp only [predK,trunc,model,ht,hw,hd,true_and,if_true,den,Complex.ofReal_mul,
    Complex.ofReal_expect,expect_mul,mul_expect]
  refine expect_congr rfl fun i _ => ?_
  split <;> simp

lemma predK_out (L : ℝ) {t w : G m} (h : ¬ (s.good t ∧ s.good w)) :
    s.predK L t w = 0 := by
  simp [predK,trunc,model,h]

lemma predK_none {L : ℝ} (hp : Params s L) {t w : G m}
    (h : ¬Major (freq (t-w)) s.P L⁻¹) : s.predK L t w = 0 := by
  by_cases hg : s.good t ∧ s.good w
  · by_cases hd : ord s.lab t w ≤ s.P
    · rw [s.predK_in L hg.1 hg.2 hd]
      by_cases e : tent L (s.rem t-s.rem w) = 0
      · rw [e,Complex.ofReal_zero, zero_mul]
      obtain ⟨d,h₁,h₂,h₃,h₄⟩ := s.both (s.cen_le t) (s.cen_le w)
      have hc : ord s.lab t w ∣ d := (ord_dvd ..).mpr (h₃.trans h₄.symm)
      exact (h ⟨_, tent_support hp.l e,_, Nat.pos_of_dvd_of_pos hc h₁,hd,
        s.diff_dvd hg.1 hg.2 _ (addOrderOf_nsmul_eq_zero _)⟩).elim
    simp [predK,trunc,hd]
  exact s.predK_out L hg

def err (L : ℝ) := s.noiseErr L + 3*(s.J:ℝ)⁻¹ + 3/(s.H:ℝ)

lemma point_compare {L : ℝ} (hp : Params s L) (t w : G m) :
    ‖s.predK L t w - (s.wt L (freq (t-w)) : ℂ) * s.orig t w‖ ≤
      if t-w ∈ majors m s.P L⁻¹ then s.err L else 0 := by
  simp only [mem_majors]
  by_cases h : Major (freq (t-w)) s.P L⁻¹
  · rw [if_pos h]
    by_cases hg : s.good t ∧ s.good w
    · obtain ⟨he,ho⟩ := s.wt_eq hp hg.1 hg.2 h
      have hres : ‖s.rem t-s.rem w‖ ≤ L⁻¹ := by
        rw [← he]; exact res_bound _ _ (by have := hp.l;positivity)
      rw [s.predK_in L hg.1 hg.2 ho, wt, if_pos h,he, ← mul_sub,norm_mul,
        Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (tent_bd ..).1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (tent_bd ..).2).trans ?_
      rw [norm_sub_rev,orig,s.parts t hg.1,s.parts w hg.2]
      exact le_add_of_le_of_nonneg (s.ker_major hp (s.cen_le t) (s.cen_le w)
        (s.rem_le t) (s.rem_le w) hres) (by positivity)
    · have hm : ¬Major (freq t+freq w) s.H s.ea := by
        rw [freq_sub] at h
        exact fun h' => hg (major_half h h' hp.small)
      rw [s.predK_out L hg,zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (s.wt_bd ..).1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (s.wt_bd ..).2).trans ?_
      exact le_add_of_nonneg_of_le (by
        unfold noiseErr
        have := hp.l;have := s.ea_pos;positivity) (s.ker_minor hp.aMinor _ _ hm)
  simp [s.predK_none hp h,wt,h]

lemma pred_lower {L : ℝ} (hp : Params s L) {f : G m → ℝ} (hf : Bdd f)
    (R₀ : ℕ) (hr : R₀*R₀ = s.P) (T D₀ : ℝ) (ht : 1 ≤ T) (hr' : T^2 ≤ (R₀:ℝ))
    (hL : 0 ≤ D₀) (hdiv : ∀ j : ℕ, j ≤ s.J → (j.divisors.card : ℝ)^2 ≤ D₀) :
    T * ((𝔼 x, f x)^3 - form f (s.predK L)) ≤ D₀ * 3 := by
  unfold predK
  rw [← hr]
  refine model_lower hf s.lab (fun t => (s.cen_le t).1)
    (s.model s.cen s.rem s.good L) (s.model_pos s.cen s.rem s.good L)
    (fun j t => (s.model_bd ..).2) ?_
    (fun j t => ⟨(s.model_bd ..).1,(s.model_bd ..).1⟩)
    (s.model_support s.cen s.rem s.good L) R₀ s.J s.j T D₀ ht hr' hL hdiv
  intro j
  obtain ⟨hg,hrm,hc⟩ := s.zeroes (m := m) hp
  have hh : per (s.cen (0:G m)) (s.cen (0:G m)) ∣ j := by simp [per_label,hc]
  simp [model,hg,hh,hrm,soft_zero,tent]

end Data

lemma cf_le {f : G m → ℝ} (hf : Bdd f) (t : G m) : ‖cf f t‖ ≤ 1 := by
  refine bavg univ_nonempty fun x _ => ?_
  rw [norm_mul,Complex.norm_conj,chi_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hf x).1]
  exact (hf x).2

lemma form_est {f : G m → ℝ} (hf : Bdd f) (S : Finset (G m)) (K W : G m → G m → ℂ)
    (E : ℝ) (he : 0 ≤ E) (h : ∀ t u, ‖K t u - W t u‖ ≤ if t-u ∈ S then E else 0) :
    form f K - form f W ≤ S.card * E := by
  rw [form_diff,form,sum_comm]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  let g := fun l u => if l ∈ S then ‖cf f (l+u)‖ * ‖cf f u‖ * E else 0
  refine le_trans (b := ∑ u, ∑ l, g l u) (sum_le_sum fun u _ => ?_) ?_
  · refine (norm_sum_le _ _).trans ?_
    rw [← Equiv.sum_comp (Equiv.addRight u)]
    refine sum_le_sum fun l _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, norm_mul, Complex.norm_conj]
    have hh := h (l+u) u
    rw [add_sub_cancel_right] at hh
    unfold g
    split
    · next h' =>
      rw [if_pos h'] at hh
      exact mul_le_mul (mul_le_of_le_one_right (by positivity) (cf_le hf _)) hh
        (norm_nonneg _) (by positivity)
    · next h' =>
      rw [if_neg h'] at hh
      rw [le_antisymm hh (norm_nonneg _),mul_zero]
  · rw [sum_comm,← nsmul_eq_mul,← sum_const]
    unfold g
    have hs (l : G m) : (∑ u, if l ∈ S then ‖cf f (l+u)‖ * ‖cf f u‖ * E else 0) =
        if l ∈ S then ∑ u, ‖cf f (l+u)‖ * ‖cf f u‖ * E else 0 := by
      by_cases hl : l ∈ S <;> simp [hl]
    simp_rw [hs]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    refine sum_le_sum fun l _ => ?_
    rw [← sum_mul]
    refine mul_le_of_le_one_left he ?_
    have e := sum_mul_sq_le_sq_mul_sq univ (fun t => ‖cf f (l+t)‖) (fun t => ‖cf f t‖)
    have h' := Equiv.sum_comp (Equiv.addLeft l) (fun t => ‖cf f t‖^2)
    simp only [Equiv.coe_addLeft] at h'
    rw [h'] at e
    nlinarith [energy hf, show 0 ≤ ∑ t, ‖cf f t‖^2 by positivity]

def ort (z : Z) : Z := (-z.2,z.1)

lemma wave_scale (a : ℤ) (x : Tor) (z : Z) : wave (a • x) z = wave x (a • z) := by
  unfold wave
  simp only [Prod.smul_fst,Prod.smul_snd]
  rw [zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,mul_comm a z.1,mul_comm a z.2,mul_smul,mul_smul]

lemma ort_scale (b : ℤ) (z : Z) : b • ort z = ort (b • z) := by simp [ort]

lemma wave_ort (x : Tor) (z : Z) : wave x (ort z) = conj (wave (turn x) z) := by
  rw [wave_conj]
  simp only [wave,ort,turn,Prod.fst_neg,Prod.snd_neg,smul_neg,neg_smul,neg_neg,add_comm]

lemma red_neg (m : ℕ) (p : Z) : red m (-p) = -red m p := by simp [red]
lemma red_add (m : ℕ) (p q : Z) : red m (p+q) = red m p + red m q := by simp [red]

def pattern (p q : G m) (t w : G m) := chi (t+w) p * chi (t-w) q

lemma pattern_eq (t w : G m) (a b : ℤ) (z : Z) :
    pattern (red m (a • z)) (red m (b • ort z)) t w =
      wave (a • (freq t+freq w) - b • turn (freq t-freq w)) z := by
  rw [pattern,chi_red,chi_red,freq_add,freq_sub,wave_sub (a • (freq t+freq w)),wave_scale,wave_scale,ort_scale,wave_ort]

lemma syn_orth (c : G m → ℂ) (t q : G m) :
    (𝔼 x, conj (chi t x) * syn c (x+q)) = c t * chi t q := by
  have h (w x : G m) : conj (chi t x) * (c w * chi w (x+q)) =
      c w * chi w q * (conj (chi t x) * chi w x) := by rw [chi_shift]; ring
  simp only [syn,mul_sum,expect_sum_comm,h,← mul_expect,unit_orth]
  simp [mul_ite]

-- 回到空间变量。平均顶点沿垂直方向的平移，用 Parseval 控制截断损失。
def sample (f : G m → ℝ) (c : G m → ℂ) (p q x : G m) :=
  (↑(f (x-p)) : ℂ) * ↑(f (x+p)) * syn c (x+q)

lemma sample_eq (f : G m → ℝ) (p q : G m) (x : G m) (c : G m → ℂ) :
    sample f c p q x =
    ∑ t, ∑ w, conj (cf f t) * cf f w * chi (t+w) p *
      (conj (chi (t-w) x) * syn c (x+q)) := by
  have h (t w : G m) :
      conj (cf f t * chi t (x-p)) * (cf f w * chi w (x+p)) * syn c (x+q) =
      conj (cf f t) * cf f w * chi (t+w) p *
        (conj (chi (t-w) x) * syn c (x+q)) := by
    rw [sub_eq_add_neg x,chi_shift,chi_shift,chi_symm t (-p),chi_neg,chi_symm p,
      chi_add,chi_sub]
    simp only [map_mul,starRingEnd_self_apply]
    ring
  have e : conj (syn (cf f) (x-p)) * syn (cf f) (x+p) * syn c (x+q) = sample f c p q x := by
    rw [invf,invf,Complex.conj_ofReal];rfl
  rw [← e]
  conv_lhs => arg 1; unfold syn
  simp_rw [map_sum,sum_mul,mul_sum,sum_mul,h]

lemma sample_form (f : G m → ℝ) (p q : G m) (b : G m → ℝ) :
    form f (fun t w => (b (t-w) : ℂ) * pattern p q t w) =
    (𝔼 x, sample f (fun t => cf f t * b t) p q x).re := by
  simp_rw [sample_eq,expect_sum_comm,← mul_expect,syn_orth]
  unfold form pattern
  congr 1
  exact sum_congr rfl fun t _ => sum_congr rfl fun w _ => by ring

namespace Data
variable (s : Data)
def bz (m : ℕ) (v : Draw × ℕ) (z : ℕ × ℕ) := red m (wb v • ort (vec z))
def az (m : ℕ) (u : (Draw × Draw) × ℕ) (z : ℕ × ℕ) := red m (wa u • vec z)
def smooth (L : ℝ) (f : G m → ℝ) (z : ℕ × ℕ) (x : G m) : ℂ :=
  𝔼 v ∈ s.ib, syn (fun t => cf f t * (s.wt L (freq t) : ℂ)) (x + bz m v z)
def gap (L : ℝ) (f : G m → ℝ) (z : ℕ × ℕ) (x : G m) : ℂ :=
  s.smooth L f z x - 𝔼 v ∈ s.ib, (f (x + bz m v z) : ℂ)
def symbol (t : G m) (z : ℕ × ℕ) := 𝔼 v ∈ s.ib, chi t (bz m v z)
def err2 (L : ℝ) := (2*L*s.eb)^2 + 3 / (s.P:ℝ)

lemma gap_eq (L : ℝ) (f : G m → ℝ) (z : ℕ × ℕ) (x : G m) :
    s.gap L f z x =
      syn (fun t => cf f t * ((s.wt L (freq t):ℂ) - 1) * s.symbol t z) x := by
  unfold gap smooth
  conv_lhs => arg 2; arg 2; ext v; rw [← invf]
  simp only [syn,symbol,expect_sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp_rw [chi_shift,← mul_expect]
  ring

lemma symbol_bd (t : G m) (z : ℕ × ℕ) :
    ‖s.symbol t z‖^2 ≤ s.cb (turn (freq t)) (vec z) := by
  have e : s.symbol t z = conj (𝔼 v ∈ s.ib, wave (wb v • turn (freq t)) (vec z)) := by
    simp only [symbol,bz,chi_red,ce,wave_ort,wave_scale,ort_scale]
  rw [e,Complex.norm_conj,sq]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((s.ib_wave ..).trans (s.cb_bd ..).2)).trans
    (s.ib_wave ..)

lemma symbol_est {L : ℝ} (hp : Params s L) (t : G m) :
    (1-s.wt L (freq t))^2 * (𝔼 z ∈ box s.M, ‖s.symbol t z‖^2) ≤ s.err2 L := by
  have hw := s.wt_bd L (freq t)
  have he : 0 ≤ 𝔼 z ∈ box s.M, ‖s.symbol t z‖ ^ 2 := by positivity
  have hu := expect_le_expect (s := box s.M) (fun z _ => s.symbol_bd t z)
  by_cases h : Major (freq t) s.P s.eb
  · have h1 : (𝔼 z ∈ box s.M, ‖s.symbol t z‖ ^ 2) ≤ 1 :=
      hu.trans (expect_le s.M_ne fun _ _ => (s.cb_bd ..).2)
    exact le_add_of_le_of_nonneg ((mul_le_of_le_one_right (sq_nonneg _) h1).trans
      (pow_le_pow_left₀ (sub_nonneg.mpr hw.2) (s.wt_near hp h) 2)) (by positivity)
  · have h1 := minor s.m s.p s.c hp.bMinor (turn (freq t)) (fun e => h (major_turn e))
    exact le_add_of_nonneg_of_le (sq_nonneg _) ((mul_le_of_le_one_left he
      (by nlinarith [hw.1,hw.2])).trans (hu.trans h1))

lemma gap_est {L : ℝ} (hp : Params s L) {f : G m → ℝ} (hf : Bdd f) :
    (𝔼 z ∈ box s.M, 𝔼 x, ‖s.gap L f z x‖^2) ≤ s.err2 L := by
  simp_rw [gap_eq,parse,expect_sum_comm]
  have e : (∑ t, ‖cf f t‖^2 * s.err2 L) ≤ s.err2 L := by
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by unfold err2;positivity) (energy hf)
  refine le_trans (sum_le_sum fun t _ => ?_) e
  simp only [norm_mul,mul_pow,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,sub_sq_comm (s.wt L (freq t)) 1]
  rw [← mul_expect,mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.symbol_est hp t) (sq_nonneg _)

def smoothK (L : ℝ) (t w : G m) := (s.wt L (freq (t-w)) : ℂ) * s.orig t w

lemma kernel_eq (L : ℝ) (t w : G m) :
    s.smoothK L t w = 𝔼 z ∈ box s.M, 𝔼 u ∈ s.ia, 𝔼 v ∈ s.ib,
      (s.wt L (freq (t-w)) : ℂ) * pattern (az m u z) (bz m v z) t w := by
  simp only [smoothK,orig,ker,av,az,bz,pattern_eq,mul_expect]
  rw [expect_comm (box s.M)]
  refine expect_congr rfl fun _ _ => ?_
  rw [expect_comm]

lemma smooth_eq (L : ℝ) (f : G m → ℝ) :
    form f (s.smoothK L) =
      𝔼 z ∈ box s.M, 𝔼 u ∈ s.ia, 𝔼 x, f (x-az m u z) * f (x+az m u z) *
        (s.smooth L f z x).re := by
  rw [show s.smoothK (m := m) L = _ from funext fun t => funext (s.kernel_eq L t)]
  rw [← form_avg]
  refine expect_congr rfl fun z _ => ?_
  rw [← form_avg]
  refine expect_congr rfl fun u _ => ?_
  rw [← form_avg]
  have e (v : Draw × ℕ) := sample_form f (az m u z) (bz m v z) (fun t => s.wt L (freq t))
  simp_rw [e,Complex.re_expect]
  rw [expect_comm]
  simp only [smooth,sample, ← Complex.ofReal_mul,Complex.re_ofReal_mul,Complex.re_expect,
    mul_expect]

def Avoid (f : G m → ℝ) :=
  ∀ z ∈ box s.M, ∀ u ∈ s.ia, ∀ v ∈ s.ib, ∀ x,
    f (x - az m u z) ≠ 0 → f (x + az m u z) ≠ 0 → f (x + bz m v z) ≠ 0 →
    wa u = 0 ∨ z.1 = 0

lemma wa_prob : (𝔼 u ∈ s.ia, if wa u = 0 then (1:ℝ) else 0) ≤ (s.J:ℝ)⁻¹ := by
  rw [ia,expect_product]
  refine expect_le s.da_ne fun u _ => ?_
  have h := interval_mod 0 s.J s.j (va u)
  simp only [Nat.cast_zero,zero_dvd_iff,inv_zero,sub_zero] at h
  exact (le_abs_self _).trans h

lemma zero_prob : (𝔼 z ∈ box s.M, if z.1 = 0 then (1:ℝ) else 0) ≤ (s.M:ℝ)⁻¹ := by
  rw [box,expect_product]
  have h := s.m
  change (𝔼 i ∈ range s.M, 𝔼 _j ∈ range s.M, if i = 0 then (1:ℝ) else 0) ≤ _
  simp_rw [expect_const (nonempty_range_iff.mpr h.ne')]
  simp [expect_eq_sum_div_card,h]

lemma smooth_point {f : G m → ℝ} (hf : Bdd f) (ha : s.Avoid f)
    (L ε : ℝ) (hε : 0 < ε) (z) (hz : z ∈ box s.M) (u) (hu : u ∈ s.ia) (x : G m) :
    f (x-az m u z) * f (x+az m u z) * (s.smooth L f z x).re ≤
      (if wa u = 0 then (1:ℝ) else 0) + (if z.1 = 0 then (1:ℝ) else 0)
      + (ε + ‖s.gap L f z x‖^2 / ε) := by
  let a := f (x-az m u z) * f (x+az m u z)
  have ha₀ : 0 ≤ a := mul_nonneg (hf _).1 (hf _).1
  have ha₁ : a ≤ 1 := mul_le_one₀ (hf _).2 (hf _).1 (hf _).2
  have h1 : a * (𝔼 v ∈ s.ib, f (x+bz m v z)) ≤
      (if wa u = 0 then (1:ℝ) else 0) + (if z.1 = 0 then (1:ℝ) else 0) := by
    rw [mul_expect]
    refine expect_le s.ib_ne fun v hv => ?_
    have h2 := mul_le_one₀ ha₁ (hf (x+bz m v z)).1 (hf _).2
    by_cases h0 : wa u = 0
    · rw [if_pos h0]; split <;> linarith
    rw [if_neg h0,zero_add]
    split
    · exact h2
    next h3 =>
      by_contra! h4
      have h5 := mul_ne_zero_iff.mp h4.ne'
      have h6 := mul_ne_zero_iff.mp h5.1
      exact (ha z hz u hu v hv x h6.1 h6.2 h5.2).elim h0 h3
  have h2 : a * (s.gap L f z x).re ≤ ε + ‖s.gap L f z x‖^2 / ε := by
    refine (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) ha₀).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) ha₁).trans ?_
    rw [← sub_le_iff_le_add', le_div_iff₀ hε]
    nlinarith [sq_nonneg (ε - ‖s.gap L f z x‖)]
  unfold gap at h2
  simp only [Complex.sub_re,Complex.re_expect,Complex.ofReal_re,mul_sub] at h2
  change a * _ ≤ _
  unfold gap
  linarith

lemma smooth_est {f : G m → ℝ} (hf : Bdd f) (ha : s.Avoid f) {L : ℝ}
    (hp : Params s L) (ε : ℝ) (hε : 0 < ε) :
    form f (s.smoothK L) ≤ (s.J:ℝ)⁻¹ + (s.M:ℝ)⁻¹ + (ε + s.err2 L / ε) := by
  rw [smooth_eq]
  refine (expect_le_expect (fun z hz => expect_le_expect (fun u hu =>
    expect_le_expect (fun x _ => s.smooth_point hf ha L ε hε z hz u hu x)))).trans ?_
  simp only [expect_add_distrib,expect_const univ_nonempty,expect_const s.ia_ne,
    expect_const s.M_ne,← expect_div]
  exact add_le_add (add_le_add s.wa_prob s.zero_prob)
    (add_le_add_right (div_le_div_of_nonneg_right (s.gap_est hp hf) hε.le) _)

end Data

open OMA.S_mo_325127

abbrev Point := ℤ × ℤ

-- 验证有限群中计数的三点确实对应整数格点，排除卷绕。
def endpoint (p : Point) (a b : ℤ) (z : Point) : Point :=
  (p.1 + a * z.1 - b * z.2, p.2 + a * z.2 + b * z.1)

lemma collapse {S : Finset Point} (hf : IsoscelesFree S) {p : Point} (hp : p ∈ S)
    {a b : ℤ} {z : Point} (hl : endpoint p a b z ∈ S) (hr : endpoint p (-a) b z ∈ S) :
    a = 0 ∨ z = 0 := by
  have he : d2 p (endpoint p a b z) = d2 p (endpoint p (-a) b z) := by
    simp only [d2, endpoint]
    ring
  have zero {q : Point} (h : d2 p q = 0) : p = q := by
    unfold d2 at h
    ext <;> nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have eq : endpoint p a b z = endpoint p (-a) b z := by
    by_cases e : p = endpoint p a b z
    · exact e.symm.trans (zero (he.symm.trans (by rw [← e]; simp [d2])))
    by_cases e' : p = endpoint p (-a) b z
    · exact (zero (he.trans (by rw [← e']; simp [d2]))).symm.trans e'
    exact Classical.byContradiction fun h => hf p hp _ hl _ hr e e' h he
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  simp only [endpoint] at hx hy
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  apply Prod.ext
  · exact (mul_eq_zero.mp (show a * z.1 = 0 by linarith)).resolve_left ha
  · exact (mul_eq_zero.mp (show a * z.2 = 0 by linarith)).resolve_left ha

def grid (N : ℕ) (S : Finset Z) : Prop :=
  ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N

def ind (m : ℕ) (S : Finset Z) (x : G m) : ℝ := if x ∈ S.image (red m) then 1 else 0

lemma ind_bd (m : ℕ) [NeZero m] (S : Finset Z) : Bdd (ind m S) := by
  intro x
  unfold ind
  split <;> norm_num

lemma ind_mem {S : Finset Z} {x : G m} (h : ind m S x ≠ 0) :
    ∃ p ∈ S, red m p = x := mem_image.mp (by by_contra e; simp [ind,e] at h)

lemma close_red {p q : Z} (he : red m p = red m q)
    (h1 : |p.1-q.1| < (m:ℤ)) (h2 : |p.2-q.2| < (m:ℤ)) : p = q := by
  have aux (x y : ℤ) (e : (x:ZMod m) = y) (h : |x-y| < (m:ℤ)) : x = y := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub y x m).mp e.symm
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      (by rw [abs_lt] at h;omega)
    omega
  exact Prod.ext (aux _ _ (congrArg Prod.fst he) h1) (aux _ _ (congrArg Prod.snd he) h2)

lemma ind_avg {N : ℕ} {S : Finset Z} (hg : grid N S) (hm : N < m) :
    (𝔼 x, ind m S x) = (S.card:ℝ) / (m:ℝ)^2 := by
  have hi : Set.InjOn (red m) S := by
    intro p hp q hq h
    have := hg p hp
    have := hg q hq
    apply close_red h <;> rw [abs_lt] <;> omega
  rw [Fintype.expect_eq_sum_div_card]
  unfold ind
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_image_of_injOn hi]
  simp [sq,G]

lemma endpoint_eq (p : Z) (a b : ℤ) (z : Z) :
    endpoint p a b z = p + a • z + b • ort z := by
  ext <;> simp [endpoint,ort] <;> ring

namespace Data
variable (s : Data)

lemma endpoint_mem {L : ℝ} (h : Params s L) {S : Finset Z} (hg : grid (s.B*s.M) S)
    (hm : 32*(s.B*s.M) < m) {p : Z} (hp : p ∈ S) {z : ℕ × ℕ} (hz : z ∈ box s.M)
    (a b : ℤ) (ha : |a| ≤ 4*(s.A:ℤ)+s.J) (hb : |b| ≤ 2*(s.B:ℤ)+s.J)
    (he : ind m S (red m (endpoint p a b (vec z))) ≠ 0) :
    endpoint p a b (vec z) ∈ S := by
  obtain ⟨q,hq,hq'⟩ := ind_mem he
  have hp' := hg p hp
  have hh := hg q hq
  push_cast at hp' hh
  have hm' : (32:ℤ)*(s.B*(s.M:ℤ)) < m := by exact_mod_cast hm
  have hab := h.ab
  have hjb := h.jb
  have hh' (c : ℤ) (hc : |c| ≤ 5*(s.B:ℤ)) (t : ℕ) (ht : t < s.M) :
      -(5*((s.B:ℤ)*s.M)) ≤ c*t ∧ c*t ≤ 5*((s.B:ℤ)*s.M) := by
    rw [← abs_le,abs_mul,abs_of_nonneg (Int.natCast_nonneg _), ← mul_assoc]
    exact mul_le_mul hc (by omega) (by positivity) (by positivity)
  obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
  have a1 := hh' a (by omega) z.1 (mem_range.mp hz₁)
  have a2 := hh' a (by omega) z.2 (mem_range.mp hz₂)
  have b1 := hh' b (by omega) z.1 (mem_range.mp hz₁)
  have b2 := hh' b (by omega) z.2 (mem_range.mp hz₂)
  have eq := close_red hq' (by simp only [endpoint,vec,abs_lt];omega)
    (by simp only [endpoint,vec,abs_lt];omega)
  exact eq ▸ hq

lemma avoid {L : ℝ} (h : Params s L) {S : Finset Z} (hg : grid (s.B*s.M) S)
    (hm : 32*(s.B*s.M) < m) (hf : IsoscelesFree S) : s.Avoid (ind m S) := by
  intro z hz u hu v hv x h1 h2 h3
  obtain ⟨p,hp,he⟩ := ind_mem h3
  have e1 : endpoint p (wa u) (-wb v) (vec z) ∈ S := by
    refine s.endpoint_mem h hg hm hp hz _ _ (s.wa_bd hu) (by rw [abs_neg];exact s.wb_bd hv) ?_
    rw [endpoint_eq,red_add,red_add,he,neg_smul,red_neg]
    unfold bz
    convert h2 using 2
    unfold az
    abel
  have e2 : endpoint p (-wa u) (-wb v) (vec z) ∈ S := by
    refine s.endpoint_mem h hg hm hp hz _ _ (by rw [abs_neg];exact s.wa_bd hu)
      (by rw [abs_neg];exact s.wb_bd hv) ?_
    rw [endpoint_eq,red_add,red_add,he,neg_smul,red_neg,neg_smul,red_neg]
    unfold bz
    convert h1 using 2
    unfold az
    abel
  rcases collapse hf hp e1 e2 with e|e
  · exact Or.inl e
  · right
    simpa [vec] using congrArg Prod.fst e

lemma density_bound [Fact m.Prime] {L : ℝ} (hp : Params s L) {S : Finset Z}
    (hg : grid (s.B*s.M) S) (hm : 32*(s.B*s.M) < m) (hf : IsoscelesFree S)
    (R₀ : ℕ) (hr : R₀*R₀ = s.P) (T D₀ : ℝ) (ht : 1 ≤ T) (hr' : T^2 ≤ (R₀:ℝ))
    (hL : 0 ≤ D₀) (hdiv : ∀ j : ℕ, j ≤ s.J → (j.divisors.card : ℝ)^2 ≤ D₀)
    (K : ℕ) (hk : (m:ℝ) * (s.P * L⁻¹) ≤ K) (ε : ℝ) (hε : 0 < ε) :
    ((S.card:ℝ) / (m:ℝ)^2)^3 ≤
      D₀ * 3 / T + ((s.P:ℝ)+1) * ((2*(K:ℝ)+1)*(2*K+1)) * s.err L +
      ((s.J:ℝ)⁻¹ + (s.M:ℝ)⁻¹ + (ε + s.err2 L / ε)) := by
  have he : 0 ≤ s.err L := by
    unfold err noiseErr
    have := s.ea_pos;have := hp.l; positivity
  have hm' : s.B*s.M < m := by omega
  have hpm : s.P < m := (Nat.le_mul_of_pos_right _ s.c).trans_lt
    ((Nat.le_mul_of_pos_right _ s.m).trans_lt hm')
  have h1 := s.pred_lower hp (ind_bd m S) R₀ hr T D₀ ht hr' hL hdiv
  rw [ind_avg hg hm',mul_comm T, ← le_div_iff₀ (by linarith : 0 < T)] at h1
  have h2 := form_est (ind_bd m S) (majors m s.P L⁻¹) (s.predK L) (s.smoothK L)
    (s.err L) he (s.point_compare hp)
  have hc := major_card s.P K L⁻¹ (by have := hp.l;positivity) hpm hk
  have h3 := s.smooth_est (ind_bd m S) (s.avoid hp hg hm hf) hp ε hε
  have hu : ((majors m s.P L⁻¹).card:ℝ) ≤
      ((s.P:ℝ)+1) * ((2*(K:ℝ)+1)*(2*K+1)) := by exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_right hu he]

end Data

-- 固定各尺度。最后得到归一化密度的三次方至多为 3000 / k^5。
def scale (k : ℕ) (hk : 0 < k) : Data where
  P := k^24
  C := k^1076
  H := k^200
  D := k^600
  M := k^1400
  J := k^200
  p := by positivity
  c := by positivity
  h := by positivity
  d := by positivity
  m := by positivity
  j := by positivity

section
variable {k : ℕ} (hk : 0 < k)

lemma scale_A : (scale k hk).A = k^800 := by
  unfold Data.A scale
  exact (pow_add k 200 600).symm

lemma scale_B : (scale k hk).B = k^1100 := by
  unfold Data.B scale
  exact (pow_add k 24 1076).symm

lemma scale_N : (scale k hk).B * (scale k hk).M = k^2500 := by
  rw [scale_B]
  exact (pow_add k 1100 1400).symm

lemma scale_R : (scale k hk).R = 2*k^224 := by
  change 2*k^200*k^24 = _
  rw [mul_assoc,← pow_add]

lemma scale_ea : (scale k hk).ea = ((k:ℝ)^1800)⁻¹ := by
  have h : 0 < (k:ℝ) := by exact_mod_cast hk
  simp only [Data.ea,scale,Nat.cast_pow]
  field_simp

lemma scale_eb : (scale k hk).eb = ((k:ℝ)^2452)⁻¹ := by
  have h : 0 < (k:ℝ) := by exact_mod_cast hk
  simp only [Data.eb,scale,Nat.cast_pow]
  field_simp

lemma scale_err2 : (scale k hk).err2 ((k:ℝ)^2446) = 4/(k:ℝ)^12 + 3/(k:ℝ)^24 := by
  have h : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [Data.err2,scale_eb]
  simp only [scale,Nat.cast_pow]
  congr 1
  field_simp
  <;> ring

lemma scale_err : (scale k hk).err ((k:ℝ)^2446) =
    64/(k:ℝ)^246 + 64/(k:ℝ)^200 + 16/(k:ℝ)^952 + 3/(k:ℝ)^200 + 3/(k:ℝ)^200 := by
  have h : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [Data.err,Data.noiseErr,scale_A,scale_R,scale_ea]
  simp only [scale,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  <;> ring
end

lemma pw {k : ℝ} (hk : 128 ≤ k) {a b : ℕ} (h : a < b) :
    128 * k^a ≤ k^b := by
  refine (mul_le_mul_of_nonneg_right hk (pow_nonneg (by linarith) a)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) h

lemma scale_params {k : ℕ} (hk : 0 < k) (hb : 128 ≤ k) :
    Data.Params (scale k hk) ((k:ℝ)^2446) := by
  have h : (128:ℝ) ≤ k := by exact_mod_cast hb
  have h1 : (1:ℝ) ≤ k := by linarith
  have h0 : 0 < (k:ℝ) := by linarith
  constructor
  · positivity
  · rw [scale_A,scale_B]
    exact Nat.pow_le_pow_right hk (by decide)
  · rw [scale_B]
    exact Nat.pow_le_pow_right hk (by decide : 200 ≤ 1100)
  · rw [scale_R,scale_B,scale_ea]
    push_cast
    rw [← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [pw h (show 1548 < 1549 by decide),pw h (show 1549 < 1800 by decide),pow_pos h0 1548]
  · rw [scale_ea]
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide))
  · rw [scale_eb]
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide))
  · rw [scale_A]
    simp only [scale,Nat.cast_pow,← pow_add]
    change (k:ℝ)^1000 ≤ (k:ℝ)^1400/2
    linarith [pw h (show 1000 < 1400 by decide),pow_pos h0 1000]
  · rw [scale_B]
    simp only [scale,Nat.cast_pow,← pow_add]
    change (k:ℝ)^1124 ≤ (k:ℝ)^1400/2
    linarith [pw h (show 1124 < 1400 by decide),pow_pos h0 1124]

lemma divK {C k : ℕ} (hc : C ≤ k) (h : ∀ n : ℕ, n.divisors.card ^ 402 ≤ C*n)
    (n : ℕ) (hn : n ≤ k^200) : (n.divisors.card : ℝ)^2 ≤ k := by
  have he : (n.divisors.card^2)^201 ≤ k^201 := by
    rw [← pow_mul]
    exact (h n).trans ((Nat.mul_le_mul hc hn).trans_eq (pow_succ' k 200).symm)
  have h1 : n.divisors.card^2 ≤ k := by
    by_contra! ht
    exact (Nat.pow_lt_pow_left ht (by decide : 201 ≠ 0)).not_ge he
  exact_mod_cast h1

lemma scale_card {k m : ℕ} (hk : 0 < k) (h : 128 ≤ k) (hm : m ≤ 64*k^2500) :
    (m:ℝ)*((scale k hk).P * ((k:ℝ)^2446)⁻¹) ≤ ↑(k^79:ℕ) := by
  have h' : (128:ℝ) ≤ k := by exact_mod_cast h
  have h0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hm' : (m:ℝ) ≤ 64*(k:ℝ)^2500 := by exact_mod_cast hm
  simp only [scale,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right hm' (by positivity)).trans ?_
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith [pw h' (show 2524 < 2525 by decide), pow_pos h0 2524]

set_option maxHeartbeats 600000 in
lemma final_est (x : ℝ) (hx : 1 ≤ x) :
    x*3/x^6 + (x^24+1)*((2*x^79+1)*(2*x^79+1)) *
      (64/x^246 + 64/x^200 + 16/x^952 + 3/x^200 + 3/x^200) +
    ((x^200)⁻¹ + (x^1400)⁻¹ + ((x^5)⁻¹ + (4/x^12 + 3/x^24)/(x^5)⁻¹)) ≤ 3000/x^5 := by
  have h : 0 < x := by linarith
  have hp (a b : ℕ) (hab : a ≤ b) : 1/x^b ≤ 1/x^a :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hx hab)
  have hdiv (c : ℝ) (hc : 0 ≤ c) (a b : ℕ) (hab : a ≤ b) : c/x^b ≤ c/x^a :=
    div_le_div_of_nonneg_left hc (by positivity) (pow_le_pow_right₀ hx hab)
  have hq : (x^24+1)*((2*x^79+1)*(2*x^79+1)) ≤ 18*x^182 := by
    calc
      _ ≤ (2*x^24) * ((3*x^79)*(3*x^79)) :=
        mul_le_mul (by linarith [one_le_pow₀ hx (n := 24)])
          (mul_self_le_mul_self (by positivity) (by linarith [one_le_pow₀ hx (n := 79)]))
          (by positivity) (by positivity)
      _ = _ := by ring
  have hp' : 64/x^246 + 64/x^200 + 16/x^952 + 3/x^200 + 3/x^200 ≤ 150/x^200 := by
    have h1 := hdiv 64 (by norm_num) 200 246 (by decide)
    have h2 := hdiv 16 (by norm_num) 200 952 (by decide)
    simp only [div_eq_mul_inv] at h1 h2 ⊢
    linarith
  have he : 18*x^182 * (150/x^200) ≤ 2700/x^5 := by
    calc
      _ = 2700/x^18 := by field_simp <;> ring
      _ ≤ _ := hdiv 2700 (by norm_num) 5 18 (by decide)
  have hb := (mul_le_mul hq hp' (by positivity) (by positivity)).trans he
  have hr : 4/x^12 + 3/x^24 ≤ 7/x^12 := by
    have := hdiv 3 (by norm_num) 12 24 (by decide)
    simp only [div_eq_mul_inv] at this ⊢
    linarith
  have hv : (4/x^12 + 3/x^24)/(x^5)⁻¹ ≤ 7/x^5 := by
    refine (div_le_div_of_nonneg_right hr (by positivity : 0 ≤ (x^5)⁻¹)).trans ?_
    calc
      _ = 7/x^7 := by field_simp <;> ring
      _ ≤ _ := hdiv 7 (by norm_num) 5 7 (by decide)
  have hw : x*3/x^6 = 3/x^5 := by field_simp <;> ring
  have h1 := hp 5 200 (by decide)
  have h2 := hp 5 1400 (by decide)
  rw [hw]
  simp only [div_eq_mul_inv,one_mul] at h1 h2 hb hv ⊢
  linarith [show 0 < (x^5)⁻¹ by positivity]

lemma scale_upper {C k : ℕ} (hc : C ≤ k) (h : ∀ n : ℕ, n.divisors.card ^ 402 ≤ C*n)
    (hk : 0 < k) (hb : 128 ≤ k) {m : ℕ} [Fact m.Prime]
    (hm : 32*k^2500 < m) (hm' : m ≤ 64*k^2500)
    {S : Finset Z} (hg : grid (k^2500) S) (hf : IsoscelesFree S) :
    ((S.card:ℝ)/(m:ℝ)^2)^3 ≤ 3000/(k:ℝ)^5 := by
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have H := (scale k hk).density_bound (scale_params hk hb) (m := m) (S := S)
    (by rw [scale_N]; exact hg) (by rw [scale_N]; exact hm) hf
    (k^12) (pow_add k 12 12).symm ((k:ℝ)^6) k (one_le_pow₀ h1)
    (by rw [Nat.cast_pow,← pow_mul]) (by positivity)
    (divK hc h) (k^79) (scale_card hk hb hm') ((k:ℝ)^5)⁻¹ (by positivity)
  rw [scale_err,scale_err2] at H
  simp only [scale,Nat.cast_pow] at H
  exact H.trans (final_est _ h1)

lemma incompatible {k m n : ℕ} (hk : 1000000000000 ≤ k) (hm : 0 < m)
    (hm' : m ≤ 64*k^2500) (hn : k^4999 ≤ n) :
    ¬ (((n:ℝ)/(m:ℝ)^2)^3 ≤ 3000/(k:ℝ)^5) := by
  have hx : (1000000000000:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 < (k:ℝ) := by linarith
  have h1 : 1/(4096*(k:ℝ)) ≤ (n:ℝ)/(m:ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ (64*(k:ℝ)^2500)^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm') _
      _ = (k:ℝ)^4999 * (4096*k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  apply not_le_of_gt
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) h1 3)
  rw [div_pow,one_pow,div_lt_div_iff₀ (by positivity) (by positivity)]
  have he : (3000:ℝ)*4096^3 < (k:ℝ)^2 := by nlinarith
  convert mul_lt_mul_of_pos_right he (pow_pos h0 3) using 1 <;> ring

end Grid325127
end

open Grid325127 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325127.main) := by
  intro h
  obtain ⟨N,hN⟩ := h (1/2500) (by norm_num)
  obtain ⟨C,hC⟩ := div_bound 402 (by decide)
  let k := max (max C N) 1000000000000
  have hc : C ≤ k := (le_max_left _ N).trans (le_max_left _ _)
  have hn : N ≤ k := (le_max_right C _).trans (le_max_left _ _)
  have hb : 1000000000000 ≤ k := le_max_right _ _
  have hk : 0 < k := by omega
  obtain ⟨S,hg,hf,hs⟩ := hN (k^2500) (hn.trans (Nat.le_self_pow (by decide) _))
  have he : ((k^2500:ℕ):ℝ) ^ (2 - 1/2500 : ℝ) = (k:ℝ)^4999 := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (k:ℝ) 2500,
      ← Real.rpow_mul (by positivity),
      show (↑(2500:ℕ):ℝ) * (2 - 1/2500) = ↑(4999:ℕ) by norm_num, Real.rpow_natCast]
  rw [he] at hs
  have hs' : k^4999 ≤ S.card := by exact_mod_cast hs
  obtain ⟨m,hm,h1,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (32*k^2500) (by positivity)
  haveI : Fact m.Prime := ⟨hm⟩
  have h3 : m ≤ 64*k^2500 := by rw [← mul_assoc] at h2; exact h2
  exact incompatible hb hm.pos h3 hs' (scale_upper hc hC hk (by omega) h1 h3 hg hf)

