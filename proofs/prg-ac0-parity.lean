import OMAStatements.S_prg_ac0_parity
import Mathlib

/-
固定深度 k，令 t = 2 (⌊log₂ m⌋ + 1) + 4。使用 Nisan–Wigderson 生成器，
每个输出位是 t 个不相交奇数长度块的多数值之异或。

* 先用特征 2 的维数论证给出指数相关性界。
* 逐门选择低次逼近，控制所有已处理线路共同的例外集。
* 每个混合分布的相邻差由两个相关性控制。素数域上的多项式图保证
  任意先前的输出位在当前种子块上至多依赖 t 个坐标。
* 种子长度 p² + t 同时编码域大小和轮数。最后 t 位无需使用。
  用有限栈程序实现整个算法，并把每个程序的运行步数转移到 TM2。

数学来源：Chattopadhyay, Hatami, Lee, Lovett, Tal, Viola,
Exponential Correlation Bounds for Polynomials, arXiv:2609.28839v1.

下文特征 2 的相关性界与辅助引理由以下 Apache 2.0 源码裁剪、修改并
适配为只依赖 Mathlib 的版本。多项式设计和数位唯一性证明也参考了
同一库的 ReedSolomon、PolyDesignNW 与 Radix.Digit。
https://github.com/cslib-community/cslib-frontier
CslibFrontier.Foundations.BooleanAnalysis.{PolynomialCorrelation,LowDegree}
CslibFrontier.Foundations.Data.{BitString,Finset.ApplyUpdate,Nat.Choose.Central}
CslibFrontier.Foundations.{Combinatorics.CentralBinomial,LinearAlgebra.Interpolation}

Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Copyright (c) 2026 Aviv Bar Natan, Edward Lockhart. All rights reserved.
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
noncomputable section
open Finset
open scoped BigOperators
namespace Cslib
abbrev BitString (n : ℕ) := Fin n → Bool
abbrev BooleanFunction (n : ℕ) := BitString n → Bool
namespace BitString
theorem card (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by
  simp [BitString]
section BitVal

variable (R : Type*) [Zero R] [One R]

def bitVal (b : Bool) : R :=
  if b then 1 else 0

variable {R}

@[simp] theorem bitVal_true : bitVal R true = 1 := rfl

@[simp] theorem bitVal_false : bitVal R false = 0 := rfl

theorem map_bitVal {A B : Type*} [NonAssocSemiring A] [NonAssocSemiring B]
    (h : A →+* B) (b : Bool) : h (bitVal A b) = bitVal B b := by
  cases b <;> simp

end BitVal

section BitValRing

variable {R : Type*} [CommRing R]

theorem bitVal_pow (b : Bool) {k : ℕ} (hk : k ≠ 0) : bitVal R b ^ k = bitVal R b := by
  cases b <;> simp [bitVal, hk]

theorem bitVal_not (b : Bool) : bitVal R (!b) = 1 - bitVal R b := by
  cases b <;> simp [bitVal]

end BitValRing

def signVal (b : Bool) : ℝ :=
  if b then -1 else 1

@[simp] theorem signVal_false : signVal false = 1 := rfl

@[simp] theorem signVal_true : signVal true = -1 := rfl

@[simp] theorem signVal_not (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> simp

theorem signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> simp

@[simp] theorem abs_signVal (b : Bool) : |signVal b| = 1 := by
  cases b <;> simp

theorem signVal_mul_le_abs (b : Bool) (a : ℝ) : signVal b * a ≤ |a| :=
  (le_abs_self _).trans_eq (by rw [abs_mul, abs_signVal, one_mul])

theorem signVal_mul_signVal (a b : Bool) : signVal a * signVal b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> simp

@[simp] theorem signVal_xor (a b : Bool) : signVal (a ^^ b) = signVal a * signVal b := by
  cases a <;> cases b <;> simp

section
variable {ι : Type*} [Fintype ι]

def weight (x : ι → Bool) : ℕ :=
  #{i | x i = true}

theorem weight_eq_sum_toNat (x : ι → Bool) : weight x = ∑ i, (x i).toNat := by
  rw [weight, card_filter]
  exact sum_congr rfl fun i _ => by cases x i <;> rfl

theorem weight_not_add (x : ι → Bool) :
    weight (fun i => !x i) + weight x = Fintype.card ι := by
  rw [weight, weight, add_comm]
  simpa using card_filter_add_card_filter_not (s := univ) (fun i => x i = true)

theorem weight_not (x : ι → Bool) : weight (fun i => !x i) = Fintype.card ι - weight x := by
  have := weight_not_add x
  omega

end
def majority (n : ℕ) : BooleanFunction n := fun x => decide ((n+1)/2 ≤ weight x)
theorem majority_eq_true_iff {n : ℕ} {x : BitString n} :
    majority n x = true ↔ (n + 1) / 2 ≤ weight x := decide_eq_true_iff
def block {m k : ℕ} (x : BitString (m * k)) (i : Fin m) : BitString k :=
  fun j => x (finProdFinEquiv (i, j))
section
variable {ι : Type*}
def parityOn (s : Finset ι) (x : ι → Bool) : Bool :=
  decide (#{i ∈ s | x i = true} % 2 = 1)
def parity (n : ℕ) : BooleanFunction n := parityOn univ
@[simp] theorem parityOn_empty (x : ι → Bool) : parityOn ∅ x = false := by simp [parityOn]
theorem parityOn_insert [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∉ s) (x : ι → Bool) :
    parityOn (insert i s) x = (x i ^^ parityOn s x) := by
  have hni : i ∉ s.filter (fun j => x j = true) := by simp [hi]
  cases h : x i
  · simp [parityOn, filter_insert, h]
  · simp only [parityOn, filter_insert, h, if_true, card_insert_of_notMem hni, Bool.true_xor]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
end
theorem expect_signVal_mul_signVal {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : (ι → Bool) → Bool) :
    𝔼 x, signVal (f x) * signVal (g x) = 1 - 2 * hammingDist f g / 2 ^ Fintype.card ι := by
  have h (x : ι → Bool) : signVal (f x) * signVal (g x) =
      1 - 2 * (if f x ≠ g x then (1 : ℝ) else 0) := by
    cases f x <;> cases g x <;> norm_num [signVal]
  simp only [expect_eq_sum_div_card, h, sum_sub_distrib, ← mul_sum, sum_boole,
    sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fun, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat, hammingDist, sub_div, div_self (pow_ne_zero _ (two_ne_zero : (2 : ℝ) ≠ 0))]
variable (R : Type*) [CommRing R] {ι : Type*}

def monomial (S : Finset ι) (x : ι → Bool) : R :=
  ∏ i ∈ S, bitVal R (x i)

variable (ι) in

def lowDegree (D : ℕ) : Submodule R ((ι → Bool) → R) :=
  Submodule.span R (monomial R '' {S | #S ≤ D})

variable {R}

theorem monomial_apply (S : Finset ι) (x : ι → Bool) :
    monomial R S x = if ∀ i ∈ S, x i = true then 1 else 0 := by
  unfold monomial bitVal
  rw [prod_boole]

theorem monomial_mul [DecidableEq ι] (S T : Finset ι) :
    monomial R S * monomial R T = monomial R (S ∪ T) := by
  funext x
  simp only [Pi.mul_apply, monomial_apply, mem_union, or_imp, forall_and]
  split_ifs <;> simp_all

@[simp] theorem monomial_empty : monomial R (∅ : Finset ι) = 1 :=
  funext fun _ => by simp [monomial]

theorem monomial_singleton (i : ι) : monomial R {i} = fun x => bitVal R (x i) :=
  funext fun _ => by simp [monomial]

theorem monomial_mem_lowDegree {S : Finset ι} {D : ℕ} (hS : #S ≤ D) :
    monomial R S ∈ lowDegree R ι D :=
  Submodule.subset_span ⟨S, hS, rfl⟩

theorem lowDegree_mono {D E : ℕ} (hDE : D ≤ E) : lowDegree R ι D ≤ lowDegree R ι E :=
  Submodule.span_mono (Set.image_mono fun _ hS => le_trans hS hDE)

theorem one_mem_lowDegree (D : ℕ) : (1 : (ι → Bool) → R) ∈ lowDegree R ι D :=
  monomial_empty (R := R) (ι := ι) ▸ monomial_mem_lowDegree (Nat.zero_le D)

theorem const_mem_lowDegree (D : ℕ) (c : R) : (fun _ : ι → Bool => c) ∈ lowDegree R ι D :=
  (show c • (1 : (ι → Bool) → R) = fun _ => c from funext fun _ => by simp) ▸
    Submodule.smul_mem _ c (one_mem_lowDegree (R := R) (ι := ι) D)

theorem bitVal_mem_lowDegree (i : ι) :
    (fun x : ι → Bool => bitVal R (x i)) ∈ lowDegree R ι 1 :=
  monomial_singleton (R := R) i ▸ monomial_mem_lowDegree (by simp)

theorem span_monomial_mul_le [DecidableEq ι] {𝒜 ℬ 𝒞 : Set (Finset ι)}
    (h : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, A ∪ B ∈ 𝒞) :
    Submodule.span R (monomial R '' 𝒜) * Submodule.span R (monomial R '' ℬ) ≤
      Submodule.span R (monomial R '' 𝒞) := by
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨A ∪ B, h A hA B hB, (monomial_mul A B).symm⟩

theorem lowDegree_mul_le (a b : ℕ) :
    lowDegree R ι a * lowDegree R ι b ≤ lowDegree R ι (a + b) := by
  classical
  exact span_monomial_mul_le fun S hS T hT => (card_union_le S T).trans (Nat.add_le_add hS hT)

theorem mul_mem_lowDegree {a b : ℕ} {f g : (ι → Bool) → R} (hf : f ∈ lowDegree R ι a)
    (hg : g ∈ lowDegree R ι b) : f * g ∈ lowDegree R ι (a + b) :=
  lowDegree_mul_le a b (Submodule.mul_mem_mul hf hg)

theorem pow_mem_lowDegree {a : ℕ} {f : (ι → Bool) → R} (hf : f ∈ lowDegree R ι a) (k : ℕ) :
    f ^ k ∈ lowDegree R ι (k * a) := by
  induction k with
  | zero => simpa using one_mem_lowDegree (R := R) (ι := ι) 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_lowDegree ih hf

theorem prod_mem_lowDegree_sum {α : Type*} (s : Finset α) {d : α → ℕ}
    {f : α → (ι → Bool) → R} (hf : ∀ i ∈ s, f i ∈ lowDegree R ι (d i)) :
    ∏ i ∈ s, f i ∈ lowDegree R ι (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_lowDegree (R := R) (ι := ι) 0
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact mul_mem_lowDegree (hf i (mem_insert_self i s))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem prod_mem_lowDegree {α : Type*} (s : Finset α) {a : ℕ} {f : α → (ι → Bool) → R}
    (hf : ∀ i ∈ s, f i ∈ lowDegree R ι a) : ∏ i ∈ s, f i ∈ lowDegree R ι (#s * a) := by
  simpa using prod_mem_lowDegree_sum s (d := fun _ => a) hf

theorem sum_mem_lowDegree {α : Type*} (s : Finset α) {a : ℕ} {f : α → (ι → Bool) → R}
    (hf : ∀ i ∈ s, f i ∈ lowDegree R ι a) : ∑ i ∈ s, f i ∈ lowDegree R ι a :=
  Submodule.sum_mem _ hf

theorem one_sub_mem_lowDegree {a : ℕ} {f : (ι → Bool) → R} (hf : f ∈ lowDegree R ι a) :
    1 - f ∈ lowDegree R ι a :=
  Submodule.sub_mem _ (one_mem_lowDegree a) hf

theorem comp_not_mem_lowDegree {D : ℕ} {f : (ι → Bool) → R} (hf : f ∈ lowDegree R ι D) :
    (fun x => f fun i => !x i) ∈ lowDegree R ι D := by
  refine (Submodule.span_le.2 ?_ : lowDegree R ι D ≤
    (lowDegree R ι D).comap (LinearMap.funLeft R R fun (x : ι → Bool) i => !x i)) hf
  rintro _ ⟨S, hS, rfl⟩
  change (fun x : ι → Bool => monomial R S fun i => !x i) ∈ lowDegree R ι D
  exact (show (fun x : ι → Bool => monomial R S fun i => !x i) =
      ∏ i ∈ S, (1 - fun x : ι → Bool => bitVal R (x i)) from
    funext fun _ => by simp [monomial, Finset.prod_apply, bitVal_not]).symm ▸
    lowDegree_mono (by simpa using hS)
      (prod_mem_lowDegree S fun i _ => one_sub_mem_lowDegree (bitVal_mem_lowDegree i))

variable [Fintype ι]

theorem mem_lowDegree_self (f : (ι → Bool) → R) : f ∈ lowDegree R ι (Fintype.card ι) := by
  classical
  have hf : f = ∑ a, f a • fun x : ι → Bool => ∏ i, if a i then bitVal R (x i)
      else 1 - bitVal R (x i) := funext fun x => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x (fun a _ hax => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hax
      rw [Finset.prod_eq_zero (mem_univ i)
        (by cases ha : a i <;> cases hx : x i <;> simp_all [bitVal]), mul_zero]) (by simp),
      Finset.prod_eq_one fun i _ => by cases x i <;> simp [bitVal], mul_one]
  rw [hf]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
  simpa [card_univ, Finset.prod_fn] using prod_mem_lowDegree (R := R) (ι := ι) (a := 1) univ
    (f := fun i x => if a i then bitVal R (x i) else 1 - bitVal R (x i)) fun i _ => by
      split_ifs
      · exact bitVal_mem_lowDegree i
      · exact one_sub_mem_lowDegree (bitVal_mem_lowDegree i)

end BitString
end Cslib
namespace Cslib.LinearAlgebra

open Finset

theorem card_le_of_forall_exists_mem_span_eq {α ι K : Type*} [Field K]
    (G : Finset α) (s : Finset ι) (v : ι → α → K)
    (h : ∀ f : α → K, ∃ g ∈ Submodule.span K (v '' s), ∀ x ∈ G, g x = f x) : #G ≤ #s := by
  classical
  rw [← coe_image] at h
  -- 限制到 G 的线性映射是满射。
  let restrict := (LinearMap.funLeft K K ((↑) : G → α)).comp
    (Submodule.span K (s.image v : Set (α → K))).subtype
  have hsurj : Function.Surjective restrict := fun g => by
    obtain ⟨p, hp, hpx⟩ := h fun x => if hx : x ∈ G then g ⟨x, hx⟩ else 0
    exact ⟨⟨p, hp⟩, funext fun x => (by simpa using hpx x.val x.property : p x.val = g x)⟩
  calc
    #G = Module.finrank K (G → K) := by simp
    _ ≤ _ := LinearMap.finrank_le_finrank_of_surjective hsurj
    _ ≤ #(s.image v) := finrank_span_finset_le_card _
    _ ≤ #s := card_image_le

end Cslib.LinearAlgebra

namespace Finset
theorem prod_apply_update_of_mem {ι M : Type*} {α : ι → Type*} [CommMonoid M] [DecidableEq ι]
    {s : Finset ι} {i : ι} (hi : i ∈ s) (g : ∀ j, α j → M) (f : ∀ j, α j) (b : α i) :
    ∏ j ∈ s, g j (Function.update f i b j) = g i b * ∏ j ∈ s.erase i, g j (f j) := by
  rw [← mul_prod_erase s _ hi, Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

theorem sum_apply_update_of_mem {ι M : Type*} {α : ι → Type*} [AddCommMonoid M] [DecidableEq ι]
    {s : Finset ι} {i : ι} (hi : i ∈ s) (g : ∀ j, α j → M) (f : ∀ j, α j) (b : α i) :
    ∑ j ∈ s, g j (Function.update f i b j) = g i b + ∑ j ∈ s.erase i, g j (f j) := by
  rw [← add_sum_erase s _ hi, Function.update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

end Finset
namespace Nat

theorem centralBinom_sq_mul_le (n : ℕ) : n.centralBinom ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    refine Nat.le_of_mul_le_mul_left (c := (n + 1) ^ 2) ?_ (by positivity)
    calc (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (2 * (n + 1) + 1))
        = ((n + 1) * (n + 1).centralBinom) ^ 2 * (2 * n + 3) := by ring
      _ = 4 * (2 * n + 1) * n.centralBinom ^ 2 * ((2 * n + 1) * (2 * n + 3)) := by rw [h]; ring
      _ ≤ 4 * (2 * n + 1) * n.centralBinom ^ 2 * (4 * (n + 1) ^ 2) :=
          Nat.mul_le_mul_left _ (by nlinarith)
      _ = 16 * (n + 1) ^ 2 * (n.centralBinom ^ 2 * (2 * n + 1)) := by ring
      _ ≤ 16 * (n + 1) ^ 2 * 16 ^ n := Nat.mul_le_mul_left _ ih
      _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by ring

end Nat
namespace Cslib
theorem choose_half_sq_mul_le (n : ℕ) :
    n.choose (n / 2) ^ 2 * (n + 1) ≤ 4 ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [Nat.mul_div_right _ zero_lt_two, ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
    simpa using Nat.centralBinom_sq_mul_le m
  · have hcentral := Nat.centralBinom_sq_mul_le (m + 1)
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.mul_succ 2 m, Nat.choose_succ_succ',
      Nat.choose_symm_half, ← two_mul, show (16 : ℕ) = 4 ^ 2 by rfl, ← pow_mul,
      Nat.mul_succ 2 m, pow_succ' 4] at hcentral
    rw [show (2 * m + 1) / 2 = m by omega]
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ hcentral) (by decide : 0 < 4)
    rw [mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

theorem two_mul_card_small_le (n : ℕ) :
    2 * (univ.filter fun S : Finset (Fin n) => 2 * S.card < n).card ≤ 2 ^ n := by
  set A := univ.filter fun S : Finset (Fin n) => 2 * S.card < n
  have hdisj : Disjoint A (A.map ⟨(·ᶜ), compl_injective⟩) := disjoint_right.2 fun _ h => by
    obtain ⟨T, hT, rfl⟩ := mem_map.1 h
    simp only [A, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk] at hT ⊢

    have he := Finset.card_compl T
    simp only [Fintype.card_fin] at he
    omega
  have hh := (card_le_univ (A ∪ A.map ⟨(·ᶜ), compl_injective⟩))
  rw [card_union_of_disjoint hdisj, card_map] at hh
  simpa [two_mul, A] using hh
end Cslib
namespace Cslib.BitString

open Finset
open scoped BigOperators

def xorMajority (k ℓ : ℕ) : BooleanFunction (k * ℓ) :=
  fun x => parity k fun i => majority ℓ (block x i)

section Interpolation

variable {R : Type*} [CommRing R] {n : ℕ}

theorem exists_mem_lowDegree_forall_weight_le_eq (D : ℕ) (f : BitString n → R) :
    ∃ q ∈ lowDegree R (Fin n) D, ∀ x, weight x ≤ D → q x = f x :=
  Submodule.span_induction (s := monomial R '' {S | #S ≤ Fintype.card (Fin n)})
    (p := fun f _ => ∃ q ∈ lowDegree R (Fin n) D, ∀ x, weight x ≤ D → q x = f x)
    (fun _ ⟨S, _, hS⟩ => hS ▸ if h : #S ≤ D then
      ⟨monomial R S, monomial_mem_lowDegree h, fun _ _ => rfl⟩
    else ⟨0, zero_mem _, fun x hx => by
      rw [Pi.zero_apply, monomial_apply, if_neg fun h' =>
        h ((card_le_card fun i hi => by simpa using h' i hi).trans hx)]⟩)
    ⟨0, zero_mem _, fun _ _ => rfl⟩
    (fun _ _ _ _ ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩ =>
      ⟨p + q, add_mem hp hq, fun x hx => by simp [hpx x hx, hqx x hx]⟩)
    (fun c _ _ ⟨p, hp, hpx⟩ =>
      ⟨c • p, Submodule.smul_mem _ c hp, fun x hx => by simp [hpx x hx]⟩)
    (mem_lowDegree_self f)

theorem exists_eq_add_majority_mul {m : ℕ} (f : BitString (2 * m + 1) → R) :
    ∃ q ∈ lowDegree R (Fin (2 * m + 1)) m, ∃ r ∈ lowDegree R (Fin (2 * m + 1)) m,
      ∀ x, f x = q x + bitVal R (majority (2 * m + 1) x) * r x := by
  obtain ⟨q, hq, hqf⟩ := exists_mem_lowDegree_forall_weight_le_eq m f
  obtain ⟨r, hr, hrf⟩ := exists_mem_lowDegree_forall_weight_le_eq m
    fun x => f (fun i => !x i) - q (fun i => !x i)
  refine ⟨q, hq, _, comp_not_mem_lowDegree hr, fun x => ?_⟩
  by_cases hx : weight x ≤ m
  · simp [Bool.eq_false_iff.2 ((majority_eq_true_iff (n := 2 * m + 1) (x := x)).not.2 (by omega)),
      hqf x hx]
  · have hnot := weight_not x
    simp only [Fintype.card_fin] at hnot
    simp only [(majority_eq_true_iff (n := 2 * m + 1) (x := x)).2 (by omega), bitVal_true, one_mul,
      hrf (fun i => !x i) (by omega), Bool.not_not]
    ring

end Interpolation

section Counting

variable {α : Type*} {k : ℕ}

def FirstFlagUnset (g : α → Prop) (a : Fin k → α × Bool) : Prop :=
  ∀ i, g (a i).1 → (∀ j < i, ¬g (a j).1) → (a i).2 = false

instance (g : α → Prop) [DecidablePred g] :
    DecidablePred (FirstFlagUnset (k := k) g) :=
  fun a => inferInstanceAs (Decidable (∀ i, g (a i).1 → (∀ j < i, ¬g (a j).1) → (a i).2 = false))

private def flipFirst (g : α → Prop) [DecidablePred g] (a : Fin k → α × Bool) (i : Fin k) :
    α × Bool :=
  if g (a i).1 ∧ ∀ j < i, ¬g (a j).1 then ((a i).1, !(a i).2) else a i

variable {g : α → Prop} [DecidablePred g]

private theorem fst_flipFirst (a : Fin k → α × Bool) (i : Fin k) :
    (flipFirst g a i).1 = (a i).1 := by
  unfold flipFirst
  split_ifs <;> rfl

private theorem flipFirst_flipFirst (a : Fin k → α × Bool) : flipFirst g (flipFirst g a) = a :=
  funext fun i => by
    nth_rw 1 [flipFirst]
    simp only [fst_flipFirst]
    unfold flipFirst
    split_ifs <;> simp

private theorem eq_of_forall_lt_not {p : Fin k → Prop} {i j : Fin k} (hi : p i)
    (hmi : ∀ t < i, ¬p t) (hj : p j) (hmj : ∀ t < j, ¬p t) : i = j := by
  obtain h | rfl | h := lt_trichotomy i j
  exacts [absurd hi (hmj i h), rfl, absurd hj (hmi j h)]

omit [DecidablePred g] in
theorem firstFlagUnset_iff {a : Fin k → α × Bool} {i : Fin k} (hi : g (a i).1)
    (hmi : ∀ j < i, ¬g (a j).1) : FirstFlagUnset g a ↔ (a i).2 = false :=
  ⟨fun h => h i hi hmi, fun h _ hj hmj => eq_of_forall_lt_not hi hmi hj hmj ▸ h⟩

private theorem ite_firstFlagUnset_add_flipFirst (a : Fin k → α × Bool) :
    ((if FirstFlagUnset g a then 1 else 0) +
      if FirstFlagUnset g (flipFirst g a) then 1 else 0) =
      1 + if ∀ i, ¬g (a i).1 then 1 else 0 := by
  by_cases h : ∃ i, g (a i).1
  · have hi := Fin.find_spec h
    have hmi : ∀ j < Fin.find _ h, ¬g (a j).1 := fun _ => Fin.find_min h
    have e₁ := firstFlagUnset_iff hi hmi
    have e₂ := firstFlagUnset_iff ((fst_flipFirst (g := g) a _).symm ▸ hi)
      fun j hj => (fst_flipFirst (g := g) a j).symm ▸ hmi j hj
    rw [flipFirst, if_pos ⟨hi, hmi⟩] at e₂
    cases hb : (a (Fin.find _ h)).2 <;> simp_all
  · simp [FirstFlagUnset, fst_flipFirst, not_exists.1 h]

theorem two_mul_card_filter_firstFlagUnset (S : Finset α) (k : ℕ) :
    2 * #{a ∈ Fintype.piFinset fun _ : Fin k => S ×ˢ (univ : Finset Bool) | FirstFlagUnset g a} =
      (2 * #S) ^ k + (2 * #{A ∈ S | ¬g A}) ^ k := by
  set P := Fintype.piFinset fun _ : Fin k => S ×ˢ (univ : Finset Bool)
  have hP (a : Fin k → α × Bool) : flipFirst g a ∈ P ↔ a ∈ P := by
    simp only [P, Fintype.mem_piFinset, mem_product, mem_univ, and_true, fst_flipFirst]
  have hflip : #{a ∈ P | FirstFlagUnset g (flipFirst g a)} = #{a ∈ P | FirstFlagUnset g a} :=
    card_nbij' (flipFirst g) (flipFirst g)
      (fun a ha => by simpa [hP] using ha)
      (fun a ha => by simpa [hP, flipFirst_flipFirst] using ha)
      (fun a _ => flipFirst_flipFirst a) (fun a _ => flipFirst_flipFirst a)
  have hsum := sum_congr (s₁ := P) rfl fun a _ => ite_firstFlagUnset_add_flipFirst (g := g) a
  simp only [sum_add_distrib, ← card_filter, hflip, sum_const, smul_eq_mul, mul_one] at hsum
  have hnone : {a ∈ P | ∀ i, ¬g (a i).1} =
      Fintype.piFinset fun _ : Fin k => {A ∈ S | ¬g A} ×ˢ (univ : Finset Bool) := by
    ext a
    simp only [P, mem_filter, Fintype.mem_piFinset, mem_product, mem_univ, and_true, ← forall_and]
  rw [two_mul, hsum, hnone]
  simp [P, Fintype.card_piFinset, mul_comm]

end Counting

section Blocks

variable {F : Type*} [Field F] {k m : ℕ}

def agreeSubmodule {R : Type*} [Semiring R] {n : ℕ} (E : Finset (BitString n))
    (V : Submodule R (BitString n → R)) :
    Submodule R (BitString n → R) where
  carrier := {f | ∃ g ∈ V, ∀ x ∈ E, g x = f x}
  add_mem' := fun ⟨g, hg, hgx⟩ ⟨g', hg', hgx'⟩ =>
    ⟨g + g', add_mem hg hg', fun x hx => by simp [hgx x hx, hgx' x hx]⟩
  zero_mem' := ⟨0, zero_mem _, fun _ _ => rfl⟩
  smul_mem' := fun c _ ⟨g, hg, hgx⟩ =>
    ⟨c • g, Submodule.smul_mem _ c hg, fun x hx => by simp [hgx x hx]⟩

private def majVal (y : BitString (2 * m + 1)) : F :=
  bitVal F (majority (2 * m + 1) y)

private def atom (c : Finset (Fin (2 * m + 1)) × Bool) : BitString (2 * m + 1) → F :=
  (if c.2 then majVal else 1) * monomial F c.1

private def atomWeight (m : ℕ) (c : Finset (Fin (2 * m + 1)) × Bool) : ℕ :=
  if c.2 then m + 1 else #c.1

private def atomSpan (F : Type*) [Field F] (m w : ℕ) : Submodule F (BitString (2 * m + 1) → F) :=
  Submodule.span F (atom '' {c | #c.1 ≤ m ∧ atomWeight m c ≤ w})

private def gen (a : Fin k → Finset (Fin (2 * m + 1)) × Bool) (x : BitString (k * (2 * m + 1))) :
    F :=
  ∏ i, atom (a i) (block x i)

private def genWeight (m : ℕ) (a : Fin k → Finset (Fin (2 * m + 1)) × Bool) : ℕ :=
  ∑ i, atomWeight m (a i)

private def genSpan (F : Type*) [Field F] (k m r : ℕ) :
    Submodule F (BitString (k * (2 * m + 1)) → F) :=
  Submodule.span F (gen '' {a | (∀ i, #(a i).1 ≤ m) ∧ genWeight m a ≤ r})

private theorem majVal_mul_atom (c : Finset (Fin (2 * m + 1)) × Bool) :
    (majVal : BitString (2 * m + 1) → F) * atom c = atom (c.1, true) := funext fun y => by
  cases h : c.2 <;> cases hm : majority (2 * m + 1) y <;> simp [atom, majVal, h, hm]

private theorem atom_false (A : Finset (Fin (2 * m + 1))) :
    (atom (A, false) : BitString (2 * m + 1) → F) = monomial F A := by
  simp [atom]

private theorem atomSpan_mono {w w' : ℕ} (h : w ≤ w') : atomSpan F m w ≤ atomSpan F m w' :=
  Submodule.span_mono (Set.image_mono fun _ hc => ⟨hc.1, hc.2.trans h⟩)

private theorem atomSpan_eq_top : atomSpan F m (m + 1) = ⊤ := eq_top_iff.2 fun f _ => by
  obtain ⟨q, hq, r, hr, hf⟩ := exists_eq_add_majority_mul (R := F) f
  have hspan (b : Bool) : lowDegree F (Fin (2 * m + 1)) m ≤
      (atomSpan F m (m + 1)).comap (LinearMap.mulLeft F (if b then majVal else 1)) :=
    Submodule.span_le.2 fun ⦃_⦄ ⟨A, hA, hAx⟩ => hAx ▸ Submodule.subset_span
      ⟨(A, b), ⟨hA, by cases b <;> simp [atomWeight, Nat.le_succ_of_le hA]⟩, rfl⟩
  exact funext hf ▸ add_mem (by simpa using hspan false hq) (hspan true hr)

private theorem bitVal_mul_atom_mem {c : Finset (Fin (2 * m + 1)) × Bool} (hc : #c.1 ≤ m)
    (j : Fin (2 * m + 1)) :
    (fun y : BitString (2 * m + 1) => bitVal F (y j)) * atom c ∈
      atomSpan F m (atomWeight m c + 1) := by
  obtain ⟨A, b⟩ := c
  by_cases h : b = false ∧ #A < m
  · obtain ⟨rfl, hA⟩ := h
    refine Submodule.subset_span
      ⟨(insert j A, false), ⟨(card_insert_le j A).trans hA, card_insert_le j A⟩, ?_⟩
    rw [atom_false, atom_false, ← monomial_singleton, monomial_mul, insert_eq]
  · refine atomSpan_mono ?_ (atomSpan_eq_top (F := F) (m := m) ▸ Submodule.mem_top)
    cases b <;>
      simp only [atomWeight, Bool.false_eq_true, ↓reduceIte, true_and, not_lt] at h ⊢ <;> omega

private theorem gen_update (a : Fin k → Finset (Fin (2 * m + 1)) × Bool) (i : Fin k)
    (c : Finset (Fin (2 * m + 1)) × Bool) (x : BitString (k * (2 * m + 1))) :
    (gen (Function.update a i c) x : F) =
      atom c (block x i) * ∏ j ∈ univ.erase i, atom (a j) (block x j) :=
  prod_apply_update_of_mem (mem_univ i) (fun j y => atom y (block x j)) a c

private theorem genWeight_update (a : Fin k → Finset (Fin (2 * m + 1)) × Bool) (i : Fin k)
    (c : Finset (Fin (2 * m + 1)) × Bool) :
    genWeight m (Function.update a i c) =
      atomWeight m c + ∑ j ∈ univ.erase i, atomWeight m (a j) :=
  sum_apply_update_of_mem (mem_univ i) (fun _ => atomWeight m) a c

private theorem genWeight_eq (a : Fin k → Finset (Fin (2 * m + 1)) × Bool) (i : Fin k) :
    genWeight m a = atomWeight m (a i) + ∑ j ∈ univ.erase i, atomWeight m (a j) :=
  (add_sum_erase univ (fun j => atomWeight m (a j)) (mem_univ i)).symm

private theorem gen_update_true (a : Fin k → Finset (Fin (2 * m + 1)) × Bool) (i : Fin k)
    (x : BitString (k * (2 * m + 1))) :
    (gen (Function.update a i ((a i).1, true)) x : F) = majVal (block x i) * gen a x := by
  rw [gen_update, ← majVal_mul_atom, Pi.mul_apply, mul_assoc, ← gen_update,
    Function.update_eq_self]

private theorem genSpan_mono {r s : ℕ} (h : r ≤ s) : genSpan F k m r ≤ genSpan F k m s :=
  Submodule.span_mono (Set.image_mono fun _ ha => ⟨ha.1, ha.2.trans h⟩)

private theorem comp_block_mul_mem_genSpan {a : Fin k → Finset (Fin (2 * m + 1)) × Bool}
    (ha : ∀ i, #(a i).1 ≤ m) (i : Fin k) {w : ℕ} {f : BitString (2 * m + 1) → F}
    (hf : f ∈ atomSpan F m w) :
    (fun x => f (block x i) * ∏ j ∈ univ.erase i, atom (a j) (block x j)) ∈
      genSpan F k m (w + ∑ j ∈ univ.erase i, atomWeight m (a j)) := by
  let L := LinearMap.mulRight F (fun x => ∏ j ∈ univ.erase i, atom (a j) (block x j)) ∘ₗ
    LinearMap.funLeft F F fun x : BitString (k * (2 * m + 1)) => block x i
  refine (Submodule.span_le.2 ?_ : atomSpan F m w ≤ (genSpan F k m _).comap L) hf
  rintro _ ⟨c, ⟨hc, hcw⟩, rfl⟩
  exact Submodule.subset_span ⟨Function.update a i c,
    ⟨fun j => by by_cases hj : j = i <;> simp [hj, ha, hc],
      genWeight_update a i c ▸ Nat.add_le_add_right hcw _⟩,
    funext fun x => by simp [L, gen_update]⟩

private theorem bitVal_mul_mem_genSpan (v : Fin (k * (2 * m + 1))) {r : ℕ}
    {f : BitString (k * (2 * m + 1)) → F} (hf : f ∈ genSpan F k m r) :
    (fun x => bitVal F (x v)) * f ∈ genSpan F k m (r + 1) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective v
  refine (Submodule.span_le.2 ?_ :
    genSpan F k m r ≤ (genSpan F k m (r + 1)).comap (LinearMap.mulLeft F _)) hf
  rintro _ ⟨a, ⟨ha, har⟩, rfl⟩
  have hmem := comp_block_mul_mem_genSpan ha i (bitVal_mul_atom_mem (F := F) (ha i) j)
  rw [add_right_comm, ← genWeight_eq] at hmem
  refine genSpan_mono (Nat.add_le_add_right har 1) ?_
  simpa only [LinearMap.mulLeft_apply, Pi.mul_def, gen, block,
    ← mul_prod_erase univ _ (mem_univ i), mul_assoc] using hmem

private theorem monomial_mul_mem_genSpan (S : Finset (Fin (k * (2 * m + 1)))) {r : ℕ}
    {f : BitString (k * (2 * m + 1)) → F} (hf : f ∈ genSpan F k m r) :
    monomial F S * f ∈ genSpan F k m (r + #S) := by
  induction S using Finset.induction_on with
  | empty => simpa using hf
  | insert v S hv ih =>
    rw [insert_eq, ← monomial_mul, monomial_singleton, mul_assoc, ← insert_eq,
      card_insert_of_notMem hv, ← add_assoc]
    exact bitVal_mul_mem_genSpan v ih

private theorem mul_mem_genSpan {d r : ℕ} {P f : BitString (k * (2 * m + 1)) → F}
    (hP : P ∈ lowDegree F (Fin (k * (2 * m + 1))) d) (hf : f ∈ genSpan F k m r) :
    P * f ∈ genSpan F k m (r + d) :=
  (Submodule.span_le.2 fun _ ⟨S, hS, hSe⟩ => hSe ▸
    genSpan_mono (Nat.add_le_add_left hS r) (monomial_mul_mem_genSpan S hf) :
      lowDegree F (Fin (k * (2 * m + 1))) d ≤
        (genSpan F k m (r + d)).comap (LinearMap.mulRight F f)) hP

private theorem mem_genSpan (f : BitString (k * (2 * m + 1)) → F) :
    f ∈ genSpan F k m (k * (2 * m + 1)) := by
  have h1 : (1 : BitString (k * (2 * m + 1)) → F) ∈ genSpan F k m 0 :=
    Submodule.subset_span ⟨fun _ => (∅, false),
      ⟨fun _ => Nat.zero_le _, by simp [genWeight, atomWeight]⟩,
      funext fun _ => by simp [gen, atom_false]⟩
  simpa using mul_mem_genSpan (mem_lowDegree_self f) h1

private theorem bitVal_parityOn [CharP F 2] {n : ℕ} (s : Finset (Fin n)) (y : BitString n) :
    bitVal F (parityOn s y) = ∑ i ∈ s, bitVal F (y i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [parityOn_insert hi, sum_insert hi, ← ih]
    cases y i <;> cases parityOn s y <;> simp [CharTwo.add_self_eq_zero]

private theorem bitVal_xorMajority [CharP F 2] (x : BitString (k * (2 * m + 1))) :
    bitVal F (xorMajority k (2 * m + 1) x) = ∑ i, majVal (block x i) :=
  bitVal_parityOn univ _

private theorem gen_update_update_mem_span_firstFlagUnset {d : ℕ}
    {a : Fin k → Finset (Fin (2 * m + 1)) × Bool} (ha : ∀ t, #(a t).1 ≤ m) {i j : Fin k}
    (hi : #(a i).1 + d ≤ m) (hmi : ∀ t < i, ¬#(a t).1 + d ≤ m) (hj : j ≠ i) :
    let a' := Function.update a i ((a i).1, false)
    gen (F := F) (Function.update a' j ((a' j).1, true)) ∈
      Submodule.span F (gen '' {b | (∀ t, #(b t).1 ≤ m) ∧
        FirstFlagUnset (fun A : Finset (Fin (2 * m + 1)) => #A + d ≤ m) b}) := by
  intro a'
  have hfst (t : Fin k) : (Function.update a' j ((a' j).1, true) t).1 = (a t).1 := by
    rcases eq_or_ne t j with rfl | htj <;> rcases eq_or_ne t i with rfl | hti <;> simp [a', *]
  refine Submodule.subset_span ⟨_, ⟨fun t => hfst t ▸ ha t, fun t ht hmt => ?_⟩, rfl⟩
  simp only [hfst] at ht hmt
  rw [← eq_of_forall_lt_not hi hmi ht hmt, Function.update_of_ne hj.symm]
  simp [a']

private theorem mul_gen_update_false_add_sum_erase_eq [CharP F 2]
    {P : BitString (k * (2 * m + 1)) → F} {x : BitString (k * (2 * m + 1))}
    (hx : P x = ∑ j, majVal (block x j))
    {a : Fin k → Finset (Fin (2 * m + 1)) × Bool} {i : Fin k} (hb : (a i).2 = true) :
    let a' := Function.update a i ((a i).1, false)
    (P * gen (F := F) a' +
        ∑ j ∈ univ.erase i, gen (F := F) (Function.update a' j ((a' j).1, true))) x =
      gen (F := F) a x := by
  intro a'
  rw [← show Function.update a' i ((a' i).1, true) = a by simp [a', ← hb]]
  simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, gen_update_true]
  rw [← sum_mul, ← add_mul, hx, ← add_sum_erase univ (fun j => majVal (block x j))
    (mem_univ i), add_assoc, CharTwo.add_self_eq_zero, add_zero]

private theorem exists_mem_span_firstFlagUnset_eq [CharP F 2] {d : ℕ}
    {P : BitString (k * (2 * m + 1)) → F}
    (hP : P ∈ lowDegree F (Fin (k * (2 * m + 1))) d)
    {E : Finset (BitString (k * (2 * m + 1)))} (hE : ∀ x ∈ E, P x = ∑ i, majVal (block x i))
    (f : BitString (k * (2 * m + 1)) → F) :
    ∃ g ∈ Submodule.span F ((gen (F := F)) '' {a | (∀ i, #(a i).1 ≤ m) ∧
        FirstFlagUnset (fun A : Finset (Fin (2 * m + 1)) => #A + d ≤ m) a}),
      ∀ x ∈ E, g x = f x := by
  let U := agreeSubmodule E (Submodule.span F ((gen (F := F)) '' {a | (∀ i, #(a i).1 ≤ m) ∧
    FirstFlagUnset (fun A : Finset (Fin (2 * m + 1)) => #A + d ≤ m) a}))
  have hgen (w : ℕ) : genSpan F k m w ≤ U := by
    induction w using Nat.strong_induction_on with
    | h w ih =>
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ⟨ha, hw⟩, rfl⟩
      by_cases hall : FirstFlagUnset (fun A : Finset (Fin (2 * m + 1)) => #A + d ≤ m) a
      · exact ⟨gen a, Submodule.subset_span ⟨a, ⟨ha, hall⟩, rfl⟩, fun _ _ => rfl⟩
      simp only [FirstFlagUnset, not_forall, Bool.not_eq_false] at hall
      obtain ⟨i, hi, hmi, hb⟩ := hall
      let a' := Function.update a i ((a i).1, false)
      have ha' (j : Fin k) : #(a' j).1 ≤ m := by
        rcases eq_or_ne j i with rfl | hj <;> simp [a', ha j, *]
      have hlt : genWeight m a' + d < w := by
        have := genWeight_eq a i
        rw [genWeight_update]
        simp only [atomWeight, hb, ↓reduceIte, Bool.false_eq_true] at this ⊢
        omega
      obtain ⟨g, hg, hgx⟩ := add_mem
        (ih _ hlt (mul_mem_genSpan hP (Submodule.subset_span ⟨a', ⟨ha', le_rfl⟩, rfl⟩)))
        (Submodule.sum_mem U fun j hj =>
          ⟨_, gen_update_update_mem_span_firstFlagUnset ha hi hmi (ne_of_mem_erase hj),
            fun _ _ => rfl⟩)
      exact ⟨g, hg, fun x hx =>
        (hgx x hx).trans (mul_gen_update_false_add_sum_erase_eq (hE x hx) hb)⟩
  exact hgen (k * (2 * m + 1)) (mem_genSpan f)

end Blocks

theorem two_mul_card_filter_firstFlagUnset_small_le (k m : ℕ)
    (p : Finset (Fin (2 * m + 1)) → Prop) [DecidablePred p] :
    2 * #{a ∈ Fintype.piFinset fun _ : Fin k =>
        ({A : Finset (Fin (2 * m + 1)) | #A ≤ m} : Finset _) ×ˢ (univ : Finset Bool) |
        FirstFlagUnset p a} ≤
      2 ^ (k * (2 * m + 1)) + (2 * #{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ ¬p A}) ^ k := by
  set S : Finset (Finset (Fin (2 * m + 1))) := {A | #A ≤ m}
  have hS : 2 * #S ≤ 2 ^ (2 * m + 1) := by
    simpa [S, show ∀ n : ℕ, 2 * n ≤ 2 * m + 1 ↔ n ≤ m by omega] using
      two_mul_card_small_le (2 * m + 1)
  calc
    _ = (2 * #S) ^ k + (2 * #{A ∈ S | ¬p A}) ^ k := two_mul_card_filter_firstFlagUnset S k
    _ ≤ (2 ^ (2 * m + 1)) ^ k + (2 * #{A ∈ S | ¬p A}) ^ k := by gcongr
    _ = _ := by
      rw [← pow_mul, Nat.mul_comm (2 * m + 1)]
      simp only [S, filter_filter]

theorem two_mul_card_agree_xorMajority_le {F : Type*} [Field F] [DecidableEq F] [CharP F 2]
    {k m d : ℕ} {P : BitString (k * (2 * m + 1)) → F}
    (hP : P ∈ lowDegree F (Fin (k * (2 * m + 1))) d) :
    2 * #{x | P x = bitVal F (xorMajority k (2 * m + 1) x)} ≤
      2 ^ (k * (2 * m + 1)) +
        (2 * #{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + d}) ^ k := by
  set S : Finset (Finset (Fin (2 * m + 1))) := {A | #A ≤ m}
  set T := {a ∈ Fintype.piFinset fun _ : Fin k => S ×ˢ (univ : Finset Bool) |
    FirstFlagUnset (fun A : Finset (Fin (2 * m + 1)) => #A + d ≤ m) a}
  set E := ({x | P x = bitVal F (xorMajority k (2 * m + 1) x)} : Finset _)
  have hE : #E ≤ #T :=
      LinearAlgebra.card_le_of_forall_exists_mem_span_eq E T (gen (F := F)) fun f => by
    obtain ⟨g, hg, hgx⟩ := exists_mem_span_firstFlagUnset_eq hP (E := E)
      (fun x hx => (mem_filter.1 hx).2.trans (bitVal_xorMajority x)) f
    refine ⟨g, ?_, hgx⟩
    convert hg using 3
    ext a
    simp [T, S, Fintype.mem_piFinset]
  simpa only [not_le] using (Nat.mul_le_mul_left 2 hE).trans
    (two_mul_card_filter_firstFlagUnset_small_le k m fun A => #A + d ≤ m)

theorem abs_expect_signVal_mul_le_of_two_mul_card_le {n : ℕ} {f p : BooleanFunction n}
    {B : ℝ} (h₁ : 2 * (#{x | p x = f x} : ℝ) ≤ 2 ^ n + B)
    (h₂ : 2 * (#{x | (!p x) = f x} : ℝ) ≤ 2 ^ n + B) :
    |𝔼 x, signVal (f x) * signVal (p x)| ≤ B / 2 ^ n := by
  have hnot (x : BitString n) : (!p x) = f x ↔ ¬p x = f x := by cases f x <;> cases p x <;> decide
  have hd : hammingDist f p = #{x | (!p x) = f x} := by simp only [hammingDist, hnot, ne_comm]
  have hsum : (#{x | p x = f x} : ℝ) + #{x | (!p x) = f x} = 2 ^ n := by
    simp only [hnot, ← Nat.cast_add, card_filter_add_card_filter_not, card_univ,
      BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  rw [expect_signVal_mul_signVal, Fintype.card_fin, hd,
    show 1 - 2 * (#{x | (!p x) = f x} : ℝ) / 2 ^ n =
      (2 ^ n - 2 * #{x | (!p x) = f x}) / 2 ^ n by field_simp,
    abs_div, abs_of_pos hpos, div_le_div_iff_of_pos_right hpos, abs_le]
  exact ⟨by linarith, by linarith⟩

theorem abs_expect_signVal_xorMajority_mul_signVal_le_card {F : Type*} [Field F] [CharP F 2]
    {k m d : ℕ} {p : BooleanFunction (k * (2 * m + 1))}
    (hp : (fun x => bitVal F (p x)) ∈ lowDegree F (Fin (k * (2 * m + 1))) d) :
    |𝔼 x, signVal (xorMajority k (2 * m + 1) x) * signVal (p x)| ≤
      (2 * #{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + d} /
        2 ^ (2 * m + 1)) ^ k := by
  classical
  have hinj (a b : Bool) : bitVal F a = bitVal F b ↔ a = b := by cases a <;> cases b <;> simp
  have h₁ := two_mul_card_agree_xorMajority_le hp
  have h₂ := two_mul_card_agree_xorMajority_le
    ((funext fun x => by simp [bitVal_not] :
      (fun x => bitVal F (!p x)) = 1 - fun x => bitVal F (p x)) ▸ one_sub_mem_lowDegree hp)
  simp only [hinj] at h₁ h₂
  rw [div_pow, ← pow_mul, Nat.mul_comm (2 * m + 1)]
  exact abs_expect_signVal_mul_le_of_two_mul_card_le (by exact_mod_cast h₁) (by exact_mod_cast h₂)

theorem card_filter_card_le_le_choose (m d : ℕ) :
    #{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + d} ≤ d * (2 * m + 1).choose m := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  calc
    _ ≤ #((Icc (m + 1 - d) m).biUnion fun s => powersetCard s (univ : Finset (Fin (2 * m + 1)))) :=
      card_le_card fun A hA => by
        obtain ⟨hle, hgt⟩ := (mem_filter.1 hA).2
        exact mem_biUnion.2
          ⟨#A, mem_Icc.2 ⟨by omega, hle⟩, mem_powersetCard.2 ⟨subset_univ A, rfl⟩⟩
    _ ≤ #(Icc (m + 1 - d) m) * (2 * m + 1).choose m :=
      card_biUnion_le_card_mul _ _ _ fun s _ => by
        simpa [card_powersetCard, hdiv] using Nat.choose_le_middle s (2 * m + 1)
    _ ≤ d * (2 * m + 1).choose m := by
      simpa only [Nat.card_Icc] using
        Nat.mul_le_mul_right ((2 * m + 1).choose m) (show m + 1 - (m + 1 - d) ≤ d by omega)

theorem choose_mul_sqrt_le (m : ℕ) :
    ((2 * m + 1).choose m : ℝ) * √((2 * m + 1 : ℕ) : ℝ) ≤ 2 ^ (2 * m + 1) := by
  have h2 : (2 * m + 1).choose m ^ 2 * (2 * m + 1 + 1) ≤ 4 ^ (2 * m + 1) := by
    simpa only [show (2 * m + 1) / 2 = m by omega] using choose_half_sq_mul_le (2 * m + 1)
  have h' : ((2 * m + 1).choose m : ℝ) ^ 2 * (2 * m + 1 : ℕ) ≤ (2 ^ (2 * m + 1)) ^ 2 := by
    exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans
      (h2.trans_eq (pow_right_comm 2 (2 * m + 1) 2).symm)
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 ^ (2 * m + 1)),
    ← Real.sqrt_sq (Nat.cast_nonneg _), ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt h'

theorem abs_expect_signVal_xorMajority_mul_signVal_le {F : Type*} [Field F] [CharP F 2]
    {k ℓ d : ℕ} (hℓ : Odd ℓ) {p : BooleanFunction (k * ℓ)}
    (hp : (fun x => bitVal F (p x)) ∈ lowDegree F (Fin (k * ℓ)) d) :
    |𝔼 x, signVal (xorMajority k ℓ x) * signVal (p x)| ≤ (2 * d / √ℓ) ^ k := by
  obtain ⟨m, rfl⟩ := hℓ
  refine (abs_expect_signVal_xorMajority_mul_signVal_le_card hp).trans
    (pow_le_pow_left₀ (by positivity) ?_ k)
  have hN : (#{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + d} : ℝ) ≤
      d * (2 * m + 1).choose m := by exact_mod_cast card_filter_card_le_le_choose m d
  have hC := choose_mul_sqrt_le m
  rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 (by positivity))]
  calc _ ≤ 2 * (d * (2 * m + 1).choose m) * √((2 * m + 1 : ℕ) : ℝ) := by gcongr
    _ = 2 * d * ((2 * m + 1).choose m * √((2 * m + 1 : ℕ) : ℝ)) := by ring
    _ ≤ 2 * d * 2 ^ (2 * m + 1) := by gcongr

end Cslib.BitString

namespace Prg
open Cslib Cslib.BitString OMA.S_prg_ac0_parity
abbrev B := BitString
abbrev F := ZMod 2
abbrev Test (n : ℕ) := B n → Bool
variable {n d e : ℕ}
def Deg (d : ℕ) (f : Test n) := (fun x => bitVal F (f x)) ∈ lowDegree F (Fin n) d
variable {f g : Test n}

theorem Deg.mono (h : Deg d f) (hle : d ≤ e) : Deg e f := lowDegree_mono hle h

theorem dc (d : ℕ) (b : Bool) : Deg (n := n) d (fun _ => b) :=
  const_mem_lowDegree d (bitVal F b)

theorem Deg.inv (h : Deg d f) : Deg d (fun x => !f x) := by
  unfold Deg
  simp only [bitVal_not]
  exact one_sub_mem_lowDegree h

theorem Deg.xor (h : Deg d f) (hg : Deg d g) : Deg d (fun x => f x ^^ g x) := by
  have eq (a b : Bool) : bitVal F (a ^^ b) = bitVal F a + bitVal F b := by
    cases a <;> cases b <;> decide
  unfold Deg
  simp only [eq]
  exact Submodule.add_mem _ h hg

theorem Deg.conj (h : Deg d f) (hg : Deg e g) : Deg (d+e) (fun x => f x && g x) := by
  have eq (a b : Bool) : bitVal F (a && b) = bitVal F a * bitVal F b := by
    cases a <;> cases b <;> decide
  unfold Deg
  simp only [eq]
  exact mul_mem_lowDegree h hg

theorem Deg.disj (h : Deg d f) (hg : Deg e g) : Deg (d+e) (fun x => f x || g x) := by
  simpa using (h.inv.conj hg.inv).inv

def errs (s : Finset (B n)) (f : Test n) := s.filter (fun x => f x = false)

-- 在当前集合中，选择若干输入线路的异或，使其命中至少一半的点。
theorem halve (v : ℕ → Test n) (ws : List ℕ) (hv : ∀ w ∈ ws, Deg d (v w))
    (s : Finset (B n)) (hs : ∀ x ∈ s, ∃ w ∈ ws, v w x = true) :
    ∃ p : Test n, Deg d p ∧ (∀ x, p x = true → ∃ w ∈ ws, v w x = true) ∧
      2 * #(errs s p) ≤ #s := by
  induction ws generalizing s with
  | nil =>
    have : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa using hs x hx)
    exact ⟨_, dc d false, by simp, by simp [this, errs]⟩
  | cons w ws ih =>
    obtain ⟨p, hp, hps, hq⟩ := ih (fun i hi => hv i (by simp [hi])) (errs s (v w)) (by
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      simpa [hx'] using hs x hx)
    let q := fun x => p x ^^ v w x
    have hsum : #(errs s p) + #(errs s q) = 2 * #(errs (errs s (v w)) p) + (#s - #(errs s (v w))) := by
      have hId : #(errs s p) + #(errs s q) + #(errs s (v w)) =
          2 * #(errs (errs s (v w)) p) + #s := by
        simp only [errs, filter_filter, Finset.card_filter, ← Finset.sum_add_distrib,
          Finset.mul_sum]
        rw [show #s = ∑ _ ∈ s, 1 by simp, ← Finset.sum_add_distrib]
        apply sum_congr rfl
        intro x _
        dsimp [q]
        rcases Bool.eq_false_or_eq_true (p x) with ha|ha <;>
          rcases Bool.eq_false_or_eq_true (v w x) with hb|hb <;> simp [ha,hb]
      have := card_filter_le s (fun x => v w x = false)
      unfold errs at *
      omega
    by_cases h : 2 * #(errs s p) ≤ #s
    · exact ⟨p,hp,fun x hx => by simp [hps x hx],h⟩
    have hcard : #(errs s (v w)) ≤ #s := card_filter_le _ _
    refine ⟨q,hp.xor (hv w (by simp)),?_,by omega⟩
    intro x hx
    by_cases hh : v w x = true
    · exact ⟨w,by simp,hh⟩
    have h' : p x = true := by simpa [q,hh] using hx
    simp [hps x h']

theorem approxOr (v : ℕ → Test n) (ws : List ℕ) (hv : ∀ w ∈ ws, Deg d (v w))
    (s : Finset (B n)) (t : ℕ) :
    ∃ p : Test n, Deg (t*d) p ∧ ∃ E : Finset (B n), 2^t * #E ≤ #s ∧
      ∀ x ∈ s, x ∉ E → (p x = true ↔ ∃ w ∈ ws, v w x = true) := by
  classical
  let A := fun x => ∃ w ∈ ws, v w x = true
  have aux (j : ℕ) : ∃ p : Test n, Deg (j*d) p ∧ (∀ x, p x = true → A x) ∧
      2^j * #(errs (s.filter A) p) ≤ #s := by
    induction j with
    | zero =>
      refine ⟨_, dc _ false, by simp, ?_⟩
      simpa [errs] using card_filter_le s A
    | succ j ih =>
      obtain ⟨p,hp,hps,he⟩ := ih
      obtain ⟨q,hq,hqs,hh⟩ := halve v ws hv (errs (s.filter A) p)
        (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2)
      rw [Nat.succ_mul]
      refine ⟨_,hp.disj hq, fun x hx => (Bool.or_eq_true_iff.mp hx).elim (hps x) (hqs x),?_⟩
      have eq : errs (s.filter A) (fun x => p x || q x) = errs (errs (s.filter A) p) q := by
        ext x
        simp [errs, and_assoc]
      rw [eq, pow_succ, mul_assoc]
      exact le_trans (Nat.mul_le_mul_left _ hh) he
  obtain ⟨p,hp,hps,he⟩ := aux t
  refine ⟨p,hp,_,he,fun x hx hx' => ⟨hps x,fun h => ?_⟩⟩
  exact Bool.eq_true_of_not_eq_false (fun hh => hx' (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,h⟩,hh⟩))

def vals (l : List Gate) (v : B n → List Bool) (x : B n) :=
  l.foldl (fun r g => r ++ [g.eval r]) (v x)
def depths (l : List Gate) (r : List ℕ) :=
  l.foldl (fun z g => z ++ [(g.wires.map fun w => z.getD w 0).foldr max 0 + 1]) r

theorem gate (v : B n → List Bool) (g : Gate) (t : ℕ) (ht : 1 ≤ t) (E : Finset (B n))
    (p : ℕ → Test n) (hp : ∀ w ∈ g.wires, Deg d (p w))
    (he : ∀ w x, x ∉ E → p w x = (v x).getD w false) :
    ∃ q : Test n, Deg (t*d) q ∧ ∃ A : Finset (B n), 2^t * #A ≤ 2^n ∧
      ∀ x ∉ E, x ∉ A → q x = g.eval (v x) := by
  have hle : d ≤ t*d := Nat.le_mul_of_pos_left _ ht
  cases g with
  | not w =>
    refine ⟨_, ((hp w (by simp [Gate.wires])).inv).mono hle, ∅, by simp, ?_⟩
    intro x hx _
    simp [Gate.eval, he w x hx]
  | xor ws =>
    let op := fun w (b : Test n) x => p w x ^^ b x
    have h (us : List ℕ) (hu : ∀ w ∈ us, Deg d (p w)) :
        Deg d (us.foldr op (fun _ => false)) ∧ ∀ x ∉ E, us.foldr op (fun _ => false) x =
          us.foldr (fun w b => (v x).getD w false ^^ b) false := by
      induction us with
      | nil => exact ⟨dc d false, fun _ _ => rfl⟩
      | cons w us ih =>
        obtain ⟨hh,hx⟩ := ih (fun i hi => hu i (by simp [hi]))
        refine ⟨(hu w (by simp)).xor hh, fun x h' => ?_⟩
        simp only [List.foldr_cons, op, he w x h', hx x h']
    obtain ⟨h₁,h₂⟩ := h ws hp
    exact ⟨_,h₁.mono hle,∅,by simp,fun x hx _ => h₂ x hx⟩
  | or ws =>
    obtain ⟨q,hq,A,hA,h⟩ := approxOr p ws hp univ t
    refine ⟨q,hq,A,by simpa [B,BitString.card] using hA,?_⟩
    intro x hx hx'
    apply Bool.eq_iff_iff.mpr
    rw [h x (mem_univ _) hx']
    simp [Gate.eval, List.any_eq_true, fun w => he w x hx]
  | and ws =>
    obtain ⟨q,hq,A,hA,h⟩ := approxOr (fun w x => !p w x) ws
      (fun w hw => (hp w hw).inv) univ t
    refine ⟨_,hq.inv,A,by simpa [B,BitString.card] using hA,?_⟩
    intro x hx hx'
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, h x (mem_univ _) hx']
    simp [Gate.eval, List.all_eq_true, fun w => he w x hx]

theorem belowMax {a : ℕ} {l : List ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl|h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

def Fit (t a : ℕ) (E : Finset (B n)) (r : List ℕ) (v : B n → List Bool) :=
  ∀ w : ℕ, ∃ p : Test n, Deg (t^(r.getD w 0)*a) p ∧ ∀ x ∉ E, p x = (v x).getD w false

-- 所有线路共用一个例外集。每增加一个门，例外比例至多增加 2⁻ᵗ。
theorem runGates (l : List Gate) {t a : ℕ} (ht : 1 ≤ t) {v : B n → List Bool}
    {r : List ℕ} (hr : ∀ x, (v x).length = r.length)
    {E : Finset (B n)} (h : Fit t a E r v) :
    ∃ S : Finset (B n), 2^t * #S ≤ 2^t * #E + l.length * 2^n ∧
      Fit t a S (depths l r) (vals l v) := by
  induction l generalizing E v r with
  | nil => exact ⟨E,by simp,h⟩
  | cons g l ih =>
    let D := (g.wires.map fun w => r.getD w 0).foldr max 0
    choose p hp he using h
    have hm (w) (hw : w ∈ g.wires) : Deg (t^D*a) (p w) := by
      apply (hp w).mono
      exact Nat.mul_le_mul_right a (Nat.pow_le_pow_right ht
        (belowMax (List.mem_map.mpr ⟨w, hw, rfl⟩)))
    obtain ⟨q,hq,A,hA,hq'⟩ := gate v g t ht E p hm he
    let v' := fun x => v x ++ [g.eval (v x)]
    let r' := r ++ [D+1]
    have hv' : ∀ x, (v' x).length = r'.length := by simp [v',r',hr]
    have h' : Fit t a (E ∪ A) r' v' := by
      intro w
      rcases lt_trichotomy w r.length with hw|rfl|hw
      · refine ⟨p w,?_,?_⟩
        · rw [show r'.getD w 0 = r.getD w 0 from List.getD_append _ _ _ _ hw]
          exact hp w
        · intro x hx
          rw [show (v' x).getD w false = (v x).getD w false from
            List.getD_append _ _ _ _ (by rw [hr];exact hw)]
          exact he w x (fun h => hx (mem_union_left _ h))
      · refine ⟨q,?_,?_⟩
        · simpa [r',List.getD_eq_getElem?_getD,List.getElem?_append_right,
            pow_succ', mul_assoc] using hq
        · intro x hx
          simp only [mem_union, not_or] at hx
          rw [hq' x hx.1 hx.2]
          simp [v',List.getD_eq_getElem?_getD,hr]
      · refine ⟨_,dc _ false,?_⟩
        intro x _
        have hh : (v' x).length ≤ w := by simp [v',hr];omega
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hh]
    obtain ⟨S,hS,hfit⟩ := ih hv' h'
    refine ⟨S,hS.trans ?_,hfit⟩
    have hc := Nat.mul_le_mul_left (2^t) (card_union_le E A)
    rw [Nat.mul_add] at hc
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem circuit (C : Circuit) {m t a k : ℕ} (ht : 1 ≤ t) (hk : C.depth m ≤ k)
    (u : B n → B m) (hu : ∀ i, Deg a (fun x => u x i)) :
    ∃ p : Test n, Deg (t^k*a) p ∧ ∃ E : Finset (B n), 2^t * #E ≤ C.gates.length * 2^n ∧
      ∀ x ∉ E, p x = C.eval (List.ofFn (u x)) := by
  let r := List.replicate (m+2) 0
  let v := fun x => List.ofFn (u x) ++ [false,true]
  have h : Fit t a ∅ r v := by
    intro w
    have h0 : r.getD w 0 = 0 := by
      simp [r,List.getD_eq_getElem?_getD,List.getElem?_replicate]
      split <;> rfl
    rw [h0,pow_zero,one_mul]
    by_cases hw : w < m
    · refine ⟨_, hu ⟨w,hw⟩, fun x _ => ?_⟩
      simp [v,List.getD_eq_getElem?_getD,List.getElem?_append_left,hw]
    · refine ⟨_,dc _ ([false,true].getD (w-m) false), fun x _ => ?_⟩
      simp [v,List.getD_eq_getElem?_getD,List.getElem?_append_right, Nat.le_of_not_gt hw]
  obtain ⟨S,hS,hfit⟩ := runGates C.gates ht (fun x => by simp [v,r]) h
  obtain ⟨p,hp,hp'⟩ := hfit C.out
  exact ⟨p,hp.mono (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht hk)),S,by simpa using hS,hp'⟩

theorem depends {I : Finset (Fin n)} {h : Test n}
    (hh : ∀ x y, (∀ i ∈ I, x i = y i) → h x = h y) : Deg #I h := by
  classical
  let f := fun a : I → Bool => bitVal F (h fun i => if hi : i ∈ I then a ⟨i, hi⟩ else false)
  let L := LinearMap.funLeft F F (fun x : B n => fun i : I => x i)
  have hL : lowDegree F I (Fintype.card I) ≤ (lowDegree F (Fin n) #I).comap L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, hs, rfl⟩
    change (fun x : B n => ∏ j ∈ s, bitVal F (x j)) ∈ lowDegree F (Fin n) #I
    have h' := prod_mem_lowDegree (R := F) (ι := Fin n) s (a := 1)
      (f := fun i x => bitVal F (x i.val)) fun i _ => bitVal_mem_lowDegree _
    rw [Finset.prod_fn, mul_one] at h'
    exact lowDegree_mono ((card_le_univ _).trans_eq (Fintype.card_coe I)) h'
  have he : (fun x => bitVal F (h x)) = L f := by
    funext x
    exact congrArg (bitVal F) (hh _ _ (fun i hi => by simp [hi]))
  unfold Deg
  rw [he]
  exact hL (mem_lowDegree_self f)

theorem absavg {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ} {r : ℝ}
    (h : ∀ a, |f a| ≤ r) : |𝔼 a, f a| ≤ r :=
  abs_le.mpr ⟨le_expect univ_nonempty fun x _ => (abs_le.mp (h x)).1,
    expect_le univ_nonempty fun x _ => (abs_le.mp (h x)).2⟩

theorem avgInv {α : Type} [Fintype α] (T : α → α) (h : Function.Involutive T) (f : α → ℝ) :
    (𝔼 a, f (T a)) = 𝔼 a, f a := by
  simp only [expect_eq_sum_div_card]
  exact congrArg (· / (↑(#(univ : Finset α)) : ℝ)) (Equiv.sum_comp (⟨T,T,h,h⟩ : α ≃ α) f)

theorem avgPair {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    (𝔼 a, f a) = 𝔼 a, 𝔼 b, f (a,b) := by
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_prod,Fintype.sum_prod_type,
    Nat.cast_mul,← Finset.sum_div,div_div]
  rw [mul_comm (Fintype.card β : ℝ)]

theorem avgChg {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (T : α × β → α × β) (h : Function.Involutive T) (f : α → ℝ) :
    (𝔼 a, f a) = 𝔼 a, 𝔼 b, f (T (a,b)).1 := by
  have hh := avgInv T h (fun z => f z.1)
  rw [avgPair, avgPair (fun z : α × β => f z.1)] at hh
  simpa only [expect_const univ_nonempty] using hh.symm

variable {m k t a l p : ℕ}
def hard (t l : ℕ) : Test (t*l) := xorMajority t l

theorem collisionBound (C : Circuit) (hk : C.depth m ≤ k) (hc : C.gates.length ≤ m)
    (ht : 1 ≤ t) (ho : Odd l) (hl : 4*(t^k*t : ℝ) ≤ Real.sqrt l)
    (u : B (t*l) → B m) (hu : ∀ i, Deg t (fun x => u x i)) :
    |𝔼 x, signVal (hard t l x) * signVal (C.eval (List.ofFn (u x)))| ≤
        (1+2*(m : ℝ))/2^t := by
  obtain ⟨q,hq,S,hS,he⟩ := circuit C ht hk u hu
  have hh := abs_expect_signVal_xorMajority_mul_signVal_le (F := F) ho hq
  have hpos : 0 < (l : ℝ) := by exact_mod_cast ho.pos
  have hpow : (2 * ((t^k*t : ℕ) : ℝ) / √l)^t ≤ (1:ℝ)/2^t := by
    rw [← (one_pow t : (1:ℝ)^t = 1), ← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith
  let f := fun x => signVal (hard t l x) * signVal (C.eval (List.ofFn (u x)))
  let g := fun x => signVal (hard t l x) * signVal (q x)
  have hq' : |𝔼 x, g x| ≤ 1/(2:ℝ)^t := hh.trans hpow
  have hdiff : |(𝔼 x, f x) - 𝔼 x, g x| ≤ 2*m/(2:ℝ)^t := by
    rw [← expect_sub_distrib, expect_eq_sum_div_card,card_univ, BitString.card,abs_div,
      abs_of_nonneg (by positivity : 0 ≤ ((2^(t*l) : ℕ) : ℝ))]
    have hsum : |∑ x, (f x - g x)| ≤ 2*(#S : ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ x : B (t*l), 2 * (if x ∈ S then (1:ℝ) else 0) := by
          apply sum_le_sum
          intro x _
          by_cases hx : x ∈ S
          · simpa [hx, f,g,abs_mul,one_add_one_eq_two] using (abs_sub (f x) (g x))
          · simp [f,g,hx,he x hx]
        _ = _ := by simp [mul_comm]
    refine le_trans (div_le_div_of_nonneg_right hsum (by positivity)) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hs' : (2:ℝ)^t * #S ≤ m * ((2^(t*l) : ℕ) : ℝ) := by
      exact_mod_cast hS.trans (Nat.mul_le_mul_right _ hc)
    linarith
  change |𝔼 x, f x| ≤ _
  rw [add_div]
  have hj := (abs_add_le (𝔼 x, g x) ((𝔼 x, f x) - 𝔼 x, g x)).trans (add_le_add hq' hdiff)
  rwa [add_comm, sub_add_cancel] at hj
end Prg

namespace Prg
open Cslib Cslib.BitString OMA.S_prg_ac0_parity
variable {m k t a l p n s : ℕ}

variable {s : ℕ}

structure Grid (m n s t : ℕ) where
  pos : Fin m → Fin n → Fin s
  row : ∀ {i j x y}, pos i x = pos j y → x = y
  few : ∀ i j, i ≠ j → #{r | pos i r = pos j r} ≤ t

namespace Grid

variable (D : Grid m n s t)

def put (i : Fin m) (z : B s) (x : B n) (u : Fin s) : Bool :=
  if h : ∃ j, D.pos i j = u then x (Classical.choose h) else z u

theorem hit (i : Fin m) (z : B s) (x : B n) (r : Fin n) :
    D.put i z x (D.pos i r) = x r := by
  have h : ∃ j, D.pos i j = D.pos i r := ⟨r,rfl⟩
  rw [put,dif_pos h,D.row (Classical.choose_spec h)]

def swap (i : Fin m) (w : B s × B n) : B s × B n :=
  (D.put i w.1 w.2, fun r => w.1 (D.pos i r))

theorem invol (i : Fin m) : Function.Involutive (D.swap i) := by
  rintro ⟨z,x⟩
  apply Prod.ext
  · funext u
    change D.put i (D.put i z x) (fun r => z (D.pos i r)) u = z u
    by_cases h : ∃ j, D.pos i j = u
    · obtain ⟨j,rfl⟩ := h
      exact D.hit _ _ _ _
    · simp [put,h]
  · funext j
    exact D.hit i z x j

def gen (h : Test n) (z : B s) : B m := fun i => h (fun r => z (D.pos i r))

theorem own (h : Test n) (z : B s) (i : Fin m) (x : B n) :
    D.gen h (D.put i z x) i = h x := congrArg h (funext (D.hit i z x))

theorem other (h : Test n) (z : B s) (i j : Fin m) (hne : i ≠ j) :
    Deg t (fun x => D.gen h (D.put i z x) j) := by
  refine Deg.mono (depends ?_) (D.few i j hne)
  intro x y he
  apply congrArg h
  funext r
  by_cases hh : ∃ a, D.pos i a = D.pos j r
  · obtain ⟨a,ha⟩ := hh
    have e := D.row ha
    subst a
    rw [← ha,D.hit,D.hit]
    exact he r (mem_filter.mpr ⟨mem_univ _,ha⟩)
  · simp [put,hh]

end Grid

def hybrid (g u : B m) (j : ℕ) : B m := fun i => if i.val < j then g i else u i
def punch (g u : B m) (i : Fin m) (b : Bool) : B m :=
  fun j => if j = i then b else if j.val < i.val then g j else u j

theorem hyNext (g u : B m) (i : Fin m) :
    hybrid g u (i.val+1) = punch g u i (g i) := by
  funext j
  by_cases h : j = i
  · subst j; simp [hybrid,punch]
  · simp [hybrid,punch,h,show j.val < i.val + 1 ↔ j.val < i.val by omega]

theorem hyHere (g u : B m) (i : Fin m) :
    hybrid g u i.val = punch g u i (u i) := by
  funext j
  by_cases h : j = i
  · subst j; simp [hybrid,punch]
  · simp [hybrid,punch,h]

def flipBit (i : Fin m) (u : B m) : B m := Function.update u i (!u i)

theorem flipTwice (i : Fin m) : Function.Involutive (flipBit i) := by
  intro u
  simp [flipBit]

theorem punchFlip (g u : B m) (i : Fin m) (b : Bool) :
    punch g (flipBit i u) i b = punch g u i b := by
  funext j
  by_cases h : j = i
  · simp [punch,h]
  · simp [punch,h,flipBit]

def value (C : Circuit) (x : B m) := bitVal ℝ (C.eval (List.ofFn x))

theorem hyAvg (C : Circuit) (g : B m) (i : Fin m) :
    (𝔼 u, value C (hybrid g u i.val)) =
      𝔼 u, (value C (punch g u i true) + value C (punch g u i false)) / 2 := by
  let f := fun u => value C (hybrid g u i.val)
  have hh := avgInv _ (flipTwice i) f
  have H (u : B m) : (value C (punch g u i true) + value C (punch g u i false)) / 2 =
      (f u + f (flipBit i u)) / 2 := by
    simp only [f, hyHere, punchFlip]
    rw [show flipBit i u i = !u i by simp [flipBit]]
    cases u i <;> simp [add_comm]
  simp only [H,← expect_div,expect_add_distrib,hh]
  change (𝔼 u, f u) = _
  ring

-- 固定种子块外的随机位，将当前位的替换误差写成两个符号相关性之差的四分之一。
theorem replaceBit (C : Circuit) (hk : C.depth m ≤ k) (hc : C.gates.length ≤ m)
    (ht : 1 ≤ t) (ho : Odd l) (hl : 4*(t^k*t : ℝ) ≤ Real.sqrt l)
    (D : Grid m (t*l) s t) (i : Fin m) (z : B s) (u : B m) :
    |𝔼 x, let g := D.gen (hard t l) (D.put i z x)
          value C (hybrid g u (i.val+1)) -
            (value C (punch g u i true) + value C (punch g u i false)) / 2| ≤
      (1+2*(m : ℝ))/2^t := by
  let G := fun x => D.gen (hard t l) (D.put i z x)
  let U := fun b x => punch (G x) u i b
  let A := fun b x => C.eval (List.ofFn (U b x))
  let R := (1+2*(m : ℝ))/2^t
  let F' := fun b x => signVal (hard t l x) * signVal (A b x)
  have h (b : Bool) : |𝔼 x, F' b x| ≤ R := by
    apply collisionBound C hk hc ht ho hl (U b)
    intro j
    by_cases hj : j = i
    · subst j; simp only [U,punch,if_true]; exact dc _ _
    simp only [U,punch,if_neg hj]
    by_cases hh : j.val < i.val
    · simp only [if_pos hh]; exact D.other _ _ i j (Ne.symm hj)
    · simp only [if_neg hh]; exact dc _ _
  have hval (b a c : Bool) : bitVal ℝ (if b then a else c) -
      (bitVal ℝ a + bitVal ℝ c) / 2 =
      (signVal b * signVal a - signVal b * signVal c) / 4 := by
    cases b <;> cases a <;> cases c <;> norm_num [signVal]
  have he (x) : value C (hybrid (G x) u (i.val+1)) -
        (value C (U true x) + value C (U false x)) / 2 =
      (F' true x - F' false x) / 4 := by
    rw [hyNext,show G x i = hard t l x from D.own _ _ _ _]
    change bitVal ℝ (A (hard t l x) x) - _ = _
    have ha : A (hard t l x) x = if hard t l x then A true x else A false x := by
      cases hard t l x <;> rfl
    rw [ha]
    exact hval _ _ _
  change |𝔼 x, (value C (hybrid (G x) u (i.val+1)) -
        (value C (U true x) + value C (U false x)) / 2)| ≤ R
  simp only [he, ← expect_div, expect_sub_distrib]
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  have hp : 0 ≤ R := by unfold R; positivity
  linarith [abs_sub (𝔼 x, F' true x) (𝔼 x, F' false x),h true,h false]

theorem fracEq (f : Test n) : frac f = 𝔼 x, bitVal ℝ (f x) := by
  simp only [frac,expect_eq_sum_div_card,card_univ, BitString.card, Nat.cast_pow,
    Nat.cast_ofNat,bitVal,sum_boole]

theorem advantage (C : Circuit) (hk : C.depth m ≤ k) (hc : C.gates.length ≤ m)
    (ht : 1 ≤ t) (ho : Odd l) (hl : 4*(t^k*t : ℝ) ≤ Real.sqrt l)
    (D : Grid m (t*l) s t) (hb : 4*m*(1+2*m) ≤ 2^t) :
    |frac (fun z => C.eval (List.ofFn (D.gen (hard t l) z))) -
      frac (fun x : B m => C.eval (List.ofFn x))| ≤ 1 / 4 := by
  let G := D.gen (hard t l)
  let r := (1+2*(m : ℝ))/2^t
  let H := fun j => 𝔼 z, 𝔼 u, value C (hybrid (G z) u j)
  have h (i : Fin m) : |H (i.val+1) - H i.val| ≤ r := by
    dsimp only [H]
    simp only [hyAvg C _ i, ← expect_sub_distrib]
    rw [avgChg _ (D.invol i)]
    apply absavg
    intro z
    rw [expect_comm]
    apply absavg
    intro u
    exact replaceBit C hk hc ht ho hl D i z u
  have hh (j : ℕ) (hj : j ≤ m) : |H j - H 0| ≤ j * r := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h' : |H (j+1) - H j| ≤ r := h ⟨j,hj⟩
      push_cast
      linarith [abs_sub_le (H (j+1)) (H j) (H 0),ih (by omega)]
  have h0 : H 0 = frac (fun x : B m => C.eval (List.ofFn x)) := by
    rw [fracEq]
    have e (g u : B m) : hybrid g u 0 = u := by funext j; simp [hybrid]
    simp only [H,e,value,expect_const univ_nonempty]
  have hm : H m = frac (fun z => C.eval (List.ofFn (G z))) := by
    rw [fracEq]
    have e (g u : B m) : hybrid g u m = g := by funext j; simp [hybrid]
    simp only [H,e,value,expect_const univ_nonempty]
  rw [← h0,← hm]
  refine (hh m le_rfl).trans ?_
  unfold r
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : 4*(m:ℝ)*(1+2*m) ≤ 2^t := by exact_mod_cast hb
  linarith

-- 将第 j 个索引的 p 进制数位用作多项式系数，计算它在第 x 行的取值。
def idx (p t j x : ℕ) : ℕ :=
  (∑ r ∈ range t, (j / p^r % p) * (x^r % p)) % p

theorem idxCast (p t j x : ℕ) : (idx p t j x : ZMod p) =
    ∑ r : Fin t, (↑(j / p^r.val % p) : ZMod p) * (x : ZMod p)^r.val := by
  rw [idx, Fin.sum_univ_eq_sum_range (fun r => (↑(j / p^r % p) : ZMod p) * (x : ZMod p)^r)]
  simp [ZMod.natCast_mod]

theorem digits {a b : ℕ} (ha : a < p^t) (hb : b < p^t)
    (h : ∀ i < t, a / p^i % p = b / p^i % p) : a = b := by
  have e (r : ℕ) (hr : r ≤ t) : a % p^r = b % p^r := by
    induction r with
    | zero => simp [Nat.mod_one]
    | succ r ih => rw [Nat.mod_pow_succ,Nat.mod_pow_succ,ih (by omega),h r hr]
  simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using e t le_rfl

open Polynomial in
theorem fewIdx [Fact p.Prime] (hn : n ≤ p) (hm : m ≤ p^t)
    (i j : Fin m) (hne : i ≠ j) : #{x : Fin n | idx p t i x = idx p t j x} ≤ t := by
  let c := fun (w : Fin m) (r : Fin t) => (↑(w.val / p^r.val % p) : ZMod p)
  let Q := fun w => (degreeLTEquiv (ZMod p) t).symm (c w)
  let S := (univ : Finset (Fin n)).filter (fun x : Fin n => idx p t i x = idx p t j x)
  let f := fun x : Fin n => (x.val : ZMod p)
  have hi : Function.Injective f := by
    intro x y h
    have he := congrArg ZMod.val h
    simp only [f,ZMod.val_natCast_of_lt (x.isLt.trans_le hn),
      ZMod.val_natCast_of_lt (y.isLt.trans_le hn)] at he
    exact Fin.ext he
  by_contra! hh
  have hst : t ≤ #(S.image f) := by rw [card_image_of_injective _ hi]; exact hh.le
  have heval (w : Fin m) (x : Fin n) :
      (Q w).val.eval (f x) = (idx p t w x : ZMod p) := by
    rw [eval_eq_sum_degreeLTEquiv (Q w).property,Subtype.coe_eta,idxCast]
    simp only [Q,LinearEquiv.apply_symm_apply,f,c]
  have he : Q i = Q j := by
    apply Subtype.ext
    refine eq_of_degree_sub_lt_of_eval_finset_eq (S.image f) ?_ ?_
    · refine (mem_degreeLT.mp (Submodule.sub_mem _ (Q i).property (Q j).property)).trans_le ?_
      exact_mod_cast hst
    · intro x hx
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
      rw [heval,heval,(mem_filter.mp hr).2]
  have he' : c i = c j := (degreeLTEquiv (ZMod p) t).symm.injective he
  apply hne
  refine Fin.ext (digits (i.isLt.trans_le hm) (j.isLt.trans_le hm) ?_)
  intro r hr
  have hv := congrArg ZMod.val (congrFun he' ⟨r,hr⟩)
  simpa only [c,ZMod.val_natCast,Nat.mod_mod] using hv

def slot [Fact p.Prime] (hn : n ≤ p) (t j : ℕ) (x : Fin n) : Fin (p*p+t) :=
  ⟨x.val*p + idx p t j x, by
    have hu : idx p t j x < p := Nat.mod_lt _ (Fact.out : Nat.Prime p).pos
    have hx := Nat.mul_le_mul_right p (x.isLt.trans_le hn)
    rw [Nat.succ_mul] at hx
    omega⟩

def design [Fact p.Prime] (hn : n ≤ p) (hm : m ≤ p^t) : Grid m n (p*p+t) t where
  pos i x := slot hn t i x
  row := by
    intro i j x y h
    have e := congrArg Fin.val h
    have hdiv (a : Fin n) (w : ℕ) : (slot hn t w a).val / p = a.val := by
      have hp := (Fact.out : Nat.Prime p).pos
      change (a.val*p + idx p t w a) / p = a.val
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hp,
        Nat.div_eq_of_lt (show idx p t w a < p from Nat.mod_lt _ hp), zero_add]
    apply Fin.ext
    rw [← hdiv x i,e,hdiv]
  few := by
    intro i j h
    refine (card_le_card ?_).trans (fewIdx hn hm i j h)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, Nat.add_left_cancel
      (congrArg Fin.val (mem_filter.mp hx).2 : x.val*p+idx p t i x = x.val*p+idx p t j x)⟩
end Prg

namespace Prg
open Cslib Cslib.BitString OMA.S_prg_ac0_parity
variable {m k t a l p n s : ℕ}

def rounds (m : ℕ) := 2 * (Nat.log 2 m + 1) + 4
def width (k t : ℕ) := 2 * (4 * (t^k*t))^2 + 1
def rows (k m : ℕ) := rounds m * width k (rounds m)
theorem rounds_pos (m : ℕ) : 1 ≤ rounds m := by unfold rounds; omega
theorem rows_ge (k m : ℕ) : rounds m ≤ rows k m :=
  Nat.le_mul_of_pos_right _ (by unfold width;omega)
theorem budget (m : ℕ) : 4*m*(1+2*m) ≤ 2^(rounds m) ∧ m ≤ 2^(rounds m) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  unfold rounds
  rw [pow_add, Nat.mul_comm 2 (Nat.log 2 m + 1), pow_mul]
  have h' := Nat.pow_le_pow_left (show m+1 ≤ 2^(Nat.log 2 m+1) from h) 2
  constructor <;> nlinarith

theorem chooseP (k m : ℕ) : ∃ p, Nat.Prime p ∧ rows k m < p ∧ p ≤ 2 * rows k m :=
  Nat.exists_prime_lt_and_le_two_mul _ (ne_of_gt (lt_of_lt_of_le (rounds_pos m) (rows_ge k m)))
-- 素数的选择只用于确定种子长度。生成算法由长度的整数平方根恢复该素数。
def prime (k m : ℕ) := Classical.choose (chooseP k m)
def seed (k m : ℕ) := prime k m * prime k m + rounds m

theorem cost (k m : ℕ) : seed k m ≤ (4*33^2+1)*rounds m ^ (2 * (1+(k+1)*2)) := by
  let t := rounds m
  have ht : 1 ≤ t := rounds_pos m
  have hu : 1 ≤ (t^(k+1))^2 := one_le_pow₀ (one_le_pow₀ ht)
  have hw : width k t ≤ 33*(t^(k+1))^2 := by
    unfold width
    rw [← pow_succ,mul_pow]
    omega
  let u := t ^ (1+(k+1)*2)
  have hu' : t ≤ u := by unfold u; rw [pow_add,pow_one,pow_mul];exact Nat.le_mul_of_pos_right _ hu
  have hp : prime k m ≤ 2*33*u := by
    apply (Classical.choose_spec (chooseP k m)).2.2.trans
    change 2*(t*width k t) ≤ 2*33*u
    unfold u
    rw [pow_add,pow_one,pow_mul]
    nlinarith [Nat.mul_le_mul_left t hw]
  have htt : t ≤ u^2 := by nlinarith
  change prime k m * prime k m + t ≤ (4*33^2+1)*t ^ (2 * (1+(k+1)*2))
  rw [Nat.mul_comm 2 (1+_),pow_mul]
  change _ ≤ (4*33^2+1)*u^2
  nlinarith [Nat.pow_le_pow_left hp 2]

open Filter in
theorem subpoly (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, (seed k m : ℝ) ≤ (m : ℝ) ^ ε := by
  let d := 2 * (1+(k+1)*2)
  let c : ℝ := 8 / Real.log 2
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have cp : 0 < c := by unfold c; positivity
  have h := (((isLittleO_log_rpow_rpow_atTop (d : ℝ) hε).const_mul_left
    ((4*33^2+1)*c^d)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventuallyLE
  apply eventually_atTop.1
  filter_upwards [h,eventually_ge_atTop 2] with m hm hm2
  have hpos := Nat.log_pos (by decide : 1 < 2) hm2
  have hx := Real.log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 m))
      (show (2:ℝ)^(Nat.log 2 m) ≤ m by exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0))
  rw [Real.log_pow] at hx
  have ht : (rounds m : ℝ) ≤ c * Real.log m := by
    unfold rounds c
    push_cast
    rw [div_mul_eq_mul_div,le_div_iff₀ lp]
    have : (1:ℝ) ≤ Nat.log 2 m := by exact_mod_cast hpos
    nlinarith
  have hc : (seed k m : ℝ) ≤ (4*33^2+1)*(rounds m : ℝ)^d := by exact_mod_cast cost k m
  simp only [Function.comp_apply,Real.rpow_natCast,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) ε)] at hm
  refine hc.trans (le_trans ?_ ((le_abs_self _).trans hm))
  rw [mul_assoc,← mul_pow]
  gcongr

abbrev Word := List Bool

def lead (x : Word) := (x.takeWhile id).length
def lenSeed (x : Word) := x.length - (lead x + 1)
def fieldSize (x : Word) := max 1 (Nat.sqrt (lenSeed x))
def nr (x : Word) := lenSeed x - fieldSize x * fieldSize x

def readRow (x : Word) (i r : ℕ) : Bool :=
  x.getD (lead x + 1 + (r*fieldSize x + idx (fieldSize x) (nr x) i r)) false

def majorityBit (k : ℕ) (x : Word) (i b : ℕ) : Bool :=
  let w := width k (nr x)
  decide ((w+1)/2 ≤ ∑ j ∈ range w, (readRow x i (j+w*b)).toNat)

def outBit (k : ℕ) (x : Word) (i : ℕ) : Bool :=
  decide ((∑ b ∈ range (nr x), (majorityBit k x i b).toNat) % 2 = 1)

def generate (k : ℕ) (x : Word) : Word := List.ofFn (fun i : Fin (lead x) => outBit k x i)

theorem goodLead (m : ℕ) (r : Word) : lead (unary m ++ r) = m := by
  induction m with
  | zero => simp [lead, unary]
  | succ m ih =>
    rw [show unary (m+1) ++ r = true :: (unary m ++ r) by simp [unary,List.replicate_succ]]
    simp [lead] at ih ⊢
    exact ih

theorem enc (m : ℕ) (r : B (p*p+t)) (ht : t ≤ p) (hp : 1 ≤ p) :
    fieldSize (unary m ++ List.ofFn r) = p ∧ nr (unary m ++ List.ofFn r) = t := by
  have h : lenSeed (unary m ++ List.ofFn r) = p*p+t := by
    rw [lenSeed,goodLead]
    simp [unary]; omega
  have hf : fieldSize (unary m ++ List.ofFn r) = p := by
    rw [fieldSize,h,Nat.sqrt_add_eq p (by omega),max_eq_right hp]
  rw [nr,h,hf,Nat.add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

theorem correct [Fact p.Prime] (hn : t*width k t ≤ p) (hm : m ≤ p^t)
    (r : B (p*p+t)) :
    generate k (unary m ++ List.ofFn r) =
      List.ofFn ((design hn hm).gen (hard t (width k t)) r) := by
  have ht : t ≤ p := (Nat.le_mul_of_pos_right t (show 0 < width k t by unfold width;omega)).trans hn
  obtain ⟨hf,hr⟩ := enc m r ht (Fact.out : Nat.Prime p).pos
  let x := unary m ++ List.ofFn r
  have read (i : Fin m) (j : Fin (t*width k t)) :
      readRow x i j = r ((design hn hm).pos i j) := by
    unfold readRow
    rw [show lead x = m from goodLead _ _,show fieldSize x = p from hf,show nr x = t from hr]
    have he : (unary m).length = m+1 := by simp [unary]
    let u := (design hn hm).pos i j
    change (unary m ++ List.ofFn r).getD (m+1+u.val) false = r u
    rw [List.getD_append_right _ _ _ _ (by omega),he,Nat.add_sub_cancel_left,
      List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos u.isLt]
    rfl
  have bit (i : Fin m) (b : Fin t) :
      majorityBit k x i b =
      majority (width k t) (block (fun j => r ((design hn hm).pos i j)) b) := by
    apply Bool.eq_iff_iff.mpr
    rw [majority_eq_true_iff,weight_eq_sum_toNat]
    unfold majorityBit
    rw [show nr x = t from hr]
    simp only [decide_eq_true_eq]
    rw [← Fin.sum_univ_eq_sum_range]
    apply iff_of_eq
    exact congrArg (fun y => (width k t + 1) / 2 ≤ y) (sum_congr rfl (by
      intro j _
      exact congrArg Bool.toNat (read i (finProdFinEquiv (b,j)))))
  unfold generate
  rw [goodLead]
  apply congrArg List.ofFn
  funext i
  change outBit k x i = parity t (fun b =>
    majority (width k t) (block (fun j => r ((design hn hm).pos i j)) b))
  unfold outBit
  rw [show nr x = t from hr,← Fin.sum_univ_eq_sum_range]
  simp only [bit]
  exact congrArg (fun n : ℕ => decide (n % 2 = 1)) (weight_eq_sum_toNat _).symm

theorem finish (h : ∀ k, PolyTimeFun (generate k)) : type_of% @OMA.S_prg_ac0_parity.main := by
  intro k
  refine ⟨generate k,seed k,h k,subpoly k,fun m => ?_⟩
  let p := prime k m
  have hp : Nat.Prime p ∧ rows k m < p ∧ p ≤ 2 * rows k m :=
    Classical.choose_spec (chooseP k m)
  let _ : Fact p.Prime := ⟨hp.1⟩
  have hn : rounds m * width k (rounds m) ≤ p := hp.2.1.le
  have hm := (budget m).2.trans (Nat.pow_le_pow_left hp.1.two_le (rounds m))
  change (∀ r : B (p*p+rounds m), _) ∧ _
  constructor
  · intro r
    exact (congrArg List.length (correct hn hm r)).trans List.length_ofFn
  · intro C _ hd hc
    have hℓ : Odd (width k (rounds m)) := ⟨_,rfl⟩
    have hs : 4*((rounds m : ℝ)^k*rounds m) ≤ √(width k (rounds m)) := by
      apply Real.le_sqrt_of_sq_le
      unfold width
      push_cast
      nlinarith [sq_nonneg (4*((rounds m : ℝ)^k*rounds m))]
    have h' := advantage C hd hc (rounds_pos m) hℓ hs (design hn hm) (budget m).1
    simp only [← correct hn hm] at h'
    exact h'
end Prg

namespace Prg
open OMA.S_prg_ac0_parity

namespace Machine
open Turing
abbrev L := List Bool
abbrev Mem := ℕ → L
abbrev Pred := Option Bool → Bool
inductive Cmd where
  | push (i : ℕ) (b : Bool)
  | pop (i : ℕ)
  | test (i : ℕ) (p : Pred) (a b : Cmd)
  | seq (a b : Cmd)
  | loop (i : ℕ) (a : Cmd)

open Cmd Function
inductive Run : Cmd → Mem → Mem → ℕ → Prop
  | push (s : Mem) (i b) : Run (.push i b) s (update s i (b :: s i)) 1
  | pop (s : Mem) (i) : Run (.pop i) s (update s i (s i).tail) 1
  | yes {i : ℕ} {p : Pred} {a b : Cmd} {s u : Mem} {n : ℕ} (h : p (s i).head? = true) (r : Run a s u n) :
      Run (.test i p a b) s u (n+1)
  | no {i : ℕ} {p : Pred} {a b : Cmd} {s u : Mem} {n : ℕ} (h : p (s i).head? = false) (r : Run b s u n) :
      Run (.test i p a b) s u (n+1)
  | seq {a b s v u n m} (r : Run a s v n) (t : Run b v u m) :
      Run (.seq a b) s u (n+m+1)
  | done {i a} {s : Mem} (h : s i = []) : Run (.loop i a) s s 1
  | step {i a} {s v u : Mem} {n m} (h : s i ≠ []) (r : Run a s v n)
      (t : Run (.loop i a) v u m) : Run (.loop i a) s u (n+m+1)
  | mono {a s v n m} (r : Run a s v n) (h : n ≤ m) : Run a s v m

def limit : Cmd → ℕ
  | .push i _ | .pop i => i
  | .test i _ a b => max i (max (limit a) (limit b))
  | .seq a b => max (limit a) (limit b)
  | .loop i a => max i (limit a)

abbrev Code := List Cmd

open scoped Classical in
def points : Cmd → Code → Finset Code
  | .push i b, k => {push i b :: k}
  | .pop i, k => {pop i :: k}
  | .test i p a b, k => insert (test i p a b :: k) (points a k ∪ points b k)
  | .seq a b, k => insert (seq a b :: k) (points a (b::k) ∪ points b k)
  | .loop i a, k => insert (loop i a :: k) (points a (loop i a :: k))

theorem here (a : Cmd) (k : Code) : a::k ∈ points a k := by
  classical
  cases a <;> simp [points]

variable (N : ℕ) (P : Finset Code)
abbrev K (N : ℕ) := Fin (N+1)
abbrev Z (N : ℕ) := fun _ : K N => Bool
abbrev Conf := TM2.Cfg (Z N) P (Option Bool)
abbrev St := TM2.Stmt (Z N) P (Option Bool)
def atReg (i : ℕ) : K N := Fin.ofNat _ i
theorem atReg_eq {i : ℕ} (h : i ≤ N) : (atReg N i).val = i := Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

open scoped Classical in
def loc (k : Code) : Option P := if h : k ∈ P then some ⟨k,h⟩ else none
def conf (k : Code) (s : Mem) : Conf N P := ⟨loc P k,none,fun i => s i.val⟩

def jump (k : Code) : St N P :=
  .load (fun _ => none) (match loc P k with
    | some l => .goto (fun _ => l)
    | none => .halt)
def instr : Code → St N P
  | [] => .halt
  | .push i b :: k => .push (atReg N i) (fun _ => b) (jump N P k)
  | .pop i :: k => .pop (atReg N i) (fun _ _ => none) (jump N P k)
  | .test i p a b :: k => .peek (atReg N i) (fun _ x => x)
      (.branch p (jump N P (a::k)) (jump N P (b::k)))
  | .seq a b :: k => jump N P (a::b::k)
  | .loop i a :: k => .peek (atReg N i) (fun _ x => x)
      (.branch Option.isSome (jump N P (a :: loop i a :: k)) (jump N P k))
def prog (l : P) := instr N P l.val

def advance : Option (Conf N P) → Option (Conf N P) := flip bind (TM2.step (prog N P))
def Goes (x y : Conf N P) (n : ℕ) :=
  ∃ j ≤ n, (advance N P)^[j] (some x) = some y
variable {N P}
theorem Goes.one {x y : Conf N P} (h : TM2.step (prog N P) x = some y) : Goes N P x y 1 :=
  ⟨1,le_rfl,h⟩
theorem Goes.thenGo {x y z : Conf N P} {n m : ℕ} (h : Goes N P x y n) (g : Goes N P y z m) :
    Goes N P x z (n+m) := by
  obtain ⟨i,hi,hx⟩ := h
  obtain ⟨j,hj,hy⟩ := g
  exact ⟨j+i,by omega,by rw [Function.iterate_add_apply,hx,hy]⟩
theorem Goes.mono {x y : Conf N P} {n m : ℕ} (h : Goes N P x y n) (hm : n ≤ m) :
    Goes N P x y m := by
  obtain ⟨i,hi,hx⟩ := h
  exact ⟨i,hi.trans hm,hx⟩

theorem jump_ok (k : Code) (x : Option Bool) (s : Mem) :
    TM2.stepAux (jump N P k) x (fun i => s i.val) = conf N P k s := by
  unfold jump conf
  cases loc P k <;> rfl

theorem upd_eq {i : ℕ} (hi : i ≤ N) (s : Mem) (v : L) :
    update (fun j : K N => s j.val) (atReg N i) v =
      fun j => update s i v j.val := by
  funext j
  by_cases h : j = atReg N i
  · subst j; simp [atReg_eq N hi]
  · have hj : j.val ≠ i := fun e => h (Fin.ext (e.trans (atReg_eq N hi).symm))
    rw [update_of_ne h, update_of_ne hj]

theorem first {k : Code} {v : Conf N P} {s : Mem}
    (hk : k ∈ P) (h : TM2.stepAux (instr N P k) none (fun j => s j.val) = v) :
    Goes N P (conf N P k s) v 1 := by
  apply Goes.one
  simp only [conf,loc,dif_pos hk,TM2.step,prog,h]

theorem loopTest {i : ℕ} {a : Cmd} {k : Code} {s : Mem}
    (hk : loop i a :: k ∈ P) (hi : i ≤ N) :
    Goes N P (conf N P (loop i a :: k) s)
      (conf N P (if s i = [] then k else a :: loop i a :: k) s) 1 := by
  apply first hk
  simp only [instr, TM2.stepAux, atReg_eq N hi, jump_ok]
  cases s i <;> simp

-- 每个控制点用剩余指令表标识。程序只访问 points 中的控制点和 limit 以内的栈。
theorem simulation {c : Cmd} {s v : Mem} {m : ℕ} (h : Run c s v m)
    (hn : limit c ≤ N) (k : Code) (hk : points c k ⊆ P) :
    Goes N P (conf N P (c::k) s) (conf N P k v) m := by
  classical
  induction h generalizing k with
  | push s i b =>
    apply first (hk (here _ _))
    change i ≤ N at hn
    simp only [instr,TM2.stepAux,atReg_eq N hn,upd_eq hn, jump_ok]
  | pop s i =>
    apply first (hk (here _ _))
    change i ≤ N at hn
    simp only [instr,TM2.stepAux,atReg_eq N hn,upd_eq hn, jump_ok]
  | @yes i p a b s u n h _ ih =>
    have h₀ := hk (here _ _)
    simp only [points,insert_subset_iff,union_subset_iff] at hk
    simp only [limit,max_le_iff] at hn
    have H : Goes N P (conf N P (test i p a b::k) s) (conf N P (a::k) s) 1 := by
      apply first h₀
      simp only [instr,TM2.stepAux,atReg_eq N hn.1,h,cond_true,jump_ok]
    exact (H.thenGo (ih hn.2.1 k hk.2.1)).mono (by omega)
  | @no i p a b s u n h _ ih =>
    have h₀ := hk (here _ _)
    simp only [points,insert_subset_iff,union_subset_iff] at hk
    simp only [limit,max_le_iff] at hn
    have H : Goes N P (conf N P (test i p a b::k) s) (conf N P (b::k) s) 1 := by
      apply first h₀
      simp only [instr,TM2.stepAux,atReg_eq N hn.1,h,cond_false,jump_ok]
    exact (H.thenGo (ih hn.2.2 k hk.2.2)).mono (by omega)
  | @seq a b s v u n m _ _ ih jh =>
    have H : Goes N P (conf N P (seq a b::k) s) (conf N P (a::b::k) s) 1 :=
      first (hk (here _ _)) (jump_ok _ _ _)
    simp only [points,insert_subset_iff,union_subset_iff] at hk
    simp only [limit,max_le_iff] at hn
    exact ((H.thenGo (ih hn.1 _ hk.2.1)).thenGo (jh hn.2 _ hk.2.2)).mono (by omega)
  | @done i a s h =>
    have h' := loopTest (s := s) (hk (here _ _)) (le_trans (le_max_left _ _) hn)
    rwa [if_pos h] at h'
  | @step i a s v u n m h _ _ ih jh =>
    have H := loopTest (s := s) (hk (here _ _)) (le_trans (le_max_left _ _) hn)
    rw [if_neg h] at H
    have hk' : points a (loop i a :: k) ⊆ P := by
      simp only [points,insert_subset_iff] at hk
      exact hk.2
    exact ((H.thenGo (ih (le_trans (le_max_right _ _) hn) _ hk')).thenGo
      (jh hn k hk)).mono (by omega)
  | mono _ h ih => exact (ih hn k hk).mono h

open scoped Classical in
def labels (c : Cmd) := insert ([] : Code) (points c [])
theorem entry (c : Cmd) : [c] ∈ labels c := by
  classical
  exact mem_insert_of_mem (here c [])

def machine (c : Cmd) : FinTM2 where
  K := K (limit c + 1)
  k₀ := 0
  k₁ := 1
  Γ := Z (limit c + 1)
  Λ := ↥(labels c)
  main := ⟨[c],entry c⟩
  σ := Option Bool
  initialState := none
  m := prog (limit c + 1) (labels c)

def single (i : ℕ) (x : L) : Mem := fun j => if j = i then x else []

theorem poly (f : L → L) (c : Cmd) (p : Polynomial ℕ)
    (h : ∀ x, Run c (single 0 x) (single 1 (f x)) (p.eval x.length)) : PolyTimeFun f := by
  classical
  let N := limit c + 1
  let P := labels c
  have hlast : [] ∈ P := mem_insert_self _ _
  have he (x : L) : initList (machine c) x = conf N P [c] (single 0 x) := by
    simp only [initList,conf,loc,dif_pos (show [c] ∈ P from entry c)]
    congr 1
    funext i
    change K N at i
    by_cases hi : i = 0
    · subst i; rfl
    · simp [machine,hi,single,N,show i.val ≠ 0 from fun h => hi (Fin.ext h)]
  have hh (x : L) : TM2.step (prog N P) (conf N P [] (single 1 x)) =
      some (haltList (machine c) x) := by
    simp only [conf,loc,dif_pos hlast,TM2.step,prog,instr,TM2.stepAux,haltList]
    congr 2
    funext i
    by_cases hi : i = 1
    · subst i; rfl
    · simp [single,machine,N,hi,show i.val ≠ 1 from fun h => hi (Fin.ext h)]
  let aux : TM2ComputableAux Bool Bool :=
    { tm := machine c, inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _ }
  have hr (x : L) : Nonempty (TM2OutputsInTime (machine c) x (some (f x))
      ((p+1).eval x.length)) := by
    obtain ⟨j,hj,heq⟩ := simulation (N := N) (P := P) (h x) (Nat.le_succ _) []
      (subset_insert _ _)
    refine ⟨{ steps := j+1, steps_le_m := by simpa using Nat.succ_le_succ hj,
              evals_in_steps := ?_ }⟩
    change (advance N P)^[j+1] (some (initList (machine c) x)) = _
    rw [he,Function.iterate_succ_apply',heq]
    exact hh _
  let cert : TM2ComputableInPolyTime (id : L → L) id f :=
    { toTM2ComputableAux := aux, time := p+1, outputsFun := fun x => by
        change TM2OutputsInTime (machine c) (x.map id) (some ((f x).map id)) ((p+1).eval x.length)
        erw [List.map_id,List.map_id]
        exact Classical.choice (hr x) }
  exact ⟨cert,fun _ => inferInstanceAs (Finite Bool)⟩

abbrev wr (s : Mem) (i : ℕ) (x : L) := update s i x

theorem write {s u : Mem} {i : ℕ} {x : L} (h : u i = x) (g : ∀ j, j ≠ i → u j = s j) :
    u = wr s i x := by
  funext j
  by_cases e : j = i
  · subst j; simpa [wr] using h
  · rw [g j e,wr,update_of_ne e]

def clear (i : ℕ) := loop i (pop i)
theorem clearRun (i : ℕ) (s : Mem) :
    Run (clear i) s (wr s i []) (2*(s i).length+1) := by
  generalize h : s i = l
  induction l generalizing s with
  | nil =>
    have h' : wr s i [] = s := by rw [wr,← h,update_eq_self]
    rw [h']
    exact Run.done h
  | cons b l ih =>
    have H := ih (update s i (s i).tail) (by simp [h])
    rw [wr,update_idem] at H
    exact (Run.step (by simp [h]) (Run.pop s i) H).mono (by simp;omega)

def readPush (i j : ℕ) := test i (fun x => x.getD false) (push j true) (push j false)
theorem readPushRun (i j : ℕ) (s : Mem) (b : Bool) (l : L) (h : s i = b::l) :
    Run (readPush i j) s (wr s j (b::s j)) 2 := by
  cases b
  · exact Run.no (by simp [h]) (Run.push _ _ _)
  · exact Run.yes (by simp [h]) (Run.push _ _ _)

def move (i j : ℕ) := loop i (seq (readPush i j) (pop i))
theorem moveRun (s : Mem) {i j : ℕ} (hij : i ≠ j) :
    Run (move i j) s (wr (wr s i []) j ((s i).reverse ++ s j)) (5*(s i).length+1) := by
  generalize h : s i = l
  induction l generalizing s with
  | nil =>
    have hu : wr (wr s i []) j ([].reverse ++ s j) = s := by
      simp only [List.reverse_nil,List.nil_append,wr]
      simp only [← h,update_eq_self]
    rw [hu]
    exact Run.done h
  | cons b l ih =>
    let v := wr (wr s j (b::s j)) i l
    have h₁ : Run (seq (readPush i j) (pop i)) s v 4 := by
      have := Run.seq (readPushRun i j s b l h) (Run.pop _ i)
      simpa [v,wr,h,update_of_ne hij] using this
    have H := ih v (by simp [v,wr])
    have e : wr (wr v i []) j (l.reverse ++ v j) =
        wr (wr s i []) j ((b::l).reverse ++ s j) := by
      funext r
      by_cases h₁ : r = j
      · subst r; simp [wr,v,update_of_ne hij.symm]
      by_cases h₂ : r = i
      · subst r; simp [wr,v,update_of_ne hij]
      simp [wr,v,update_of_ne h₁,update_of_ne h₂]
    rw [e] at H
    exact (Run.step (by simp [h]) h₁ H).mono (by simp;omega)

def transfer (i j t : ℕ) := seq (move i t) (move t j)
theorem transRun (s : Mem) {i j t : ℕ} (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (ht : s t = []) : Run (transfer i j t) s (wr (wr s i []) j (s i ++ s j))
      (10*(s i).length+3) := by
  have h := Run.seq (moveRun s hit) (moveRun _ hjt.symm)
  simp only [wr,update_self,update_of_ne hjt,update_of_ne hij.symm,ht,List.append_nil,
    List.reverse_reverse,List.length_reverse, update_idem] at h
  have h' : update (update s i []) t [] = update s i [] := by
    have hh : (update s i [] : Mem) t = [] := by simp [update_of_ne hit.symm,ht]
    exact (congrArg (update (update s i []) t) hh.symm).trans (update_eq_self _ _)
  rw [h'] at h
  exact h.mono (by omega)

def splitMove (i j k : ℕ) := loop i (seq (seq (readPush i j) (readPush i k)) (pop i))
theorem splitRun (s : Mem) {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Run (splitMove i j k) s
      (wr (wr (wr s i []) j ((s i).reverse ++ s j)) k ((s i).reverse ++ s k))
      (8*(s i).length+1) := by
  generalize h : s i = l
  induction l generalizing s with
  | nil =>
    have hu : wr (wr (wr s i []) j ([].reverse ++ s j)) k ([].reverse ++ s k) = s := by
      simp only [List.reverse_nil,List.nil_append,wr]
      simp only [← h,update_eq_self]
    rw [hu]
    exact Run.done h
  | cons b l ih =>
    let v := wr (wr (wr s j (b::s j)) k (b::s k)) i l
    have h₁ : Run (seq (seq (readPush i j) (readPush i k)) (pop i)) s v 7 := by
      have := Run.seq (Run.seq (readPushRun i j s b l h)
        (readPushRun i k _ b l (by simp [wr,update_of_ne hij,h]))) (Run.pop _ i)
      simpa [v,wr,h,update_of_ne hij,update_of_ne hik,update_of_ne hjk.symm] using this
    have H := ih v (by simp [v,wr])
    have e : wr (wr (wr v i []) j (l.reverse ++ v j)) k (l.reverse ++ v k) =
        wr (wr (wr s i []) j ((b::l).reverse ++ s j)) k ((b::l).reverse ++ s k) := by
      funext r
      by_cases h₁ : r = j
      · subst r; simp [wr,v,update_of_ne hij.symm,update_of_ne hjk]
      by_cases h₂ : r = i
      · subst r; simp [wr,v,update_of_ne hij,update_of_ne hik]
      by_cases h₃ : r = k
      · subst r; simp [wr,v,update_of_ne hik.symm]
      simp [wr,v,update_of_ne h₁,update_of_ne h₂,update_of_ne h₃]
    rw [e] at H
    exact (Run.step (by simp [h]) h₁ H).mono (by simp;omega)

def copy (i j t : ℕ) := seq (move i t) (splitMove t i j)
theorem copyRun (s : Mem) {i j t : ℕ} (hij : i ≠ j) (hit : i ≠ t) (hjt : j ≠ t)
    (ht : s t = []) (hj : s j = []) : Run (copy i j t) s (wr s j (s i))
      (13*(s i).length+3) := by
  have h := Run.seq (moveRun s hit) (splitRun _ hit.symm hjt.symm hij)
  simp only [wr,update_self,update_of_ne hjt,update_of_ne hij.symm,update_of_ne hit,ht,hj,
    List.append_nil,List.reverse_reverse,List.length_reverse,update_idem] at h
  have h' : update (update s i []) t [] = update s i [] := by
    have hh : (update s i [] : Mem) t = [] := by simp [update_of_ne hit.symm,ht]
    exact (congrArg (update (update s i []) t) hh.symm).trans (update_eq_self _ _)
  rw [h',update_idem,update_eq_self] at h
  exact h.mono (by omega)

theorem Run.growth {c : Cmd} {s u : Mem} {n : ℕ} (r : Run c s u n) (i : ℕ) :
    (u i).length ≤ (s i).length + n := by
  induction r with
  | push s j b =>
    by_cases e : i = j
    · subst j; simp
    · simp [update_of_ne e]
  | pop s j =>
    by_cases e : i = j
    · subst j; simp; omega
    · simp [update_of_ne e]
  | _ => omega

structure Ctx (α : Type) where
  size : α → ℕ
  num : ℕ
  val : α → Mem

variable {α β : Type} {A : Ctx α} {B : Ctx β} {f g : α → L} {u v : α → ℕ}
abbrev Pol := Polynomial ℕ
open Polynomial
def Small (A : Ctx α) (u : α → ℕ) := ∃ p : Pol, ∀ x, u x ≤ p.eval (A.size x)
def Ready (A : Ctx α) (x : α) (j : ℕ) (s : Mem) :=
  (∀ i, i < A.num → s i = A.val x i) ∧ (∀ i, j ≤ i → s i = [])
-- 目标栈 j 及其上方的临时栈初始为空。执行后只有栈 j 的内容改变。
def WC (A : Ctx α) (f : α → L) := ∀ j, A.num ≤ j → ∃ (c : Cmd) (p : Pol),
  ∀ x s, Ready A x j s → Run c s (wr s j (f x)) (p.eval (A.size x))

theorem Ready.wr {x : α} {j : ℕ} {s : Mem} (h : Ready A x j s)
    (hj : A.num ≤ j) (l : L) : Ready A x (j+1) (update s j l) := by
  exact ⟨fun i hi => by rw [update_of_ne (by omega : i ≠ j),h.1 i hi],
    fun i hi => by rw [update_of_ne (by omega : i ≠ j),h.2 i (by omega)]⟩

theorem WC.small (h : WC A f) : Small A (fun x => (f x).length) := by
  obtain ⟨c,p,r⟩ := h A.num le_rfl
  refine ⟨p,fun x => ?_⟩
  let s : Mem := fun i => if i < A.num then A.val x i else []
  have hs : Ready A x A.num s := ⟨fun i hi => if_pos hi,fun i hi => if_neg (by omega)⟩
  simpa [wr,s] using (r x s hs).growth A.num

def Extends (A : Ctx α) (B : Ctx β) (e : β → α) :=
  A.num ≤ B.num ∧ (∀ x, B.size x = A.size (e x)) ∧ ∀ x i, i < A.num → B.val x i = A.val (e x) i

theorem WC.lift {e : β → α} (h : WC A f) (he : Extends A B e) :
    WC B (fun x => f (e x)) := by
  intro j hj
  obtain ⟨c,p,r⟩ := h j (he.1.trans hj)
  refine ⟨c,p,fun x s hs => ?_⟩
  rw [he.2.1]
  exact r _ _ ⟨fun i hi => (hs.1 i (hi.trans_le he.1)).trans (he.2.2 x i hi),hs.2⟩

theorem varWC (i : ℕ) (hi : i < A.num) (hf : ∀ x, A.val x i = f x)
    (hb : Small A (fun x => (f x).length)) : WC A f := by
  obtain ⟨p,hp⟩ := hb
  intro j hj
  refine ⟨copy i j (j+1),C 13*p+C 3,fun x s hs => ?_⟩
  have h := copyRun s (by omega : i ≠ j) (by omega : i ≠ j+1) (by omega)
    (hs.2 _ (by omega)) (hs.2 _ le_rfl)
  rw [hs.1 _ hi,hf] at h
  exact h.mono (by simp; have := hp x; omega)

theorem emptyWC (A : Ctx α) : WC A (fun _ => []) := by
  intro j hj
  refine ⟨clear j,1,fun x s h => ?_⟩
  simpa [h.2 j le_rfl] using clearRun j s

theorem WC.cons (b : Bool) (h : WC A f) : WC A (fun x => b :: f x) := by
  intro j hj
  obtain ⟨c,p,r⟩ := h j hj
  refine ⟨seq c (push j b),p+1+1,fun x s hs => ?_⟩
  simpa [wr] using Run.seq (r x s hs) (Run.push _ j b)

theorem WC.tail (h : WC A f) : WC A (fun x => (f x).tail) := by
  intro j hj
  obtain ⟨c,p,r⟩ := h j hj
  refine ⟨seq c (pop j),p+1+1,fun x s hs => ?_⟩
  simpa [wr] using Run.seq (r x s hs) (Run.pop _ j)

theorem undo (s : Mem) (i : ℕ) (v : L) (h : s i = []) : wr (wr s i v) i [] = s := by
  rw [wr,wr,update_idem,← h,update_eq_self]

theorem WC.branch {z : α → L} (p : Pred) (h : WC A z) (hf : WC A f) (hg : WC A g) :
    WC A (fun x => if p (z x).head? then f x else g x) := by
  intro j hj
  obtain ⟨a,r,ha⟩ := h j hj
  obtain ⟨b,u,hb⟩ := hf j hj
  obtain ⟨c,v,hc⟩ := hg j hj
  obtain ⟨q,hq⟩ := h.small
  refine ⟨seq a (test j p (seq (clear j) b) (seq (clear j) c)),r+C 2*q+u+v+C 4,fun x s hs => ?_⟩
  have he := clearRun j (wr s j (z x))
  rw [undo s j _ (hs.2 _ le_rfl),wr,update_self] at he
  have hq' := hq x
  dsimp only at hq' ⊢
  by_cases hh : p (z x).head? = true
  · rw [if_pos hh]
    exact (Run.seq (ha x s hs) (Run.yes (p := p) (i := j) (b := seq (clear j) c) (by simpa [wr] using hh)
      (he.seq (hb x s hs)))).mono (by simp;omega)
  · rw [if_neg hh]
    exact (Run.seq (ha x s hs) (Run.no (p := p) (i := j) (a := seq (clear j) b) (by simpa [wr] using hh)
      (he.seq (hc x s hs)))).mono (by simp;omega)

theorem WC.rev (h : WC A f) : WC A (fun x => (f x).reverse) := by
  intro j hj
  obtain ⟨c,p,r⟩ := h (j+1) (by omega)
  obtain ⟨q,hq⟩ := h.small
  refine ⟨seq c (move (j+1) j),p+C 5*q+C 2,fun x s hs => ?_⟩
  have hr := r x s ⟨hs.1,fun i hi => hs.2 i (by omega)⟩
  have hh := Run.seq hr (moveRun _ (by omega : j+1 ≠ j))
  rw [undo s _ _ (hs.2 _ (by omega))] at hh
  simp only [wr,update_self,update_of_ne (by omega : j ≠ j+1),hs.2 _ le_rfl,List.append_nil] at hh
  exact hh.mono (by simp;have := hq x;dsimp only at this;omega)

def body (j : ℕ) (c : Cmd) :=
  seq (seq (seq c (clear j)) (transfer (j+2) j (j+3))) (pop (j+1))
def state (s : Mem) (j : ℕ) (u w : L) := wr (wr s j u) (j+1) w

theorem bodyRun {j : ℕ} {c : Cmd} {s : Mem} {x w y : L} {r d : ℕ}
    (h₂ : s (j+2) = []) (h₃ : s (j+3) = [])
    (hx : x.length ≤ d) (hy : y.length ≤ d)
    (h : Run c (state s j x w) (wr (state s j x w) (j+2) y) r) :
    Run (body j c) (state s j x w) (state s j y w.tail) (r+12*d+8) := by
  let a := wr (state s j x w) (j+2) y
  let b := wr a j []
  have ht : b (j+3) = [] := by simp [b,a,state,wr,update_of_ne,h₃]
  have H := ((h.seq (clearRun j a)).seq (transRun b (by omega : j+2 ≠ j)
    (by omega : j+2 ≠ j+3) (by omega : j ≠ j+3) ht)).seq (Run.pop _ (j+1))
  have hx' : a j = x := by simp [a,state,wr]
  have hy' : b (j+2) = y := by simp [b,a,wr]
  have hb : b j = [] := by simp [b,wr]
  rw [hx',hy',hb,List.append_nil] at H
  have eq : wr (wr b (j+2) []) j y = state s j y w := by
    funext i
    by_cases h₀ : i = j
    · subst i; simp [wr,state]
    by_cases h₁ : i = j+1
    · subst i; simp [wr,state,b,a]
    by_cases h₂' : i = j+2
    · subst i; simp [wr,state,h₂]
    simp [b,a,state,wr,update_of_ne h₀,update_of_ne h₁,update_of_ne h₂']
  rw [eq] at H
  have eq' : update (state s j y w) (j+1) ((state s j y w) (j+1)).tail = state s j y w.tail := by
    simp [state,wr]
  rw [eq'] at H
  exact H.mono (by omega)

theorem repeatRun {j : ℕ} {c : Cmd} {s : Mem} {w : L} {r d : ℕ} {v : ℕ → L}
    (h₁ : s (j+1) = []) (h₂ : s (j+2) = []) (h₃ : s (j+3) = [])
    (hv : ∀ i ≤ w.length, (v i).length ≤ d)
    (h : ∀ i < w.length,
      Run c (state s j (v i) (w.drop i)) (wr (state s j (v i) (w.drop i)) (j+2) (v (i+1))) r) :
    Run (loop (j+1) (body j c)) (state s j (v 0) w) (wr s j (v w.length))
      (w.length*(r+12*d+9)+1) := by
  suffices hh : ∀ n i, i+n = w.length →
      Run (loop (j+1) (body j c)) (state s j (v i) (w.drop i)) (wr s j (v w.length))
        (n*(r+12*d+9)+1) by simpa using hh w.length 0 (by simp)
  intro n
  induction n with
  | zero =>
    intro i hi
    simp only [Nat.add_zero] at hi
    subst i
    have he : state s j (v w.length) (List.drop w.length w) = wr s j (v w.length) := by
      rw [state,List.drop_length]
      have h' : wr s j (v w.length) (j+1) = [] := by simp [wr,h₁]
      exact (congrArg (update (wr s j (v w.length)) (j+1)) h'.symm).trans (update_eq_self _ _)
    rw [he,Nat.zero_mul,zero_add]
    exact Run.done (by simp [wr,h₁])
  | succ n ih =>
    intro i hi
    have hi' : i < w.length := by omega
    have hne : state s j (v i) (w.drop i) (j+1) ≠ [] := by
      simp [state,wr,hi']
    have H := bodyRun h₂ h₃ (hv i hi'.le) (hv (i+1) hi') (h i hi')
    rw [List.tail_drop] at H
    exact (Run.step hne H (ih (i+1) (by omega))).mono (by rw [Nat.succ_mul n];omega)

-- 循环按字长计次。若累积结果始终有多项式长度界，整个循环也有多项式时间界。
theorem WC.iter {w : α → L} (v : α → ℕ → L)
    (hw : WC A w) (hv : WC A (fun x => v x 0))
    (hb : ∃ q : Pol, ∀ x i, i ≤ (w x).length → (v x i).length ≤ q.eval (A.size x))
    (step : ∀ {β : Type} {B : Ctx β} {e : β → α}, Extends A B e →
      ∀ i : β → ℕ, (∀ y, i y < (w (e y)).length) →
      WC B (fun y => (w (e y)).drop (i y)) → WC B (fun y => v (e y) (i y)) →
      WC B (fun y => v (e y) (i y+1))) :
    WC A (fun x => v x (w x).length) := by
  obtain ⟨q,hq⟩ := hb
  obtain ⟨z,hz⟩ := hw.small
  intro j hj
  let β := (x : α) × (Fin (w x).length × Mem)
  let e := fun y : β => y.1
  let i := fun y : β => y.2.1.val
  let B : Ctx β := ⟨fun y => A.size (e y),j+2,
    fun y => state (fun k => if k < A.num then A.val (e y) k else y.2.2 k) j (v (e y) (i y)) ((w (e y)).drop (i y))⟩
  have hi (y : β) : i y < (w (e y)).length := y.2.1.isLt
  have he : Extends A B e := by
    refine ⟨by dsimp [B]; omega,fun _ => rfl,fun y a ha => ?_⟩
    simp [B,state,wr,ha,update_of_ne (by omega : a ≠ j),update_of_ne (by omega : a ≠ j+1)]
  have hclock : WC B (fun y => (w (e y)).drop (i y)) :=
    varWC (j+1) (by simp [B]) (by simp [B,state,wr])
      ⟨z,fun y => by simpa [B] using (Nat.sub_le (w (e y)).length (i y)).trans (hz (e y))⟩
  have hacc : WC B (fun y => v (e y) (i y)) :=
    varWC j (by simp [B]) (by simp [B,state,wr]) ⟨q,fun y => hq _ _ (hi y).le⟩
  obtain ⟨c,r,hc⟩ := step he i hi hclock hacc (j+2) le_rfl
  obtain ⟨a,pa,ha⟩ := hv j hj
  obtain ⟨b,pb,hh⟩ := hw (j+1) (by omega)
  refine ⟨seq (seq a b) (loop (j+1) (body j c)),
    pa+pb+1+(z*(r+C 12*q+C 9)+1)+1,fun x s hs => ?_⟩
  have init := (ha x s hs).seq (hh x _ (hs.wr hj (v x 0)))
  have hstep (u : ℕ) (hu : u < (w x).length) :
      let Y := state s j (v x u) ((w x).drop u)
      Run c Y (wr Y (j+2) (v x (u+1))) (r.eval (A.size x)) := by
    refine hc ⟨x,⟨u,hu⟩,s⟩ _ ⟨?_,?_⟩
    · intro k hk
      change k < j+2 at hk
      by_cases h₀ : k = j
      · subst k; simp [B,state,wr,e,i]
      by_cases h₁ : k = j+1
      · subst k; simp [B,state,wr,e,i]
      -- 保留输入区与临时栈之间各栈原有的内容。
      simp [B,state,wr,e,i,update_of_ne h₀,update_of_ne h₁]
      intro hlt; exact hs.1 _ hlt
    · intro k hk
      simp [state,wr,update_of_ne (by omega : k ≠ j),update_of_ne (by omega : k ≠ j+1),
        hs.2 k (by omega)]
  have hrun := repeatRun (s := s) (j := j) (v := v x) (w := w x)
    (hs.2 _ (by omega)) (hs.2 _ (by omega)) (hs.2 _ (by omega)) (hq x) hstep
  refine (init.seq hrun).mono ?_
  simp only [eval_add,eval_mul,eval_C,eval_one]
  dsimp only at hz
  have := Nat.mul_le_mul_right (r.eval (A.size x)+12*q.eval (A.size x)+9) (hz x)
  omega
end Machine
end Prg

namespace Prg
open OMA.S_prg_ac0_parity
namespace Machine
open Turing Function Cmd Polynomial
variable {α β : Type} {A : Ctx α} {B : Ctx β} {f g : α → L} {u v : α → ℕ}

def num (n : ℕ) : L := List.replicate n true
def NC (A : Ctx α) (u : α → ℕ) := WC A (fun x => num (u x))
def BC (A : Ctx α) (b : α → Bool) := WC A (fun x => [b x])
variable {b : α → Bool}

theorem NC.lift {e : β → α} (h : NC A u) (he : Extends A B e) : NC B (fun y => u (e y)) :=
  WC.lift (f := fun x => num (u x)) h he

theorem NC.small (h : NC A u) : Small A u := by
  simpa only [num,List.length_replicate] using (WC.small h)

theorem NC.eq (h : NC A u) (he : ∀ x, u x = v x) : NC A v := funext he ▸ h
theorem BC.eq {b' : α → Bool} (h : BC A b) (he : ∀ x, b x = b' x) : BC A b' := funext he ▸ h
theorem WC.eq (h : WC A f) (he : ∀ x, f x = g x) : WC A g := funext he ▸ h

theorem NC.inc (h : NC A u) : NC A (fun x => u x+1) := by
  simpa only [NC,num,List.replicate_succ] using (WC.cons true h)

theorem NC.dec (h : NC A u) : NC A (fun x => u x-1) := by
  simpa only [NC,num,List.tail_replicate] using (WC.tail h)

theorem cn (A : Ctx α) (n : ℕ) : NC A (fun _ => n) := by
  induction n with
  | zero => exact emptyWC A
  | succ n ih => exact ih.inc

theorem cb (A : Ctx α) (b : Bool) : BC A (fun _ => b) := WC.cons b (emptyWC A)

theorem BC.pick (h : BC A b) (hf : WC A f) (hg : WC A g) :
    WC A (fun x => if b x then f x else g x) :=
  WC.branch (fun x => x.getD false) h hf hg

theorem BC.iteN (h : BC A b) (hf : NC A u) (hg : NC A v) :
    NC A (fun x => if b x then u x else v x) := by
  apply WC.eq (h.pick hf hg)
  intro x
  dsimp only
  split <;> rfl

theorem BC.val (h : BC A b) : NC A (fun x => (b x).toNat) :=
  (h.iteN (cn A 1) (cn A 0)).eq (fun x => by cases b x <;> rfl)

theorem BC.iteB {a c : α → Bool} (h : BC A b) (ha : BC A a) (hc : BC A c) :
    BC A (fun x => if b x then a x else c x) := by
  apply WC.eq (h.pick ha hc)
  intro x
  dsimp only
  split <;> rfl

theorem byClock (hu : NC A u) (a : α → ℕ → ℕ)
    (h₀ : NC A (fun x => a x 0))
    (hb : ∃ q : Pol, ∀ x i, i ≤ u x → a x i ≤ q.eval (A.size x))
    (hs : ∀ {β : Type} {B : Ctx β} {e : β → α}, Extends A B e →
      ∀ i : β → ℕ, (∀ y, i y < u (e y)) → NC B (fun y => u (e y) - i y) →
        NC B (fun y => a (e y) (i y)) → NC B (fun y => a (e y) (i y+1))) :
    NC A (fun x => a x (u x)) := by
  have hh := WC.iter (A := A) (w := fun x => num (u x)) (fun x i => num (a x i))
    hu h₀ (by simpa only [num,List.length_replicate] using hb)
  simp only [num,List.length_replicate,List.drop_replicate] at hh
  exact hh (fun he i hi hw ha => hs he i hi hw ha)

theorem NC.sub (hu : NC A u) (hv : NC A v) : NC A (fun x => u x - v x) := by
  obtain ⟨p,hp⟩ := hu.small
  exact byClock hv (fun x i => u x - i) hu
    ⟨p,fun x i _ => (Nat.sub_le _ _).trans (hp x)⟩
    fun _ _ _ _ ha => ha.dec.eq (fun _ => by simp [Nat.sub_sub])

theorem NC.add (hu : NC A u) (hv : NC A v) : NC A (fun x => u x + v x) := by
  obtain ⟨p,hp⟩ := hu.small
  obtain ⟨q,hq⟩ := hv.small
  exact byClock hv (fun x i => u x + i) hu
    ⟨p+q,fun x i hi => by rw [eval_add]; exact Nat.add_le_add (hp x) (hi.trans (hq x))⟩
    fun _ _ _ _ ha => ha.inc

theorem NC.mul (hu : NC A u) (hv : NC A v) : NC A (fun x => u x * v x) := by
  obtain ⟨p,hp⟩ := hu.small
  obtain ⟨q,hq⟩ := hv.small
  exact byClock hv (fun x i => u x * i) (by simpa using cn A 0)
    ⟨p*q,fun x i hi => by rw [eval_mul]; exact Nat.mul_le_mul (hp x) (hi.trans (hq x))⟩
    fun he _ _ _ ha => (ha.add (hu.lift he)).eq (fun _ => by simp [Nat.mul_succ])

theorem NC.pow (hu : NC A u) (k : ℕ) : NC A (fun x => (u x)^k) := by
  induction k with
  | zero => simpa using cn A 1
  | succ k ih => simpa only [pow_succ] using ih.mul hu

theorem NC.le (hu : NC A u) (hv : NC A v) : BC A (fun x => decide (u x ≤ v x)) := by
  apply WC.eq (WC.branch Option.isSome (hu.sub hv) (cb A false) (cb A true))
  intro x
  change (if (num (u x - v x)).head?.isSome then [false] else [true]) = [decide (u x ≤ v x)]
  by_cases h : u x ≤ v x
  · simp [num,Nat.sub_eq_zero_of_le h,h]
  · obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show u x - v x ≠ 0 by omega)
    simp [num,hi,List.replicate_succ,h]

theorem NC.equal (hu : NC A u) (hv : NC A v) : BC A (fun x => decide (u x = v x)) := by
  apply BC.eq ((hu.le hv).iteB (hv.le hu) (cb A false))
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  split <;> simp_all <;> omega

theorem NC.sum (hu : NC A u) (g : α → ℕ → ℕ)
    (hg : ∀ {β : Type} {B : Ctx β} {e : β → α}, Extends A B e →
      ∀ i : β → ℕ, (∀ y, i y < u (e y)) → NC B i → NC B (fun y => g (e y) (i y))) :
    NC A (fun x => ∑ i ∈ range (u x), g x i) := by
  obtain ⟨p,hp⟩ := hu.small
  let β := (x : α) × Fin (u x)
  let e := fun y : β => y.1
  let i := fun y : β => y.2.val
  let B : Ctx β := ⟨fun y => A.size (e y),A.num+1,
    fun y => wr (A.val (e y)) A.num (num (i y))⟩
  have H : Extends A B e :=
    ⟨Nat.le_succ _,fun _ => rfl,fun _ _ h => update_of_ne h.ne _ _⟩
  have hlt (y : β) : i y < u (e y) := y.2.isLt
  have hi : NC B i :=
    varWC A.num (by simp [B]) (by simp [B,wr])
      ⟨p,fun y => by simpa [B,num] using (hlt y).le.trans (hp (e y))⟩
  obtain ⟨q,hq⟩ := (hg H i hlt hi).small
  refine byClock hu (fun x j => ∑ a ∈ range j, g x a) (by simpa using cn A 0)
    ⟨p*q,?_⟩ ?_
  · intro x j hj
    rw [eval_mul]
    calc
      _ ≤ ∑ _ ∈ range j, q.eval (A.size x) := sum_le_sum fun a ha =>
        hq ⟨x,⟨a,(mem_range.mp ha).trans_le hj⟩⟩
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (q.eval (A.size x)) (hj.trans (hp x))
  · intro δ D e' he j hj hclock ha
    have hj' : NC D j := ((hu.lift he).sub hclock).eq (fun y => by have := hj y;omega)
    simpa only [sum_range_succ] using ha.add (hg he j hj hj')

theorem countCut {n q : ℕ} (hq : q ≤ n) (P : ℕ → Prop) [DecidablePred P]
    (hp : ∀ i, P i ↔ i < q) :
    (∑ i ∈ range n, (decide (P i)).toNat) = q := by
  have he : (range n).filter P = range q := by
    ext i
    simp only [mem_filter,mem_range,hp]
    omega
  rw [← card_range q,← he,card_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : P i <;> simp [h]

theorem NC.div (hu : NC A u) (hv : NC A v) (hpos : ∀ x, 0 < v x) :
    NC A (fun x => u x / v x) := by
  apply NC.eq (hu.sum (fun x i => (decide ((i+1)*v x ≤ u x)).toNat)
    (fun he _ _ hi => ((hi.inc.mul (hv.lift he)).le (hu.lift he)).val))
  intro x
  apply countCut (Nat.div_le_self _ _) (fun i => (i+1)*v x ≤ u x)
  intro i
  rw [← Nat.le_div_iff_mul_le (hpos x)]
  omega

theorem NC.mod (hu : NC A u) (hv : NC A v) (hpos : ∀ x, 0 < v x) :
    NC A (fun x => u x % v x) := by
  apply NC.eq (hu.sub (hv.mul (hu.div hv hpos)))
  intro x
  have := Nat.div_add_mod (u x) (v x)
  omega

theorem NC.sqrt (hu : NC A u) : NC A (fun x => Nat.sqrt (u x)) := by
  apply NC.eq (hu.sum (fun x i => (decide ((i+1)*(i+1) ≤ u x)).toNat)
    (fun he _ _ hi => ((hi.inc.mul hi.inc).le (hu.lift he)).val))
  intro x
  apply countCut (Nat.sqrt_le_self _) (fun i => (i+1)*(i+1) ≤ u x)
  intro i
  rw [← Nat.le_sqrt]
  omega

theorem NC.divpow {w : α → ℕ} (hu : NC A u) (hv : NC A v) (hw : NC A w)
    (hpos : ∀ x, 0 < v x) : NC A (fun x => u x / (v x)^(w x)) := by
  obtain ⟨p,hp⟩ := hu.small
  refine byClock hw (fun x i => u x / v x^i) (by simpa using hu)
    ⟨p,fun x _ _ => (Nat.div_le_self _ _).trans (hp x)⟩ ?_
  intro δ D e he i hi hclock ha
  simpa only [Nat.div_div_eq_div_mul,pow_succ] using ha.div (hv.lift he) (fun y => hpos (e y))

theorem NC.powmod {w : α → ℕ} (hu : NC A u) (hw : NC A w) (hv : NC A v)
    (hpos : ∀ x, 0 < v x) : NC A (fun x => u x ^ w x % v x) := by
  obtain ⟨p,hp⟩ := hv.small
  refine byClock hw (fun x i => u x ^ i % v x) (by simpa using (cn A 1).mod hv hpos)
    ⟨p,fun x _ _ => (Nat.mod_lt _ (hpos x)).le.trans (hp x)⟩ ?_
  intro δ D e he i hi hclock ha
  apply NC.eq ((ha.mul (hu.lift he)).mod (hv.lift he) (fun y => hpos (e y)))
  intro y
  rw [pow_succ,Nat.mod_mul_mod]

theorem indexNC {t j x : α → ℕ} (hv : NC A v) (ht : NC A t) (hj : NC A j) (hx : NC A x)
    (hpos : ∀ z, 0 < v z) : NC A (fun z => idx (v z) (t z) (j z) (x z)) := by
  unfold idx
  apply NC.mod _ hv hpos
  apply NC.sum ht
  intro δ D e he i hi h
  have h' := hv.lift he
  have h₀ (y) := hpos (e y)
  exact (((hj.lift he).divpow h' h h₀).mod h' h₀).mul ((hx.lift he).powmod h h' h₀)

theorem WC.len (h : WC A f) : NC A (fun x => (f x).length) := by
  obtain ⟨p,hp⟩ := h.small
  refine WC.iter (fun _ i => num i) h (emptyWC A) ⟨p,?_⟩ ?_
  · intro x i hi
    simpa [num] using hi.trans (hp x)
  · intro δ D e he i hi hw ha
    exact NC.inc (u := i) ha

theorem WC.leading (h : WC A f) : NC A (fun x => lead (f x)) := by
  obtain ⟨p,hp⟩ := h.small
  let a := fun x i => num (lead (((f x).reverse.take i).reverse))
  have h' : WC A (fun x => a x (f x).reverse.length) := by
    refine WC.iter a h.rev (emptyWC A) ⟨p,?_⟩ ?_
    · intro x i _
      simp only [a,num,List.length_replicate,lead]
      apply le_trans (List.takeWhile_sublist id).length_le
      simpa using le_trans (min_le_right i (f x).length) (hp x)
    · intro δ D e he i hi hw ha
      apply WC.eq (WC.branch (fun b => b.getD false) hw (ha.cons true) (emptyWC D))
      intro y
      have h₀ := hi y
      dsimp only [a]
      rw [List.drop_eq_getElem_cons h₀,List.take_succ_eq_append_getElem h₀,List.reverse_append]
      cases eq : (f (e y)).reverse[i y] <;>
        simp [lead,num,List.replicate_succ]
  simpa only [a,NC,List.take_length,List.reverse_reverse] using h'

theorem WC.drop (h : WC A f) (hu : NC A u) :
    WC A (fun x => (f x).drop (u x)) := by
  obtain ⟨p,hp⟩ := h.small
  have h' : WC A (fun x => (f x).drop (num (u x)).length) := by
    refine WC.iter (fun x i => (f x).drop i) (w := fun x => num (u x)) hu
      (by simpa using h) ⟨p,?_⟩ ?_
    · intro x i _
      simpa using (Nat.sub_le (f x).length i).trans (hp x)
    · intro δ D e he i hi hw ha
      simpa only [List.tail_drop] using ha.tail
  simpa [num] using h'

theorem WC.read (h : WC A f) (hu : NC A u) : BC A (fun x => (f x).getD (u x) false) := by
  apply WC.eq (WC.branch (fun b => b.getD false) (h.drop hu) (cb A true) (cb A false))
  intro x
  simp only [List.head?_drop,List.getD_eq_getElem?_getD]
  cases (f x)[u x]?.getD false <;> rfl

theorem tabulate (hu : NC A u) (g : α → ℕ → Bool)
    (hg : ∀ {β : Type} {B : Ctx β} {e : β → α}, Extends A B e →
      ∀ i : β → ℕ, NC B i → BC B (fun y => g (e y) (i y))) :
    WC A (fun x => List.ofFn (fun j : Fin (u x) => g x j)) := by
  let l := fun x => List.ofFn (fun j : Fin (u x) => g x j)
  let a := fun x i => (l x).drop (u x - i)
  have hl (x) : (l x).length = u x := List.length_ofFn
  obtain ⟨p,hp⟩ := hu.small
  have h : WC A (fun x => a x (num (u x)).length) := by
    refine WC.iter a (w := fun x => num (u x)) hu ?_ ⟨p,?_⟩ ?_
    · apply WC.eq (emptyWC A)
      intro x
      simp [a,← hl x]
    · intro x i _
      simp only [a,List.length_drop,hl]
      exact (Nat.sub_le _ _).trans (hp x)
    · intro δ D e he i hi hw ha
      simp only [num,List.length_replicate,List.drop_replicate] at hi hw
      have hrem : NC D (fun y => u (e y) - i y) := hw
      let j := fun y => u (e y) - i y - 1
      have hj : NC D j := hrem.dec
      apply WC.eq ((hg he j hj).pick (ha.cons true) (ha.cons false))
      intro y
      have hy := hi y
      have hj' : j y < (l (e y)).length := by rw [hl];unfold j;omega
      have hj'' : (l (e y))[j y] = g (e y) (j y) := by simp [l]
      dsimp only [a]
      rw [show u (e y) - (i y+1) = j y by unfold j;omega,
        List.drop_eq_getElem_cons hj',hj'',show j y+1 = u (e y) - i y by unfold j;omega]
      cases g (e y) (j y) <;> rfl
  simpa [a,num,l] using h

theorem WC.seedLen (h : WC A f) : NC A (fun x => lenSeed (f x)) :=
  h.len.sub h.leading.inc

theorem WC.pr (h : WC A f) : NC A (fun x => fieldSize (f x)) := by
  have hs := h.seedLen.sqrt
  refine NC.eq (((cn A 1).le hs).iteN hs (cn A 1)) ?_
  intro x
  simp [fieldSize,max_def]

theorem WC.nrC (h : WC A f) : NC A (fun x => nr (f x)) :=
  h.seedLen.sub (h.pr.mul h.pr)

theorem WC.row (h : WC A f) (hu : NC A u) (hv : NC A v) :
    BC A (fun x => readRow (f x) (u x) (v x)) :=
  h.read (h.leading.inc.add ((hv.mul h.pr).add
    (indexNC h.pr h.nrC hu hv (fun x => by unfold fieldSize;omega))))

theorem WC.widthC (h : WC A f) (k : ℕ) : NC A (fun x => width k (nr (f x))) :=
  ((cn A 2).mul (((cn A 4).mul ((h.nrC.pow k).mul h.nrC)).pow 2)).inc

theorem WC.major (h : WC A f) (hu : NC A u) (hv : NC A v) (k : ℕ) :
    BC A (fun x => majorityBit k (f x) (u x) (v x)) := by
  have hw := h.widthC k
  refine NC.le (hw.inc.div (cn A 2) (fun _ => by decide)) ?_
  apply NC.sum hw
  intro δ D e he i _ hi
  exact ((h.lift he).row (hu.lift he) (hi.add ((hw.lift he).mul (hv.lift he)))).val

theorem WC.bit (h : WC A f) (hu : NC A u) (k : ℕ) :
    BC A (fun x => outBit k (f x) (u x)) := by
  refine NC.equal (NC.mod ?_ (cn A 2) (fun _ => by decide)) (cn A 1)
  apply NC.sum h.nrC
  intro δ D e he i _ hi
  exact ((h.lift he).major (hu.lift he) hi k).val

def input : Ctx L := ⟨List.length,1,single 0⟩

theorem idWC : WC input (fun x => x) :=
  varWC 0 (Nat.zero_lt_succ 0) (fun _ => rfl) ⟨X,fun x => by simp [input]⟩

theorem toPoly {f : L → L} (h : WC input f) : PolyTimeFun f := by
  obtain ⟨c,p,r⟩ := h 1 le_rfl
  refine poly f (seq c (clear 0)) (p+C 2*X+C 2) ?_
  intro x
  have hs : Ready input x 1 (single 0 x) :=
    ⟨fun _ _ => rfl,fun i hi => if_neg (by omega)⟩
  have h' := (r x _ hs).seq (clearRun 0 _)
  have he : wr (wr (single 0 x) 1 (f x)) 0 [] = single 1 (f x) := by
    funext i
    by_cases h₀ : i = 0
    · subst i; simp [single,wr]
    by_cases h₁ : i = 1
    · subst i; simp [single,wr]
    simp [single,wr,h₀,h₁,update_of_ne]
  rw [he] at h'
  exact h'.mono (by simp [input,single,wr];omega)

theorem explicitG (k : ℕ) : PolyTimeFun (generate k) := by
  apply toPoly
  exact tabulate idWC.leading (outBit k) fun he _ hi => (idWC.lift he).bit hi k

end Machine

end Prg

theorem OMA.solution : type_of% @OMA.S_prg_ac0_parity.main :=
  Prg.finish Prg.Machine.explicitG

