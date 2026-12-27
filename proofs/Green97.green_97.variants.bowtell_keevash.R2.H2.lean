import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R2
import Mathlib

/-!
# 均匀的外层预留区

先同时为允许的所有删除集构造有界分数完美匹配，再在删除后的四个等大部分上
应用加权 Pippenger–Spencer 定理。输出为整数匹配和每部分剩余顶点数的上界。

改编自 lefttosolve2/open-math-agents 的 Green97.green_97.variants.bowtell_keevash.R1 及其子步骤。
https://github.com/lefttosolve2/open-math-agents/tree/9158def2fe8379aff804e2ae75ed5f727d388001
原文件采用 Apache-2.0 许可。原归约由 @minimumnz 提出，组合构造和计数证明来自
@bigdegenenergy，熵上界来自 @yuka30240。本版合并公共引理，修改归约接口和计数论证。
-/

namespace ToroidalOuter

section

open Filter Topology Finset Green97
open scoped BigOperators

private def FractionalReserve : Prop :=
  ∀ᶠ n : ℕ in toroidalDegrees,
  let L := Nat.log 2 n; let s := n / L ^ 2; let k := n / L ^ 8; let Δ := n / L ^ 40; let t := n / L ^ 50
  let F := Finset (Fin n); let G := Finset (ZMod n); let P := Fin n × Fin n
  let dm (p : P) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp (p : P) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
  ∀ (B1 B2 : F) (B3 B4 : G), B1.card = t → B2.card = t → B3.card = t → B4.card = t →
  ∃ (E1 E2 U1 U2 : F) (E3 E4 U3 U4 : G) (D : ℕ),
  let A1 := E1 ∪ B1; let A2 := E2 ∪ B2; let A3 := E3 ∪ B3; let A4 := E4 ∪ B4
  let av (p : P) := p.1 ∉ A1 ∧ p.2 ∉ A2 ∧ dm p ∉ A3 ∧ dp p ∉ A4
  let ok (d : ℕ) := D ≤ d + Δ ∧ d ≤ D + Δ
  Disjoint E1 B1 ∧ Disjoint E2 B2 ∧ Disjoint E3 B3 ∧ Disjoint E4 B4 ∧
  U1 ⊆ E1 ∧ U2 ⊆ E2 ∧ U3 ⊆ E3 ∧ U4 ⊆ E4 ∧
  E1.card = s - t ∧ E2.card = s - t ∧ E3.card = s - t ∧ E4.card = s - t ∧ n - 3 * s ≤ D ∧ D ≤ n ∧
  (∀ r ∉ A1, ok (univ.filter (av ⟨r, ·⟩)).card) ∧ (∀ c ∉ A2, ok (univ.filter (av ⟨·, c⟩)).card) ∧
  (∀ m ∉ A3, ok (univ.filter fun p ↦ av p ∧ dm p = m).card) ∧
  (∀ u ∉ A4, ok (univ.filter fun p ↦ av p ∧ dp p = u).card) ∧
  (∀ r ∉ A1, 12 * k ≤ (univ.filter fun c ↦ c ∈ U2 ∧ dm (r, c) ∈ U3 ∧ dp (r, c) ∈ U4).card) ∧
  (∀ c ∉ A2, 12 * k ≤ (univ.filter fun r ↦ r ∈ U1 ∧ dm (r, c) ∈ U3 ∧ dp (r, c) ∈ U4).card) ∧
  (∀ m ∉ A3, 12 * k ≤ (univ.filter fun p ↦ dm p = m ∧ p.1 ∈ U1 ∧ p.2 ∈ U2 ∧ dp p ∈ U4).card) ∧
  (∀ u ∉ A4, 12 * k ≤ (univ.filter fun p ↦ dp p = u ∧ p.1 ∈ U1 ∧ p.2 ∈ U2 ∧ dm p ∈ U3).card) ∧
  ∀ (S1 S2 : F) (S3 S4 : G), S1 ⊆ U1 → S2 ⊆ U2 → S3 ⊆ U3 → S4 ⊆ U4 →
  S1.card = S2.card → S1.card = S3.card → S1.card = S4.card → S1.card ≤ 3 * k →
  let X1 := E1 \ S1; let X2 := E2 \ S2; let X3 := E3 \ S3; let X4 := E4 \ S4
  ∃ w : P → ℝ, (∀ p, 0 ≤ w p ∧ w p ≤ (L : ℝ) ^ 7 / n) ∧
  (∀ p, ¬ (p.1 ∈ X1 ∧ p.2 ∈ X2 ∧ dm p ∈ X3 ∧ dp p ∈ X4) → w p = 0) ∧
  (∀ r ∈ X1, ∑ c, w (r, c) = 1) ∧ (∀ c ∈ X2, ∑ r, w (r, c) = 1) ∧
  (∀ m ∈ X3, ∑ p ∈ univ.filter (dm · = m), w p = 1) ∧ (∀ u ∈ X4, ∑ p ∈ univ.filter (dp · = u), w p = 1)

private def RoundWeights : Prop :=
  ∀ᶠ n : ℕ in toroidalDegrees,
  let L := Nat.log 2 n; let k := n / L ^ 200
  let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
  ∀ (XR XC : Finset (Fin n)) (XM XP : Finset (ZMod n)),
  XR.card = XC.card → XR.card = XM.card → XR.card = XP.card →
  (∃ w : Fin n × Fin n → ℝ, (∀ p, 0 ≤ w p ∧ w p ≤ (L : ℝ) ^ 7 / n) ∧
  (∀ p, ¬ (p.1 ∈ XR ∧ p.2 ∈ XC ∧ dm p ∈ XM ∧ dp p ∈ XP) → w p = 0) ∧
  (∀ r ∈ XR, ∑ c, w (r, c) = 1) ∧ (∀ c ∈ XC, ∑ r, w (r, c) = 1) ∧
  (∀ m ∈ XM, ∑ p ∈ univ.filter (dm · = m), w p = 1) ∧
  (∀ u ∈ XP, ∑ p ∈ univ.filter (dp · = u), w p = 1)) →
  ∃ M : Finset (Fin n × Fin n),
  (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
  (∀ p ∈ M, p.1 ∈ XR ∧ p.2 ∈ XC ∧ dm p ∈ XM ∧ dp p ∈ XP) ∧ XR.card ≤ M.card + k

end

section
-- Credit: @bigdegenenergy

/-
Probabilistic existence of a quasirandom outer reserve with bounded fractional perfect matchings
under bounded deletions for the Bowtell-Keevash toroidal n-queens reduction.
-/

namespace RandomReserve

open Finset
open scoped BigOperators

/- === Section 1: Finite Product Probability and Hoeffding Inequality === -/

private lemma exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := Real.exp_bound hu (by norm_num : 0 < 2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one,
    pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, div_one, zero_add] at h
  have hnum : ((2 + 1 : ℕ) : ℝ) / (((1 + 1) * (1 * 1) : ℕ) * (2 : ℝ)) = 3 / 4 := by norm_num
  have hdiv : u / ((1 * 1 : ℕ) : ℝ) = u := by norm_num
  rw [hdiv, hnum, sq_abs] at h
  have hle := le_abs_self (Real.exp u - (1 + u))
  nlinarith [sq_nonneg u]

private def prodWeight {ι : Type*} [Fintype ι] (p : ι → ℝ) (ω : ι → Bool) : ℝ :=
  ∏ i : ι, if ω i then p i else 1 - p i

private lemma prodWeight_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (ω : ι → Bool) : 0 ≤ prodWeight p ω := by
  apply Finset.prod_nonneg
  intro i _
  cases ω i
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(hp i).2]
  · simp only [↓reduceIte]; exact (hp i).1

private lemma sum_prodWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    ∑ ω : ι → Bool, prodWeight p ω = 1 := by
  have h := Fintype.prod_sum (fun (i : ι) (b : Bool) => if b then p i else 1 - p i)
  unfold prodWeight
  rw [← h]
  apply Finset.prod_eq_one
  intro i _
  simp

private lemma sum_prodWeight_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (A : Finset ι) (f g : (ι → Bool) → ℝ)
    (hf : ∀ ω₁ ω₂, (∀ i ∈ A, ω₁ i = ω₂ i) → f ω₁ = f ω₂)
    (hg : ∀ ω₁ ω₂, (∀ i ∉ A, ω₁ i = ω₂ i) → g ω₁ = g ω₂) :
    ∑ ω : ι → Bool, prodWeight p ω * (f ω * g ω) =
      (∑ ω : ι → Bool, prodWeight p ω * f ω) * (∑ ω : ι → Bool, prodWeight p ω * g ω) := by
  let e : (ι → Bool) ≃ ({i : ι // i ∈ A} → Bool) × ({i : ι // i ∉ A} → Bool) :=
    { toFun := fun ω => (fun x => ω x.1, fun x => ω x.1)
      invFun := fun q i => if h : i ∈ A then q.1 ⟨i, h⟩ else q.2 ⟨i, h⟩
      left_inv := fun ω => by ext i; by_cases h : i ∈ A <;> simp [h]
      right_inv := fun ⟨a, b⟩ => by
        ext ⟨i, hi⟩
        · simp [hi]
        · simp [hi] }
  let wA (a : {i : ι // i ∈ A} → Bool) : ℝ :=
    ∏ x : {i : ι // i ∈ A}, if a x then p x.1 else 1 - p x.1
  let wB (b : {i : ι // i ∉ A} → Bool) : ℝ :=
    ∏ x : {i : ι // i ∉ A}, if b x then p x.1 else 1 - p x.1
  have hwA : ∑ a, wA a = 1 := sum_prodWeight (fun x : {i : ι // i ∈ A} => p x.1)
  have hwB : ∑ b, wB b = 1 := sum_prodWeight (fun x : {i : ι // i ∉ A} => p x.1)
  have hw_split : ∀ (a : {i : ι // i ∈ A} → Bool) (b : {i : ι // i ∉ A} → Bool),
      prodWeight p (e.symm (a, b)) = wA a * wB b := by
    intro a b
    unfold prodWeight wA wB
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A)]
    congr 1
    · refine Finset.prod_bij (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : {i : ι // i ∈ A}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
        (fun i hi => by simp [e, (Finset.mem_filter.mp hi).2])
    · refine Finset.prod_bij (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : {i : ι // i ∉ A}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
        (fun i hi => by simp [e, (Finset.mem_filter.mp hi).2])
  have hf_eq : ∀ a b, f (e.symm (a, b)) = f (e.symm (a, fun _ => false)) := fun a b =>
    hf _ _ (fun i hi => by simp [e, hi])
  have hg_eq : ∀ a b, g (e.symm (a, b)) = g (e.symm (fun _ => false, b)) := fun a b =>
    hg _ _ (fun i hi => by simp [e, hi])
  have hmain : ∀ (F G : (ι → Bool) → ℝ)
      (hF : ∀ a b, F (e.symm (a, b)) = F (e.symm (a, fun _ => false)))
      (hG : ∀ a b, G (e.symm (a, b)) = G (e.symm (fun _ => false, b))),
      ∑ ω : ι → Bool, prodWeight p ω * (F ω * G ω) =
        (∑ a, wA a * F (e.symm (a, fun _ => false))) *
        (∑ b, wB b * G (e.symm (fun _ => false, b))) := by
    intro F G hF hG
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [hw_split, hF, hG]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  have h1 := hmain f g hf_eq hg_eq
  have h2 := hmain f (fun _ => 1) hf_eq (fun _ _ => rfl)
  have h3 := hmain (fun _ => 1) g (fun _ _ => rfl) hg_eq
  simp only [mul_one, one_mul, hwA, hwB] at h2 h3
  rw [h1, h2, h3]

private lemma sum_prodWeight_prod_indep {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (p : ι → ℝ) (s : Finset α) (S : α → Finset ι) (f : α → (ι → Bool) → ℝ)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (S a) (S b))
    (hdep : ∀ a ∈ s, ∀ ω₁ ω₂, (∀ i ∈ S a, ω₁ i = ω₂ i) → f a ω₁ = f a ω₂) :
    ∑ ω : ι → Bool, prodWeight p ω * ∏ a ∈ s, f a ω =
      ∏ a ∈ s, ∑ ω : ι → Bool, prodWeight p ω * f a ω := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, mul_one, sum_prodWeight]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have h1 : ∀ ω₁ ω₂, (∀ i ∈ S a, ω₁ i = ω₂ i) → f a ω₁ = f a ω₂ :=
      hdep a (Finset.mem_insert_self a s)
    have h2 : ∀ ω₁ ω₂, (∀ i ∉ S a, ω₁ i = ω₂ i) →
        (∏ b ∈ s, f b ω₁) = (∏ b ∈ s, f b ω₂) := by
      intro ω₁ ω₂ hω
      apply Finset.prod_congr rfl
      intro b hb
      apply hdep b (Finset.mem_insert_of_mem hb)
      intro i hi
      apply hω i
      intro hiA
      exact Finset.disjoint_left.mp
        (hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) (by rintro rfl; exact ha hb))
        hiA hi
    rw [sum_prodWeight_split p (S a) (f a) (fun ω => ∏ b ∈ s, f b ω) h1 h2]
    congr 1
    exact ih
      (fun x hx y hy hxy => hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
      (fun x hx => hdep x (Finset.mem_insert_of_mem hx))

private lemma sum_prodWeight_indicator_tuple {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (T : Finset ι) (val : ι → Bool) :
    ∑ ω : ι → Bool, prodWeight p ω * (if ∀ i ∈ T, ω i = val i then (1 : ℝ) else 0) =
      ∏ i ∈ T, (if val i then p i else 1 - p i) := by
  have hind : ∀ ω : ι → Bool,
      (if ∀ i ∈ T, ω i = val i then (1 : ℝ) else 0) =
        ∏ i ∈ T, (if ω i = val i then (1 : ℝ) else 0) := by
    intro ω
    by_cases h : ∀ i ∈ T, ω i = val i
    · rw [if_pos h, Finset.prod_eq_one (fun i hi => by rw [if_pos (h i hi)])]
    · rw [if_neg h]
      push Not at h
      rcases h with ⟨i, hi, hne⟩
      exact (Finset.prod_eq_zero hi (by rw [if_neg hne])).symm
  simp_rw [hind]
  rw [sum_prodWeight_prod_indep p T (fun i => {i}) (fun i ω => if ω i = val i then 1 else 0)
    (fun a _ b _ hab => Finset.disjoint_singleton.mpr hab)
    (fun a _ ω₁ ω₂ h => by rw [h a (Finset.mem_singleton_self a)])]
  apply Finset.prod_congr rfl
  intro i _
  let e : (ι → Bool) ≃ Bool × ({j : ι // j ≠ i} → Bool) :=
    { toFun := fun ω => (ω i, fun x => ω x.1)
      invFun := fun q j => if h : j = i then q.1 else q.2 ⟨j, h⟩
      left_inv := fun ω => by ext j; by_cases h : j = i <;> simp [h]
      right_inv := fun ⟨b, r⟩ => by
        ext
        · simp
        · rename_i x; simp [x.2] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hw : ∀ (b : Bool) (r : {j : ι // j ≠ i} → Bool),
      prodWeight p (e.symm (b, r)) =
        (if b then p i else 1 - p i) * ∏ x : {j : ι // j ≠ i}, if r x then p x.1 else 1 - p x.1 := by
    intro b r
    unfold prodWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [e]
    · refine Finset.prod_bij (fun j hj => (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : ι // j ≠ i}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩)
        (fun j hj => by simp [e, (Finset.mem_erase.mp hj).1])
  simp_rw [hw]
  have hsimp : ∀ b : Bool, ∀ r : {j : ι // j ≠ i} → Bool, e.symm (b, r) i = b := fun b r => by simp [e]
  simp_rw [hsimp]
  have hsum_r : ∑ r : {j : ι // j ≠ i} → Bool,
      ∏ x : {j : ι // j ≠ i}, (if r x then p x.1 else 1 - p x.1) = 1 :=
    sum_prodWeight (fun x : {j : ι // j ≠ i} => p x.1)
  have hfactor : ∀ b : Bool,
      ∑ r : {j : ι // j ≠ i} → Bool,
        ((if b then p i else 1 - p i) *
          ∏ x : {j : ι // j ≠ i}, (if r x then p x.1 else 1 - p x.1)) *
        (if b = val i then (1 : ℝ) else 0) =
      (if b then p i else 1 - p i) * (if b = val i then (1 : ℝ) else 0) := by
    intro b
    calc ∑ r : {j : ι // j ≠ i} → Bool,
          ((if b then p i else 1 - p i) *
            ∏ x : {j : ι // j ≠ i}, (if r x then p x.1 else 1 - p x.1)) *
          (if b = val i then (1 : ℝ) else 0)
        = (if b then p i else 1 - p i) * (if b = val i then (1 : ℝ) else 0) *
          ∑ r : {j : ι // j ≠ i} → Bool,
            ∏ x : {j : ι // j ≠ i}, (if r x then p x.1 else 1 - p x.1) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
      _ = (if b then p i else 1 - p i) * (if b = val i then (1 : ℝ) else 0) := by
          rw [hsum_r, mul_one]
  simp_rw [hfactor, Fintype.sum_bool]
  cases val i <;> simp

private lemma mgf_bernoulli {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (g : (ι → Bool) → ℝ)
    (hg : ∀ ω, g ω = 0 ∨ g ω = 1) {t : ℝ} (ht : |t| ≤ 1) :
    ∑ ω, prodWeight p ω * Real.exp (t * (g ω - ∑ ω', prodWeight p ω' * g ω')) ≤ Real.exp (t ^ 2) := by
  set μ : ℝ := ∑ ω', prodWeight p ω' * g ω' with hμ_def
  have hsum1 : ∑ ω, prodWeight p ω = 1 := sum_prodWeight p
  have hg_bounds : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1 := by
    intro ω; rcases hg ω with h | h <;> rw [h] <;> norm_num
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg (fun ω _ => mul_nonneg (prodWeight_nonneg hp ω) (hg_bounds ω).1)
  have hμ1 : μ ≤ 1 := by
    calc μ ≤ ∑ ω, prodWeight p ω * 1 := by
          apply Finset.sum_le_sum; intro ω _
          exact mul_le_mul_of_nonneg_left (hg_bounds ω).2 (prodWeight_nonneg hp ω)
      _ = 1 := by simp only [mul_one, hsum1]
  have hstep : ∀ ω, Real.exp (t * (g ω - μ)) ≤ 1 + t * (g ω - μ) + t ^ 2 := by
    intro ω
    have hdiff : |g ω - μ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(hg_bounds ω).1, (hg_bounds ω).2]
    have htu : |t * (g ω - μ)| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg (g ω - μ)]
    have hexp := exp_le_one_add_add_sq htu
    have hsq : (t * (g ω - μ)) ^ 2 ≤ t ^ 2 := by
      have h1 : (g ω - μ) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (g ω - μ)]
      calc (t * (g ω - μ)) ^ 2 = t ^ 2 * (g ω - μ) ^ 2 := by ring
        _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
        _ = t ^ 2 := mul_one _
    linarith
  have hbound : ∑ ω, prodWeight p ω * Real.exp (t * (g ω - μ)) ≤ 1 + t ^ 2 := by
    calc ∑ ω, prodWeight p ω * Real.exp (t * (g ω - μ))
        ≤ ∑ ω, prodWeight p ω * (1 + t * (g ω - μ) + t ^ 2) := by
          apply Finset.sum_le_sum; intro ω _
          exact mul_le_mul_of_nonneg_left (hstep ω) (prodWeight_nonneg hp ω)
      _ = ∑ ω, ((1 + t ^ 2 - t * μ) * prodWeight p ω + t * (prodWeight p ω * g ω)) := by
          apply Finset.sum_congr rfl; intro ω _; ring
      _ = (1 + t ^ 2 - t * μ) * (∑ ω, prodWeight p ω) + t * (∑ ω, prodWeight p ω * g ω) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 1 + t ^ 2 := by rw [hsum1, ← hμ_def]; ring
  exact le_trans hbound (by linarith [Real.add_one_le_exp (t ^ 2)])

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnonneg : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private lemma hoeffding_two_sided {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s : Finset α) (S : α → Finset ι) (g : α → (ι → Bool) → ℝ)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (S a) (S b))
    (hdep : ∀ a ∈ s, ∀ ω₁ ω₂, (∀ i ∈ S a, ω₁ i = ω₂ i) → g a ω₁ = g a ω₂)
    (h01 : ∀ a ∈ s, ∀ ω, g a ω = 0 ∨ g a ω = 1)
    {M lam : ℝ} (hM : 0 < M) (hcard : (s.card : ℝ) ≤ M) (hlam0 : 0 < lam) (hlamM : lam ≤ 2 * M) :
    let μ := fun a => ∑ ω, prodWeight p ω * g a ω
    ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ |∑ a ∈ s, (g a ω - μ a)|), prodWeight p ω ≤
      2 * Real.exp (-(lam ^ 2) / (4 * M)) := by
  intro μ
  set t := lam / (2 * M)
  have ht0 : 0 < t := div_pos hlam0 (by positivity)
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr hlamM
  have hone_side : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ sgn * ∑ a ∈ s, (g a ω - μ a)), prodWeight p ω ≤
        Real.exp (-(lam ^ 2) / (4 * M)) := by
    intro sgn hsgn
    have hst : |sgn * t| ≤ 1 := by
      rw [abs_mul]
      rcases hsgn with rfl | rfl <;> simp [abs_of_pos ht0, ht1]
    have hmarkov : Real.exp (t * lam) *
        ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ sgn * ∑ a ∈ s, (g a ω - μ a)), prodWeight p ω ≤
        ∑ ω : ι → Bool, prodWeight p ω * Real.exp (sgn * t * ∑ a ∈ s, (g a ω - μ a)) := by
      rw [Finset.mul_sum]
      calc ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ sgn * ∑ a ∈ s, (g a ω - μ a)),
            Real.exp (t * lam) * prodWeight p ω
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ sgn * ∑ a ∈ s, (g a ω - μ a)),
            prodWeight p ω * Real.exp (sgn * t * ∑ a ∈ s, (g a ω - μ a)) := by
            apply Finset.sum_le_sum; intro ω hω
            have hω' := (Finset.mem_filter.mp hω).2
            rw [mul_comm (Real.exp (t * lam))]
            apply mul_le_mul_of_nonneg_left _ (prodWeight_nonneg hp ω)
            apply Real.exp_le_exp.mpr
            have hmul : t * lam ≤ t * (sgn * ∑ a ∈ s, (g a ω - μ a)) :=
              mul_le_mul_of_nonneg_left hω' ht0.le
            linarith [show t * (sgn * ∑ a ∈ s, (g a ω - μ a)) = sgn * t * ∑ a ∈ s, (g a ω - μ a) by ring]
        _ ≤ ∑ ω : ι → Bool, prodWeight p ω * Real.exp (sgn * t * ∑ a ∈ s, (g a ω - μ a)) := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro ω; exact mul_nonneg (prodWeight_nonneg hp ω) (Real.exp_pos _).le
    have hprod_exp : ∀ ω : ι → Bool,
        Real.exp (sgn * t * ∑ a ∈ s, (g a ω - μ a)) =
          ∏ a ∈ s, Real.exp ((sgn * t) * (g a ω - μ a)) := by
      intro ω
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod_exp] at hmarkov
    rw [sum_prodWeight_prod_indep p s S (fun a ω => Real.exp ((sgn * t) * (g a ω - μ a))) hdisj
      (fun a ha ω₁ ω₂ h => by rw [hdep a ha ω₁ ω₂ h])] at hmarkov
    have hprod_le : ∏ a ∈ s, ∑ ω, prodWeight p ω * Real.exp ((sgn * t) * (g a ω - μ a)) ≤
        Real.exp (M * t ^ 2) := by
      calc ∏ a ∈ s, ∑ ω, prodWeight p ω * Real.exp ((sgn * t) * (g a ω - μ a))
          ≤ ∏ _a ∈ s, Real.exp ((sgn * t) ^ 2) := by
            apply Finset.prod_le_prod
            · intro a _
              exact Finset.sum_nonneg (fun ω _ => mul_nonneg (prodWeight_nonneg hp ω) (Real.exp_pos _).le)
            · intro a ha
              exact mgf_bernoulli hp (g a) (h01 a ha) hst
        _ = Real.exp ((s.card : ℝ) * (sgn * t) ^ 2) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul]
        _ ≤ Real.exp (M * t ^ 2) := by
            apply Real.exp_le_exp.mpr
            have hsgn2 : (sgn * t) ^ 2 = t ^ 2 := by
              rcases hsgn with rfl | rfl <;> ring
            rw [hsgn2]
            exact mul_le_mul_of_nonneg_right hcard (sq_nonneg t)
    have hfinal := le_trans hmarkov hprod_le
    have hexp_pos : 0 < Real.exp (t * lam) := Real.exp_pos _
    calc ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ sgn * ∑ a ∈ s, (g a ω - μ a)), prodWeight p ω
        ≤ Real.exp (M * t ^ 2) / Real.exp (t * lam) := (le_div_iff₀' hexp_pos).mpr hfinal
      _ = Real.exp (M * t ^ 2 - t * lam) := (Real.exp_sub _ _).symm
      _ = Real.exp (-(lam ^ 2) / (4 * M)) := by
          congr 1; simp only [t]; field_simp [hM.ne']; ring
  have hsub : Finset.univ.filter (fun ω => lam ≤ |∑ a ∈ s, (g a ω - μ a)|) ⊆
      Finset.univ.filter (fun ω => lam ≤ 1 * ∑ a ∈ s, (g a ω - μ a)) ∪
      Finset.univ.filter (fun ω => lam ≤ (-1) * ∑ a ∈ s, (g a ω - μ a)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
    rcases le_abs.mp hω with h | h
    · left; linarith
    · right; linarith
  calc ∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ |∑ a ∈ s, (g a ω - μ a)|), prodWeight p ω
      ≤ ∑ ω ∈ (Finset.univ.filter (fun ω => lam ≤ 1 * ∑ a ∈ s, (g a ω - μ a)) ∪
          Finset.univ.filter (fun ω => lam ≤ (-1) * ∑ a ∈ s, (g a ω - μ a))), prodWeight p ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => prodWeight_nonneg hp ω)
    _ ≤ (∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ 1 * ∑ a ∈ s, (g a ω - μ a)), prodWeight p ω) +
        (∑ ω ∈ Finset.univ.filter (fun ω => lam ≤ (-1) * ∑ a ∈ s, (g a ω - μ a)), prodWeight p ω) :=
        sum_union_le_of_nonneg (fun ω => prodWeight_nonneg hp ω)
    _ ≤ Real.exp (-(lam ^ 2) / (4 * M)) + Real.exp (-(lam ^ 2) / (4 * M)) :=
        add_le_add (hone_side 1 (Or.inl rfl)) (hone_side (-1) (Or.inr rfl))
    _ = 2 * Real.exp (-(lam ^ 2) / (4 * M)) := by ring

/- === Section 2: Greedy 5-Coloring and Toroidal 4-Partite Geometry -/

private lemma greedy_five_coloring {α : Type*} [DecidableEq α]
    (V : Finset α) (adj : α → α → Prop) [DecidableRel adj]
    (hsym : ∀ u v, adj u v → adj v u)
    (hdeg : ∀ v ∈ V, (V.filter fun w => w ≠ v ∧ adj v w).card ≤ 4) :
    ∃ col : α → Fin 5, ∀ u ∈ V, ∀ v ∈ V, u ≠ v → adj u v → col u ≠ col v := by
  induction V using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a s ha ih =>
    have hdeg_s : ∀ v ∈ s, (s.filter fun w => w ≠ v ∧ adj v w).card ≤ 4 := by
      intro v hv
      calc (s.filter fun w => w ≠ v ∧ adj v w).card
          ≤ ((insert a s).filter fun w => w ≠ v ∧ adj v w).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert a s))
        _ ≤ 4 := hdeg v (Finset.mem_insert_of_mem hv)
    rcases ih hdeg_s with ⟨col, hcol⟩
    let nbrs := s.filter fun w => w ≠ a ∧ adj a w
    have hnbrs_card : nbrs.card ≤ 4 := by
      calc nbrs.card
          ≤ ((insert a s).filter fun w => w ≠ a ∧ adj a w).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert a s))
        _ ≤ 4 := hdeg a (Finset.mem_insert_self a s)
    have hused : (nbrs.image col).card < (Finset.univ : Finset (Fin 5)).card := by
      have h1 : (nbrs.image col).card ≤ nbrs.card := Finset.card_image_le
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hused with ⟨c, _, hc⟩
    refine ⟨fun x => if x = a then c else col x, ?_⟩
    intro u hu v hv huv hadj
    rcases Finset.mem_insert.mp hu with rfl | hus <;>
    rcases Finset.mem_insert.mp hv with rfl | hvs
    · exact absurd rfl huv
    · simp only [↓reduceIte, if_neg huv.symm]
      intro hEq
      apply hc
      rw [hEq]
      exact Finset.mem_image_of_mem col (Finset.mem_filter.mpr ⟨hvs, huv.symm, hadj⟩)
    · simp only [if_neg huv, ↓reduceIte]
      intro hEq
      apply hc
      rw [← hEq]
      exact Finset.mem_image_of_mem col (Finset.mem_filter.mpr ⟨hus, huv, hsym u v hadj⟩)
    · have hua : u ≠ a := fun h => ha (h ▸ hus)
      have hva : v ≠ a := fun h => ha (h ▸ hvs)
      simp only [if_neg hua, if_neg hva]
      exact hcol u hus v hvs huv hadj

private def pi (n : ℕ) (i : Fin 4) (p : ZMod n × ZMod n) : ZMod n :=
  match i with
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2
  | ⟨2, _⟩ => p.2 - p.1
  | ⟨3, _⟩ => p.2 + p.1

private lemma two_mul_inv2_eq_one {n : ℕ} (hn : Odd n) :
    (2 : ZMod n) * ((n / 2 + 1 : ℕ) : ZMod n) = 1 := by
  rcases hn with ⟨m, rfl⟩
  have h1 : (2 * m + 1) / 2 + 1 = m + 1 := by omega
  rw [h1]
  have hcast : (2 : ZMod (2 * m + 1)) * ((m + 1 : ℕ) : ZMod (2 * m + 1)) =
      (((2 * m + 1) + 1 : ℕ) : ZMod (2 * m + 1)) := by
    push_cast; ring
  rw [hcast, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private def pairEquiv {n : ℕ} (hn : Odd n) (i j : Fin 4) (hij : i ≠ j) :
    (ZMod n × ZMod n) ≃ (ZMod n × ZMod n) :=
  let inv2 : ZMod n := ((n / 2 + 1 : ℕ) : ZMod n)
  { toFun := fun p => (pi n i p, pi n j p)
    invFun := fun q =>
      match i, j with
      | ⟨0, _⟩, ⟨1, _⟩ => (q.1, q.2)
      | ⟨1, _⟩, ⟨0, _⟩ => (q.2, q.1)
      | ⟨0, _⟩, ⟨2, _⟩ => (q.1, q.1 + q.2)
      | ⟨2, _⟩, ⟨0, _⟩ => (q.2, q.2 + q.1)
      | ⟨0, _⟩, ⟨3, _⟩ => (q.1, q.2 - q.1)
      | ⟨3, _⟩, ⟨0, _⟩ => (q.2, q.1 - q.2)
      | ⟨1, _⟩, ⟨2, _⟩ => (q.1 - q.2, q.1)
      | ⟨2, _⟩, ⟨1, _⟩ => (q.2 - q.1, q.2)
      | ⟨1, _⟩, ⟨3, _⟩ => (q.2 - q.1, q.1)
      | ⟨3, _⟩, ⟨1, _⟩ => (q.1 - q.2, q.2)
      | ⟨2, _⟩, ⟨3, _⟩ => (inv2 * (q.2 - q.1), inv2 * (q.2 + q.1))
      | ⟨3, _⟩, ⟨2, _⟩ => (inv2 * (q.1 - q.2), inv2 * (q.1 + q.2))
      | _, _ => (0, 0)
    left_inv := fun ⟨r, c⟩ => by
      have h2 : (2 : ZMod n) * inv2 = 1 := two_mul_inv2_eq_one hn
      fin_cases i <;> fin_cases j
      all_goals try exact absurd rfl hij
      all_goals (apply Prod.ext <;> simp only [pi] <;> ring_nf <;>
        try rw [mul_right_comm, mul_comm inv2, h2, one_mul])
    right_inv := fun ⟨x, y⟩ => by
      have h2 : (2 : ZMod n) * inv2 = 1 := two_mul_inv2_eq_one hn
      fin_cases i <;> fin_cases j
      all_goals try exact absurd rfl hij
      all_goals (apply Prod.ext <;> simp only [pi] <;> ring_nf <;>
        try rw [mul_right_comm, mul_comm inv2, h2, one_mul]) }

private lemma pi_pairEquiv_symm_fst {n : ℕ} (hn : Odd n) (i j : Fin 4) (hij : i ≠ j)
    (x y : ZMod n) : pi n i ((pairEquiv hn i j hij).symm (x, y)) = x := by
  have h := (pairEquiv hn i j hij).apply_symm_apply (x, y)
  exact congrArg Prod.fst h

private lemma pi_pairEquiv_symm_snd {n : ℕ} (hn : Odd n) (i j : Fin 4) (hij : i ≠ j)
    (x y : ZMod n) : pi n j ((pairEquiv hn i j hij).symm (x, y)) = y := by
  have h := (pairEquiv hn i j hij).apply_symm_apply (x, y)
  exact congrArg Prod.snd h

private lemma eq_of_pi_eq {n : ℕ} (hn : Odd n) {i j : Fin 4} (hij : i ≠ j)
    {p q : ZMod n × ZMod n} (hi : pi n i p = pi n i q) (hj : pi n j p = pi n j q) :
    p = q := by
  apply (pairEquiv hn i j hij).injective
  exact Prod.ext hi hj

private def projEquiv {n : ℕ} (hn : Odd n) (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k)
    (v : ZMod n) : ZMod n ≃ ZMod n where
  toFun x := pi n k ((pairEquiv hn i j hij).symm (v, x))
  invFun y := pi n j ((pairEquiv hn i k hik).symm (v, y))
  left_inv x := by
    dsimp only
    set p := (pairEquiv hn i j hij).symm (v, x)
    have h1 : (pairEquiv hn i k hik).symm (v, pi n k p) = p := by
      apply (pairEquiv hn i k hik).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext (pi_pairEquiv_symm_fst hn i j hij v x).symm rfl
    rw [h1]
    exact pi_pairEquiv_symm_snd hn i j hij v x
  right_inv y := by
    dsimp only
    set p := (pairEquiv hn i k hik).symm (v, y)
    have h1 : (pairEquiv hn i j hij).symm (v, pi n j p) = p := by
      apply (pairEquiv hn i j hij).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext (pi_pairEquiv_symm_fst hn i k hik v y).symm rfl
    rw [h1]
    exact pi_pairEquiv_symm_snd hn i k hik v y

private lemma projEquiv_ne_of_ne {n : ℕ} (hn : Odd n) (i j k : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {u u' : ZMod n} (hu : u ≠ u') (x : ZMod n) :
    projEquiv hn i j k hij hik u x ≠ projEquiv hn i j k hij hik u' x := by
  intro hEq
  set p := (pairEquiv hn i j hij).symm (u, x) with hp_def
  set p' := (pairEquiv hn i j hij).symm (u', x) with hp'_def
  have hpj : pi n j p = pi n j p' := by
    rw [pi_pairEquiv_symm_snd, pi_pairEquiv_symm_snd]
  have hpp' : p = p' := eq_of_pi_eq hn hjk hpj hEq
  have huEq : u = u' := by
    rw [← pi_pairEquiv_symm_fst hn i j hij u x, ← pi_pairEquiv_symm_fst hn i j hij u' x,
      ← hp_def, ← hp'_def, hpp']
  exact hu huEq

/- === Section 3: Deterministic Linear-Algebra Fractional Matching Theorem -/

private lemma off_E_bound {n : ℕ} [NeZero n] (hn : Odd n)
    (E X : Fin 4 → Finset (ZMod n)) (hXE : ∀ i, X i ⊆ E i)
    (hEcard : ∀ i, (E i).card = (E 0).card)
    {dmax μ_c cdev : ℝ} (hdmax : 0 ≤ dmax) (hμc : 0 ≤ μ_c) (hcdev : 0 ≤ cdev)
    (hdE_le : ∀ i : Fin 4, ∀ v ∈ E i,
      (((Finset.univ.filter fun p : ZMod n × ZMod n =>
          ∀ r : Fin 4, pi n r p ∈ E r).filter fun p => pi n i p = v).card : ℝ) ≤ dmax)
    (hcodegE : ∀ i j : Fin 4, (hij : i ≠ j) → ∀ u ∈ E i, ∀ u' ∈ E i, u ≠ u' →
      |((Finset.univ.filter fun x : ZMod n =>
          x ∈ E j ∧
          (∀ r : Fin 4, pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E r) ∧
          (∀ r : Fin 4, pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E r)).card : ℝ) - μ_c| ≤ cdev)
    (y0 : Fin 4 → ZMod n → ℝ)
    (hy0_supp : ∀ i v, v ∉ X i → y0 i v = 0)
    (hy0_sum : ∀ i : Fin 4, ∑ v ∈ X i, y0 i v = 0)
    (i j : Fin 4) (hij : i ≠ j) :
    let E_edges : Finset (ZMod n × ZMod n) := Finset.univ.filter fun p => ∀ r : Fin 4, pi n r p ∈ E r
    |∑ p ∈ E_edges, y0 i (pi n i p) * y0 j (pi n j p)| ≤
      Real.sqrt (dmax + ((E 0).card : ℝ) * cdev) *
        Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) * Real.sqrt (∑ v ∈ X j, y0 j v ^ 2) := by
  intro E_edges
  set mE := (E 0).card
  have hy0_E_zero : ∀ r : Fin 4, ∑ v ∈ E r, y0 r v = 0 := by
    intro r
    rw [← Finset.sum_subset (hXE r) (fun v _ hv => hy0_supp r v hv)]
    exact hy0_sum r
  have hy0_sq_E : ∀ r : Fin 4, ∑ v ∈ E r, y0 r v ^ 2 = ∑ v ∈ X r, y0 r v ^ 2 := by
    intro r
    symm
    exact Finset.sum_subset (hXE r) (fun v _ hv => by rw [hy0_supp r v hv]; ring)
  let Bv (u : ZMod n) : ℝ := ∑ p ∈ E_edges.filter (fun p => pi n i p = u), y0 j (pi n j p)
  have hsplit_u : ∑ p ∈ E_edges, y0 i (pi n i p) * y0 j (pi n j p) =
      ∑ u ∈ E i, y0 i u * Bv u := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := pi n i) (t := E i)
      (by intro p hp; exact (Finset.mem_filter.mp hp).2 i)]
    apply Finset.sum_congr rfl; intro u _
    simp only [Bv, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  have hcs1 : |∑ u ∈ E i, y0 i u * Bv u| ≤
      Real.sqrt (∑ u ∈ E i, y0 i u ^ 2) * Real.sqrt (∑ u ∈ E i, Bv u ^ 2) := by
    calc |∑ u ∈ E i, y0 i u * Bv u|
        ≤ ∑ u ∈ E i, |y0 i u| * |Bv u| := by
          calc |∑ u ∈ E i, y0 i u * Bv u|
              ≤ ∑ u ∈ E i, |y0 i u * Bv u| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ u ∈ E i, |y0 i u| * |Bv u| := by simp_rw [abs_mul]
      _ ≤ Real.sqrt (∑ u ∈ E i, |y0 i u| ^ 2) * Real.sqrt (∑ u ∈ E i, |Bv u| ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = Real.sqrt (∑ u ∈ E i, y0 i u ^ 2) * Real.sqrt (∑ u ∈ E i, Bv u ^ 2) := by
          simp_rw [sq_abs]
  let indE (u v : ZMod n) : ℝ :=
    if ∀ r : Fin 4, pi n r ((pairEquiv hn j i hij.symm).symm (v, u)) ∈ E r then 1 else 0
  have hBv_eq : ∀ u ∈ E i, Bv u = ∑ v ∈ E j, indE u v * y0 j v := by
    intro u _
    have hrhs : ∑ v ∈ E j, indE u v * y0 j v =
        ∑ v ∈ (E j).filter (fun v => ∀ r : Fin 4, pi n r ((pairEquiv hn j i hij.symm).symm (v, u)) ∈ E r),
          y0 j v := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro v _
      unfold indE; split_ifs <;> ring
    rw [hrhs]
    unfold Bv
    refine Finset.sum_nbij (pi n j) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpE, hpi⟩
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpE).2 j, ?_⟩
      have hpeq : (pairEquiv hn j i hij.symm).symm (pi n j p, u) = p := by
        apply (pairEquiv hn j i hij.symm).injective
        rw [Equiv.apply_symm_apply]; exact Prod.ext rfl hpi.symm
      rw [hpeq]; exact (Finset.mem_filter.mp hpE).2
    · intro p hp q hq hEq
      exact eq_of_pi_eq hn hij
        ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hEq
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨_, hcond⟩
      refine ⟨(pairEquiv hn j i hij.symm).symm (v, u), ?_, pi_pairEquiv_symm_fst hn j i hij.symm v u⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩,
        pi_pairEquiv_symm_snd hn j i hij.symm v u⟩
    · intro _ _; rfl
  have hexpand : ∑ u ∈ E i, Bv u ^ 2 =
      ∑ v ∈ E j, ∑ v' ∈ E j, (∑ u ∈ E i, indE u v * indE u v') * (y0 j v * y0 j v') := by
    calc ∑ u ∈ E i, Bv u ^ 2
        = ∑ u ∈ E i, (∑ v ∈ E j, indE u v * y0 j v) * (∑ v' ∈ E j, indE u v' * y0 j v') := by
          apply Finset.sum_congr rfl; intro u hu; rw [hBv_eq u hu, sq]
      _ = ∑ u ∈ E i, ∑ v ∈ E j, ∑ v' ∈ E j, (indE u v * indE u v') * (y0 j v * y0 j v') := by
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro v' _; ring
      _ = ∑ v ∈ E j, ∑ v' ∈ E j, (∑ u ∈ E i, indE u v * indE u v') * (y0 j v * y0 j v') := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro v' _
          rw [Finset.sum_mul]
  have hzero_mu : ∑ v ∈ E j, ∑ v' ∈ E j, μ_c * (y0 j v * y0 j v') = 0 := by
    calc ∑ v ∈ E j, ∑ v' ∈ E j, μ_c * (y0 j v * y0 j v')
        = ∑ v ∈ E j, (μ_c * y0 j v) * ∑ v' ∈ E j, y0 j v' := by
          apply Finset.sum_congr rfl; intro v _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v' _; ring
      _ = 0 := by simp [hy0_E_zero j]
  have hdiag : ∀ v ∈ E j, (∑ u ∈ E i, indE u v * indE u v) ≤ dmax := by
    intro v hv
    have h1 : ∀ u, indE u v * indE u v = indE u v := by intro u; unfold indE; split_ifs <;> ring
    simp_rw [h1]
    have h2 : ∑ u ∈ E i, indE u v =
        (((E i).filter fun u => ∀ r : Fin 4, pi n r ((pairEquiv hn j i hij.symm).symm (v, u)) ∈ E r).card : ℝ) := by
      simp only [indE, Finset.sum_boole]
    rw [h2]
    have hcard_eq : ((E i).filter fun u => ∀ r : Fin 4,
        pi n r ((pairEquiv hn j i hij.symm).symm (v, u)) ∈ E r).card =
        (E_edges.filter fun p => pi n j p = v).card := by
      refine Finset.card_bij (fun u _ => (pairEquiv hn j i hij.symm).symm (v, u)) ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩,
          pi_pairEquiv_symm_fst hn j i hij.symm v u⟩
      · intro u₁ _ u₂ _ hEq
        have h := congrArg (pairEquiv hn j i hij.symm) hEq
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
        exact congrArg Prod.snd h
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpE, hpj⟩
        have hcond := (Finset.mem_filter.mp hpE).2
        have hpeq : (pairEquiv hn j i hij.symm).symm (v, pi n i p) = p := by
          apply (pairEquiv hn j i hij.symm).injective
          rw [Equiv.apply_symm_apply]; exact Prod.ext hpj.symm rfl
        exact ⟨pi n i p, Finset.mem_filter.mpr ⟨hcond i, by rw [hpeq]; exact hcond⟩, hpeq⟩
    rw [hcard_eq]
    exact hdE_le j v hv
  have hoff_codeg : ∀ v ∈ E j, ∀ v' ∈ E j, v ≠ v' →
      |(∑ u ∈ E i, indE u v * indE u v') - μ_c| ≤ cdev := by
    intro v hv v' hv' hvv'
    have h1 : ∀ u, indE u v * indE u v' =
        if (∀ r : Fin 4, pi n r ((pairEquiv hn j i hij.symm).symm (v, u)) ∈ E r) ∧
           (∀ r : Fin 4, pi n r ((pairEquiv hn j i hij.symm).symm (v', u)) ∈ E r) then 1 else 0 := by
      intro u; unfold indE; split_ifs <;> simp_all
    have hsum_eq : ∑ u ∈ E i, indE u v * indE u v' =
        ((Finset.univ.filter fun u : ZMod n =>
          u ∈ E i ∧
          (∀ r : Fin 4, pi n r ((pairEquiv hn j i hij.symm).symm (v, u)) ∈ E r) ∧
          (∀ r : Fin 4, pi n r ((pairEquiv hn j i hij.symm).symm (v', u)) ∈ E r)).card : ℝ) := by
      simp_rw [h1, Finset.sum_boole]
      congr 2; ext u; simp
    rw [hsum_eq]
    exact hcodegE j i hij.symm v hv v' hv' hvv'
  have hBv_sq : ∑ u ∈ E i, Bv u ^ 2 ≤ (dmax + (mE : ℝ) * cdev) * ∑ v ∈ E j, y0 j v ^ 2 := by
    rw [hexpand]
    have hsub_mu : ∑ v ∈ E j, ∑ v' ∈ E j, (∑ u ∈ E i, indE u v * indE u v') * (y0 j v * y0 j v') =
        ∑ v ∈ E j, ∑ v' ∈ E j, ((∑ u ∈ E i, indE u v * indE u v') - μ_c) * (y0 j v * y0 j v') := by
      have : ∑ v ∈ E j, ∑ v' ∈ E j, ((∑ u ∈ E i, indE u v * indE u v') - μ_c) * (y0 j v * y0 j v') =
          (∑ v ∈ E j, ∑ v' ∈ E j, (∑ u ∈ E i, indE u v * indE u v') * (y0 j v * y0 j v')) -
          (∑ v ∈ E j, ∑ v' ∈ E j, μ_c * (y0 j v * y0 j v')) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [this, hzero_mu, sub_zero]
    rw [hsub_mu]
    have hterm_le : ∀ v ∈ E j, ∀ v' ∈ E j,
        ((∑ u ∈ E i, indE u v * indE u v') - μ_c) * (y0 j v * y0 j v') ≤
          (if v = v' then dmax * y0 j v ^ 2 else 0) + cdev * (|y0 j v| * |y0 j v'|) := by
      intro v hv v' hv'
      by_cases hEq : v = v'
      · subst hEq
        rw [if_pos rfl]
        have hdle := hdiag v hv
        have hnn : 0 ≤ cdev * (|y0 j v| * |y0 j v|) := mul_nonneg hcdev (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        nlinarith [sq_nonneg (y0 j v)]
      · rw [if_neg hEq, zero_add]
        have h1 := le_abs_self (((∑ u ∈ E i, indE u v * indE u v') - μ_c) * (y0 j v * y0 j v'))
        rw [abs_mul, abs_mul] at h1
        have h2 := hoff_codeg v hv v' hv' hEq
        have h3 : 0 ≤ |y0 j v| * |y0 j v'| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        nlinarith
    calc ∑ v ∈ E j, ∑ v' ∈ E j, ((∑ u ∈ E i, indE u v * indE u v') - μ_c) * (y0 j v * y0 j v')
        ≤ ∑ v ∈ E j, ∑ v' ∈ E j,
            ((if v = v' then dmax * y0 j v ^ 2 else 0) + cdev * (|y0 j v| * |y0 j v'|)) :=
          Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun v' hv' => hterm_le v hv v' hv'))
      _ = (∑ v ∈ E j, dmax * y0 j v ^ 2) + cdev * (∑ v ∈ E j, |y0 j v|) ^ 2 := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · apply Finset.sum_congr rfl; intro v hv; simp [hv]
          · rw [sq, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro v _
            rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ dmax * (∑ v ∈ E j, y0 j v ^ 2) + cdev * ((mE : ℝ) * ∑ v ∈ E j, y0 j v ^ 2) := by
          rw [← Finset.mul_sum]
          have hcs := sq_sum_le_card_mul_sum_sq (s := E j) (f := fun v => |y0 j v|)
          simp_rw [sq_abs] at hcs
          rw [hEcard j] at hcs
          have hmul := mul_le_mul_of_nonneg_left hcs hcdev
          linarith
      _ = (dmax + (mE : ℝ) * cdev) * ∑ v ∈ E j, y0 j v ^ 2 := by ring
  rw [hsplit_u]
  calc |∑ u ∈ E i, y0 i u * Bv u|
      ≤ Real.sqrt (∑ u ∈ E i, y0 i u ^ 2) * Real.sqrt (∑ u ∈ E i, Bv u ^ 2) := hcs1
    _ ≤ Real.sqrt (∑ u ∈ E i, y0 i u ^ 2) *
          Real.sqrt ((dmax + (mE : ℝ) * cdev) * ∑ v ∈ E j, y0 j v ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBv_sq) (Real.sqrt_nonneg _)
    _ = Real.sqrt (dmax + (mE : ℝ) * cdev) *
          Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) * Real.sqrt (∑ v ∈ X j, y0 j v ^ 2) := by
        rw [Real.sqrt_mul (by positivity), hy0_sq_E i, hy0_sq_E j]; ring

private lemma off_del_bound {n : ℕ} [NeZero n] (hn : Odd n)
    (E S : Fin 4 → Finset (ZMod n)) (hScard : ∀ i, (S i).card = (S 0).card)
    {k : ℕ} (hSk : (S 0).card ≤ 3 * k)
    (y0 : Fin 4 → ZMod n → ℝ)
    (hy0_supp : ∀ i v, v ∉ E i \ S i → y0 i v = 0)
    (i j : Fin 4) (hij : i ≠ j) :
    let X := fun r => E r \ S r
    let E_edges : Finset (ZMod n × ZMod n) := Finset.univ.filter fun p => ∀ r : Fin 4, pi n r p ∈ E r
    let H_edges : Finset (ZMod n × ZMod n) := Finset.univ.filter fun p => ∀ r : Fin 4, pi n r p ∈ X r
    |∑ p ∈ E_edges \ H_edges, y0 i (pi n i p) * y0 j (pi n j p)| ≤
      3 * (k : ℝ) * ((∑ v ∈ X i, y0 i v ^ 2) + (∑ v ∈ X j, y0 j v ^ 2)) := by
  intro X E_edges H_edges
  have hbad_card : ∀ (a b : Fin 4), a ≠ b → ∀ (v : ZMod n),
      (E_edges.filter fun p => pi n a p = v ∧ pi n b p ∈ S b).card ≤ (S b).card := by
    intro a b hab v
    refine Finset.card_le_card_of_injOn (pi n b) (fun p hp => (Finset.mem_filter.mp hp).2.2) ?_
    intro p hp q hq hEq
    exact eq_of_pi_eq hn hab
      ((Finset.mem_filter.mp hp).2.1.trans (Finset.mem_filter.mp hq).2.1.symm) hEq
  let Δedges : Finset (ZMod n × ZMod n) :=
    (E_edges \ H_edges).filter fun p => pi n i p ∈ X i ∧ pi n j p ∈ X j
  have hsum_eq : ∑ p ∈ E_edges \ H_edges, y0 i (pi n i p) * y0 j (pi n j p) =
      ∑ p ∈ Δedges, y0 i (pi n i p) * y0 j (pi n j p) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hpnot
    simp only [Finset.mem_filter, hp, true_and] at hpnot
    push Not at hpnot
    by_cases hi : pi n i p ∈ X i
    · rw [hy0_supp j (pi n j p) (hpnot hi), mul_zero]
    · rw [hy0_supp i (pi n i p) hi, zero_mul]
  have hdeg_del : ∀ (a b : Fin 4), a ≠ b → ∀ v ∈ X a,
      (Δedges.filter fun p => pi n a p = v ∧ pi n b p ∈ X b).card ≤ 6 * k := by
    intro a b hab v hv
    have hsub : (Δedges.filter fun p => pi n a p = v ∧ pi n b p ∈ X b) ⊆
        ((Finset.univ.erase a).erase b).biUnion fun r =>
          E_edges.filter fun p => pi n a p = v ∧ pi n r p ∈ S r := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpΔ, hpa, hpbX⟩
      rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp hpΔ).1 with ⟨hpE, hpH⟩
      simp only [H_edges, Finset.mem_filter, Finset.mem_univ, true_and] at hpH
      push Not at hpH
      rcases hpH with ⟨r, hr⟩
      have hpEr : pi n r p ∈ E r := (Finset.mem_filter.mp hpE).2 r
      have hpSr : pi n r p ∈ S r := by
        by_contra hnot; exact hr (Finset.mem_sdiff.mpr ⟨hpEr, hnot⟩)
      have hra : r ≠ a := by rintro rfl; rw [hpa] at hpSr; exact (Finset.mem_sdiff.mp hv).2 hpSr
      have hrb : r ≠ b := by rintro rfl; exact (Finset.mem_sdiff.mp hpbX).2 hpSr
      exact Finset.mem_biUnion.mpr ⟨r,
        Finset.mem_erase.mpr ⟨hrb, Finset.mem_erase.mpr ⟨hra, Finset.mem_univ r⟩⟩,
        Finset.mem_filter.mpr ⟨hpE, hpa, hpSr⟩⟩
    calc (Δedges.filter fun p => pi n a p = v ∧ pi n b p ∈ X b).card
        ≤ (((Finset.univ.erase a).erase b).biUnion fun r =>
            E_edges.filter fun p => pi n a p = v ∧ pi n r p ∈ S r).card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ (Finset.univ.erase a).erase b,
            (E_edges.filter fun p => pi n a p = v ∧ pi n r p ∈ S r).card := Finset.card_biUnion_le
      _ ≤ ∑ r ∈ (Finset.univ.erase a).erase b, (S r).card := by
          apply Finset.sum_le_sum; intro r hr
          exact hbad_card a r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1.symm v
      _ = 2 * (S 0).card := by
          simp_rw [hScard]
          rw [Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
          norm_num
      _ ≤ 6 * k := by omega
  have hpart_bound : ∀ (a : Fin 4) (hmaps : ∀ p ∈ Δedges, pi n a p ∈ X a)
      (hdeg : ∀ v ∈ X a, (Δedges.filter fun p => pi n a p = v).card ≤ 6 * k),
      ∑ p ∈ Δedges, y0 a (pi n a p) ^ 2 ≤ 6 * (k : ℝ) * ∑ v ∈ X a, y0 a v ^ 2 := by
    intro a hmaps hdeg
    rw [← Finset.sum_fiberwise_of_maps_to (g := pi n a) (t := X a) hmaps]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro v hv
    have hconst : ∑ p ∈ Δedges.filter (fun p => pi n a p = v), y0 a (pi n a p) ^ 2 =
        ((Δedges.filter fun p => pi n a p = v).card : ℝ) * y0 a v ^ 2 := by
      calc ∑ p ∈ Δedges.filter (fun p => pi n a p = v), y0 a (pi n a p) ^ 2
          = ∑ _p ∈ Δedges.filter (fun p => pi n a p = v), y0 a v ^ 2 :=
            Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
        _ = ((Δedges.filter fun p => pi n a p = v).card : ℝ) * y0 a v ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hle : ((Δedges.filter fun p => pi n a p = v).card : ℝ) ≤ 6 * (k : ℝ) := by
      exact_mod_cast hdeg v hv
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hpart_i := hpart_bound i (fun p hp => (Finset.mem_filter.mp hp).2.1) (fun v hv => by
    have heq : Δedges.filter (fun p => pi n i p = v) =
        Δedges.filter (fun p => pi n i p = v ∧ pi n j p ∈ X j) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hp, hpi⟩ => ⟨hp, hpi, (Finset.mem_filter.mp hp).2.2⟩, fun ⟨hp, hpi, _⟩ => ⟨hp, hpi⟩⟩
    rw [heq]; exact hdeg_del i j hij v hv)
  have hpart_j := hpart_bound j (fun p hp => (Finset.mem_filter.mp hp).2.2) (fun v hv => by
    have heq : Δedges.filter (fun p => pi n j p = v) =
        Δedges.filter (fun p => pi n j p = v ∧ pi n i p ∈ X i) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hp, hpj⟩ => ⟨hp, hpj, (Finset.mem_filter.mp hp).2.1⟩, fun ⟨hp, hpj, _⟩ => ⟨hp, hpj⟩⟩
    rw [heq]; exact hdeg_del j i hij.symm v hv)
  rw [hsum_eq]
  calc |∑ p ∈ Δedges, y0 i (pi n i p) * y0 j (pi n j p)|
      ≤ ∑ p ∈ Δedges, |y0 i (pi n i p) * y0 j (pi n j p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Δedges, ((y0 i (pi n i p) ^ 2 + y0 j (pi n j p) ^ 2) / 2) := by
        apply Finset.sum_le_sum; intro p _
        have h1 : |y0 i (pi n i p) * y0 j (pi n j p)| = |y0 i (pi n i p)| * |y0 j (pi n j p)| := abs_mul _ _
        rw [h1]
        nlinarith [sq_nonneg (|y0 i (pi n i p)| - |y0 j (pi n j p)|),
          sq_abs (y0 i (pi n i p)), sq_abs (y0 j (pi n j p))]
    _ = ((∑ p ∈ Δedges, y0 i (pi n i p) ^ 2) + (∑ p ∈ Δedges, y0 j (pi n j p) ^ 2)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ (6 * (k : ℝ) * (∑ v ∈ X i, y0 i v ^ 2) + 6 * (k : ℝ) * (∑ v ∈ X j, y0 j v ^ 2)) / 2 := by
        linarith
    _ = 3 * (k : ℝ) * ((∑ v ∈ X i, y0 i v ^ 2) + (∑ v ∈ X j, y0 j v ^ 2)) := by ring

private lemma coercivity_on_U {n : ℕ} [NeZero n] (hn : Odd n)
    (E S : Fin 4 → Finset (ZMod n))
    (hSE : ∀ i, S i ⊆ E i)
    (hEcard : ∀ i, (E i).card = (E 0).card)
    (hScard : ∀ i, (S i).card = (S 0).card)
    {k : ℕ} (hSk : (S 0).card ≤ 3 * k)
    {dbar δE μ_c cdev d0 : ℝ}
    (hδE : 0 ≤ δE) (hμc : 0 ≤ μ_c) (hcdev : 0 ≤ cdev)
    (hmX_pos : 0 < (E 0).card - (S 0).card)
    (hdmin_pos : 0 < dbar - δE - 9 * (k : ℝ))
    (hdE_bounds : ∀ i : Fin 4, ∀ v ∈ E i,
      dbar - δE ≤ ((Finset.univ.filter fun p : ZMod n × ZMod n =>
        pi n i p = v ∧ ∀ j : Fin 4, pi n j p ∈ E j).card : ℝ) ∧
      ((Finset.univ.filter fun p : ZMod n × ZMod n =>
        pi n i p = v ∧ ∀ j : Fin 4, pi n j p ∈ E j).card : ℝ) ≤ dbar + δE)
    (hcodegE : ∀ i j : Fin 4, (hij : i ≠ j) → ∀ u ∈ E i, ∀ u' ∈ E i, u ≠ u' →
      |((Finset.univ.filter fun x : ZMod n =>
          x ∈ E j ∧
          (∀ r : Fin 4, pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E r) ∧
          (∀ r : Fin 4, pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E r)).card : ℝ) - μ_c| ≤ cdev)
    (hdX_bounds : ∀ i : Fin 4, ∀ v ∈ E i \ S i,
      dbar - δE - 9 * (k : ℝ) ≤
        (((Finset.univ.filter fun p : ZMod n × ZMod n => ∀ r : Fin 4, pi n r p ∈ E r \ S r).filter
          fun p => pi n i p = v).card : ℝ) ∧
      (((Finset.univ.filter fun p : ZMod n × ZMod n => ∀ r : Fin 4, pi n r p ∈ E r \ S r).filter
          fun p => pi n i p = v).card : ℝ) ≤ dbar + δE)
    (hd0_bounds : dbar - δE - 9 * (k : ℝ) ≤ d0 ∧ d0 ≤ dbar + δE)
    (hHcard_eq : ((Finset.univ.filter fun p : ZMod n × ZMod n =>
      ∀ r : Fin 4, pi n r p ∈ E r \ S r).card : ℝ) = (((E 0).card - (S 0).card : ℕ) : ℝ) * d0)
    (hcoerc : 3 * Real.sqrt ((dbar + δE) + ((E 0).card : ℝ) * cdev) + 18 * (k : ℝ) +
        4 * (2 * δE + 9 * (k : ℝ)) ≤ (dbar - δE - 9 * (k : ℝ)) / 2)
    (y : Fin 4 → ZMod n → ℝ)
    (hy_eq : ∀ i j : Fin 4, ∑ v ∈ E i \ S i, y i v = ∑ v ∈ E j \ S j, y j v) :
    let X := fun i => E i \ S i
    let H_edges := Finset.univ.filter fun p : ZMod n × ZMod n => ∀ r : Fin 4, pi n r p ∈ X r
    ((dbar - δE - 9 * (k : ℝ)) / 2) * (∑ i : Fin 4, ∑ v ∈ X i, y i v ^ 2) ≤
      ∑ p ∈ H_edges, (∑ i : Fin 4, y i (pi n i p)) ^ 2 := by
  intro X H_edges
  set mE := (E 0).card
  set mX := (E 0).card - (S 0).card
  set dmin := dbar - δE - 9 * (k : ℝ)
  set dmax := dbar + δE
  have hXcard : ∀ i : Fin 4, (X i).card = mX := fun i => by
    change (E i \ S i).card = mX
    rw [Finset.card_sdiff_of_subset (hSE i), hEcard i, hScard i]
  have hmX_r : (0 : ℝ) < (mX : ℝ) := Nat.cast_pos.mpr hmX_pos
  have hdmax_pos : 0 < dmax := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith only [hdmin_pos, hδE, hk0]
  let E_edges : Finset (ZMod n × ZMod n) := Finset.univ.filter fun p => ∀ i : Fin 4, pi n i p ∈ E i
  have hHsubE : H_edges ⊆ E_edges := by
    intro p hp
    simp only [H_edges, E_edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro i; exact (Finset.mem_sdiff.mp (hp i)).1
  let dX (i : Fin 4) (v : ZMod n) : ℕ := (H_edges.filter fun p => pi n i p = v).card
  let AT (z : Fin 4 → ZMod n → ℝ) (p : ZMod n × ZMod n) : ℝ := ∑ i : Fin 4, z i (pi n i p)
  set α : ℝ := (∑ v ∈ X 0, y 0 v) / (mX : ℝ)
  let y0 : Fin 4 → ZMod n → ℝ := fun i v => if v ∈ X i then y i v - α else 0
  have hy0_supp : ∀ i v, v ∉ X i → y0 i v = 0 := fun i v hv => by simp [y0, hv]
  have hy0_sum : ∀ i : Fin 4, ∑ v ∈ X i, y0 i v = 0 := by
    intro i
    have h1 : ∑ v ∈ X i, y0 i v = (∑ v ∈ X i, y i v) - (mX : ℝ) * α := by
      calc ∑ v ∈ X i, y0 i v
          = ∑ v ∈ X i, (y i v - α) := Finset.sum_congr rfl (fun v hv => by simp [y0, hv])
        _ = (∑ v ∈ X i, y i v) - ((X i).card : ℝ) * α := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = (∑ v ∈ X i, y i v) - (mX : ℝ) * α := by rw [hXcard i]
    rw [h1, hy_eq i 0]
    simp only [α]; field_simp [hmX_r.ne']; ring
  have hnorm_split : ∑ i : Fin 4, ∑ v ∈ X i, y i v ^ 2 =
      (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) + 4 * (mX : ℝ) * α ^ 2 := by
    have hpart : ∀ i : Fin 4, ∑ v ∈ X i, y i v ^ 2 =
        (∑ v ∈ X i, y0 i v ^ 2) + (mX : ℝ) * α ^ 2 := by
      intro i
      have h1 : ∀ v ∈ X i, y i v ^ 2 = y0 i v ^ 2 + 2 * α * y0 i v + α ^ 2 := by
        intro v hv; simp only [y0, hv, ↓reduceIte]; ring
      calc ∑ v ∈ X i, y i v ^ 2
          = ∑ v ∈ X i, (y0 i v ^ 2 + 2 * α * y0 i v + α ^ 2) := Finset.sum_congr rfl h1
        _ = (∑ v ∈ X i, y0 i v ^ 2) + 2 * α * (∑ v ∈ X i, y0 i v) + ((X i).card : ℝ) * α ^ 2 := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ = (∑ v ∈ X i, y0 i v ^ 2) + (mX : ℝ) * α ^ 2 := by rw [hy0_sum i, hXcard i]; ring
    simp_rw [hpart, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num; ring
  have hAT_split : ∀ p ∈ H_edges, AT y p = AT y0 p + 4 * α := by
    intro p hp
    have hpX := (Finset.mem_filter.mp hp).2
    unfold AT
    calc ∑ i : Fin 4, y i (pi n i p)
        = ∑ i : Fin 4, (y0 i (pi n i p) + α) :=
          Finset.sum_congr rfl (fun i _ => by simp only [y0, hpX i, ↓reduceIte]; ring)
      _ = (∑ i : Fin 4, y0 i (pi n i p)) + 4 * α := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          norm_num
  have hquad_expand : ∑ p ∈ H_edges, (AT y p) ^ 2 =
      (∑ p ∈ H_edges, (AT y0 p) ^ 2) + 8 * α * (∑ p ∈ H_edges, AT y0 p) +
      16 * (H_edges.card : ℝ) * α ^ 2 := by
    calc ∑ p ∈ H_edges, (AT y p) ^ 2
        = ∑ p ∈ H_edges, ((AT y0 p) ^ 2 + 8 * α * AT y0 p + 16 * α ^ 2) :=
          Finset.sum_congr rfl (fun p hp => by rw [hAT_split p hp]; ring)
      _ = (∑ p ∈ H_edges, (AT y0 p) ^ 2) + 8 * α * (∑ p ∈ H_edges, AT y0 p) +
          16 * (H_edges.card : ℝ) * α ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  set δ := 2 * δE + 9 * (k : ℝ)
  have hδ_nonneg : 0 ≤ δ := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith only [hδE, hk0]
  have hcross : |8 * α * ∑ p ∈ H_edges, AT y0 p| ≤
      4 * δ * ((∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) + 4 * (mX : ℝ) * α ^ 2) := by
    have hsum_AT : ∑ p ∈ H_edges, AT y0 p = ∑ i : Fin 4, ∑ v ∈ X i, ((dX i v : ℝ) - d0) * y0 i v := by
      unfold AT; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      have hfib : ∑ p ∈ H_edges, y0 i (pi n i p) = ∑ v ∈ X i, (dX i v : ℝ) * y0 i v := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := pi n i) (t := X i)
          (by intro p hp; exact (Finset.mem_filter.mp hp).2 i)]
        apply Finset.sum_congr rfl; intro v _
        calc ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y0 i (pi n i p)
            = ∑ _p ∈ H_edges.filter (fun p => pi n i p = v), y0 i v :=
              Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
          _ = (dX i v : ℝ) * y0 i v := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hfib]
      have hzero : ∑ v ∈ X i, d0 * y0 i v = 0 := by rw [← Finset.mul_sum, hy0_sum i, mul_zero]
      simp_rw [sub_mul, Finset.sum_sub_distrib, hzero, sub_zero]
    rw [hsum_AT]
    have hle_sum : |∑ i : Fin 4, ∑ v ∈ X i, ((dX i v : ℝ) - d0) * y0 i v| ≤
        δ * ∑ i : Fin 4, ∑ v ∈ X i, |y0 i v| := by
      calc |∑ i : Fin 4, ∑ v ∈ X i, ((dX i v : ℝ) - d0) * y0 i v|
          ≤ ∑ i : Fin 4, ∑ v ∈ X i, |((dX i v : ℝ) - d0) * y0 i v| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ i : Fin 4, ∑ v ∈ X i, δ * |y0 i v| := by
            apply Finset.sum_le_sum; intro i _
            apply Finset.sum_le_sum; intro v hv
            rw [abs_mul]
            have hdiff : |(dX i v : ℝ) - d0| ≤ δ := by
              rw [abs_le]
              have h1 := hdX_bounds i v hv
              constructor <;> linarith only [h1.1, h1.2, hd0_bounds.1, hd0_bounds.2]
            exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
        _ = δ * ∑ i : Fin 4, ∑ v ∈ X i, |y0 i v| := by simp_rw [← Finset.mul_sum]
    have hcs_y0 : ∑ i : Fin 4, ∑ v ∈ X i, |y0 i v| ≤
        Real.sqrt (4 * (mX : ℝ)) * Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) := by
      have hpart_cs : ∀ i : Fin 4, ∑ v ∈ X i, |y0 i v| ≤
          Real.sqrt (mX : ℝ) * Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) := by
        intro i
        have h := sq_sum_le_card_mul_sum_sq (s := X i) (f := fun v => |y0 i v|)
        simp_rw [sq_abs, hXcard i] at h
        calc ∑ v ∈ X i, |y0 i v|
            = Real.sqrt ((∑ v ∈ X i, |y0 i v|) ^ 2) :=
              (Real.sqrt_sq (Finset.sum_nonneg (fun v _ => abs_nonneg _))).symm
          _ ≤ Real.sqrt ((mX : ℝ) * ∑ v ∈ X i, y0 i v ^ 2) := Real.sqrt_le_sqrt h
          _ = Real.sqrt (mX : ℝ) * Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) := Real.sqrt_mul hmX_r.le _
      have hsum4 : (∑ i : Fin 4, Real.sqrt (∑ v ∈ X i, y0 i v ^ 2)) ^ 2 ≤
          4 * ∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2 := by
        have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
          (f := fun i => Real.sqrt (∑ v ∈ X i, y0 i v ^ 2))
        simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
        have hsq : ∀ i : Fin 4, Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) ^ 2 = ∑ v ∈ X i, y0 i v ^ 2 :=
          fun i => Real.sq_sqrt (Finset.sum_nonneg (fun v _ => sq_nonneg _))
        simp_rw [hsq] at h; exact h
      calc ∑ i : Fin 4, ∑ v ∈ X i, |y0 i v|
          ≤ Real.sqrt (mX : ℝ) * ∑ i : Fin 4, Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => hpart_cs i)
        _ ≤ Real.sqrt (mX : ℝ) * Real.sqrt (4 * ∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            calc ∑ i : Fin 4, Real.sqrt (∑ v ∈ X i, y0 i v ^ 2)
                = Real.sqrt ((∑ i : Fin 4, Real.sqrt (∑ v ∈ X i, y0 i v ^ 2)) ^ 2) :=
                  (Real.sqrt_sq (Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _))).symm
              _ ≤ Real.sqrt (4 * ∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) := Real.sqrt_le_sqrt hsum4
        _ = Real.sqrt (4 * (mX : ℝ)) * Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
              Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; ring
    have hamgm : 2 * (Real.sqrt (4 * (mX : ℝ)) * |α|) *
          Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) ≤
        4 * (mX : ℝ) * α ^ 2 + ∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2 := by
      have h1 : (Real.sqrt (4 * (mX : ℝ)) * |α|) ^ 2 = 4 * (mX : ℝ) * α ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
      have h2 : Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) ^ 2 =
          ∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun v _ => sq_nonneg _)))
      have hsq := sq_nonneg (Real.sqrt (4 * (mX : ℝ)) * |α| -
        Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2))
      nlinarith only [h1, h2, hsq]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hprod : 8 * |α| * |∑ i : Fin 4, ∑ v ∈ X i, ((dX i v : ℝ) - d0) * y0 i v| ≤
        8 * |α| * (δ * (Real.sqrt (4 * (mX : ℝ)) * Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2))) :=
      mul_le_mul_of_nonneg_left (le_trans hle_sum (mul_le_mul_of_nonneg_left hcs_y0 hδ_nonneg)) (by positivity)
    have h4δ := mul_le_mul_of_nonneg_left hamgm (show 0 ≤ 4 * δ by linarith only [hδ_nonneg])
    linarith only [hprod, h4δ]
  set BE := Real.sqrt (dmax + (mE : ℝ) * cdev)
  have hquad_y0 : (dmin - 3 * BE - 18 * (k : ℝ)) * (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) ≤
      ∑ p ∈ H_edges, (AT y0 p) ^ 2 := by
    have hexp_y0 : ∑ p ∈ H_edges, (AT y0 p) ^ 2 =
        (∑ i : Fin 4, ∑ v ∈ X i, (dX i v : ℝ) * y0 i v ^ 2) +
        ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, ∑ p ∈ H_edges, y0 i (pi n i p) * y0 j (pi n j p) := by
      have hsq_p : ∀ p : ZMod n × ZMod n, (AT y0 p) ^ 2 =
          (∑ i : Fin 4, y0 i (pi n i p) ^ 2) +
          ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, y0 i (pi n i p) * y0 j (pi n j p) := by
        intro p; unfold AT
        rw [sq, Finset.sum_mul]
        calc ∑ i : Fin 4, y0 i (pi n i p) * ∑ j : Fin 4, y0 j (pi n j p)
            = ∑ i : Fin 4, (y0 i (pi n i p) ^ 2 +
                ∑ j ∈ Finset.univ.erase i, y0 i (pi n i p) * y0 j (pi n j p)) := by
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
          _ = _ := Finset.sum_add_distrib
      simp_rw [hsq_p, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_fiberwise_of_maps_to (g := pi n i) (t := X i)
          (by intro p hp; exact (Finset.mem_filter.mp hp).2 i)]
        apply Finset.sum_congr rfl; intro v _
        calc ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y0 i (pi n i p) ^ 2
            = ∑ _p ∈ H_edges.filter (fun p => pi n i p = v), y0 i v ^ 2 :=
              Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
          _ = (dX i v : ℝ) * y0 i v ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
    rw [hexp_y0]
    have hdiag_lo : dmin * (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) ≤
        ∑ i : Fin 4, ∑ v ∈ X i, (dX i v : ℝ) * y0 i v ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro v hv
      exact mul_le_mul_of_nonneg_right (hdX_bounds i v hv).1 (sq_nonneg _)
    have hdE_le : ∀ r : Fin 4, ∀ v ∈ E r,
        ((E_edges.filter fun p => pi n r p = v).card : ℝ) ≤ dmax := by
      intro r v hv
      have heq : (E_edges.filter fun p => pi n r p = v).card =
          (Finset.univ.filter fun p : ZMod n × ZMod n =>
            pi n r p = v ∧ ∀ j : Fin 4, pi n j p ∈ E j).card := by
        unfold E_edges; congr 1; ext p; simp [and_comm]
      rw [heq]; exact (hdE_bounds r v hv).2
    have hoff_pair : ∀ (i j : Fin 4), i ≠ j →
        |∑ p ∈ H_edges, y0 i (pi n i p) * y0 j (pi n j p)| ≤
          (BE / 2 + 3 * (k : ℝ)) * ((∑ v ∈ X i, y0 i v ^ 2) + (∑ v ∈ X j, y0 j v ^ 2)) := by
      intro i j hij
      have hdiff_eq : ∑ p ∈ H_edges, y0 i (pi n i p) * y0 j (pi n j p) =
          (∑ p ∈ E_edges, y0 i (pi n i p) * y0 j (pi n j p)) -
          (∑ p ∈ E_edges \ H_edges, y0 i (pi n i p) * y0 j (pi n j p)) := by
        have hsd := Finset.sum_sdiff hHsubE (f := fun p => y0 i (pi n i p) * y0 j (pi n j p))
        linarith only [hsd]
      rw [hdiff_eq]
      have h1 := off_E_bound hn E X (fun r => Finset.sdiff_subset) hEcard hdmax_pos.le hμc hcdev
        hdE_le hcodegE y0 hy0_supp hy0_sum i j hij
      have h2 := off_del_bound hn E S hScard hSk y0 hy0_supp i j hij
      have hBE_nonneg : 0 ≤ BE := Real.sqrt_nonneg _
      have hamgm_ij : Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) * Real.sqrt (∑ v ∈ X j, y0 j v ^ 2) ≤
          ((∑ v ∈ X i, y0 i v ^ 2) + (∑ v ∈ X j, y0 j v ^ 2)) / 2 := by
        have ha := Real.sq_sqrt (Finset.sum_nonneg (fun v (_ : v ∈ X i) => sq_nonneg (y0 i v)))
        have hb := Real.sq_sqrt (Finset.sum_nonneg (fun v (_ : v ∈ X j) => sq_nonneg (y0 j v)))
        have hsq := sq_nonneg (Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) - Real.sqrt (∑ v ∈ X j, y0 j v ^ 2))
        nlinarith only [ha, hb, hsq]
      have htri := abs_sub (∑ p ∈ E_edges, y0 i (pi n i p) * y0 j (pi n j p))
        (∑ p ∈ E_edges \ H_edges, y0 i (pi n i p) * y0 j (pi n j p))
      have h1' : |∑ p ∈ E_edges, y0 i (pi n i p) * y0 j (pi n j p)| ≤
          BE * (Real.sqrt (∑ v ∈ X i, y0 i v ^ 2) * Real.sqrt (∑ v ∈ X j, y0 j v ^ 2)) := by
        simpa only [mul_assoc] using h1
      have hBE_mul := mul_le_mul_of_nonneg_left hamgm_ij hBE_nonneg
      linarith only [h1', h2, htri, hBE_mul]
    have hoff_total : |∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
          ∑ p ∈ H_edges, y0 i (pi n i p) * y0 j (pi n j p)| ≤
        (3 * BE + 18 * (k : ℝ)) * (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) := by
      calc |∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
            ∑ p ∈ H_edges, y0 i (pi n i p) * y0 j (pi n j p)|
          ≤ ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
            |∑ p ∈ H_edges, y0 i (pi n i p) * y0 j (pi n j p)| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
            (BE / 2 + 3 * (k : ℝ)) * ((∑ v ∈ X i, y0 i v ^ 2) + (∑ v ∈ X j, y0 j v ^ 2)) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j hj =>
              hoff_pair i j (Finset.mem_erase.mp hj).1.symm))
        _ = (3 * BE + 18 * (k : ℝ)) * (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) := by
            let f (r : Fin 4) : ℝ := ∑ v ∈ X r, y0 r v ^ 2
            have hinner : ∀ i : Fin 4, ∑ j ∈ Finset.univ.erase i, (f i + f j) =
                2 * f i + ∑ j : Fin 4, f j := by
              intro i
              rw [Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
              have her := Finset.add_sum_erase (Finset.univ : Finset (Fin 4)) f (Finset.mem_univ i)
              norm_num; linarith only [her]
            simp_rw [← Finset.mul_sum]
            change (BE / 2 + 3 * (k : ℝ)) * ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, (f i + f j) =
              (3 * BE + 18 * (k : ℝ)) * ∑ i : Fin 4, f i
            simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            norm_num; ring
    have hneg := neg_abs_le (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i,
      ∑ p ∈ H_edges, y0 i (pi n i p) * y0 j (pi n j p))
    linarith only [hdiag_lo, hoff_total, hneg]
  have hcross_lo := neg_abs_le (8 * α * ∑ p ∈ H_edges, AT y0 p)
  have hBE_nonneg : 0 ≤ BE := Real.sqrt_nonneg _
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hy0_sq_nonneg : 0 ≤ ∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun v _ => sq_nonneg _))
  have hα_nonneg : 0 ≤ 4 * (mX : ℝ) * α ^ 2 := by positivity
  have hcoerc' : 3 * BE + 18 * (k : ℝ) + 4 * δ ≤ dmin / 2 := hcoerc
  have hcoerc_y0 : (dmin / 2 + 4 * δ) * (∑ i : Fin 4, ∑ v ∈ X i, y0 i v ^ 2) ≤
      ∑ p ∈ H_edges, (AT y0 p) ^ 2 := by
    have hcoef : dmin / 2 + 4 * δ ≤ dmin - 3 * BE - 18 * (k : ℝ) := by linarith only [hcoerc']
    exact le_trans (mul_le_mul_of_nonneg_right hcoef hy0_sq_nonneg) hquad_y0
  have hcoerc_α : (dmin / 2 + 4 * δ) * (4 * (mX : ℝ) * α ^ 2) ≤
      16 * ((mX : ℝ) * d0) * α ^ 2 := by
    have hcoef : dmin / 2 + 4 * δ ≤ 4 * d0 := by
      linarith only [hcoerc', hd0_bounds.1, hdmin_pos, hBE_nonneg, hk_nonneg]
    have hmul := mul_le_mul_of_nonneg_right hcoef hα_nonneg
    linarith only [hmul]
  change (dmin / 2) * (∑ i : Fin 4, ∑ v ∈ X i, y i v ^ 2) ≤ ∑ p ∈ H_edges, (AT y p) ^ 2
  rw [hquad_expand, hnorm_split, hHcard_eq]
  linarith only [hcoerc_y0, hcoerc_α, hcross, hcross_lo]

private lemma pt_bound_of_l2 {n : ℕ} [NeZero n] (hn : Odd n)
    (X : Fin 4 → Finset (ZMod n)) {k : ℕ} {dbar δE d0 S_eps : ℝ}
    (hδE : 0 ≤ δE)
    (hdmin_pos : 0 < dbar - δE - 9 * (k : ℝ))
    (hd0_bounds : dbar - δE - 9 * (k : ℝ) ≤ d0 ∧ d0 ≤ dbar + δE)
    (hdX_bounds : ∀ i : Fin 4, ∀ v ∈ X i,
      dbar - δE - 9 * (k : ℝ) ≤
        (((Finset.univ.filter fun p : ZMod n × ZMod n => ∀ r : Fin 4, pi n r p ∈ X r).filter
          fun p => pi n i p = v).card : ℝ) ∧
      (((Finset.univ.filter fun p : ZMod n × ZMod n => ∀ r : Fin 4, pi n r p ∈ X r).filter
          fun p => pi n i p = v).card : ℝ) ≤ dbar + δE)
    (y : Fin 4 → ZMod n → ℝ)
    (hMy_eq : ∀ i : Fin 4, ∀ v ∈ X i,
      ∑ p ∈ (Finset.univ.filter fun p : ZMod n × ZMod n => ∀ r : Fin 4, pi n r p ∈ X r).filter
        (fun p => pi n i p = v), (∑ j : Fin 4, y j (pi n j p)) =
      1 - (((Finset.univ.filter fun p : ZMod n × ZMod n => ∀ r : Fin 4, pi n r p ∈ X r).filter
        fun p => pi n i p = v).card : ℝ) / d0)
    (hy_norm2 : Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y i v ^ 2) ≤
      (2 / (dbar - δE - 9 * (k : ℝ))) * (Real.sqrt S_eps / d0))
    (hy_small : (2 * δE + 9 * (k : ℝ)) / (dbar - δE - 9 * (k : ℝ)) +
      (6 / ((dbar - δE - 9 * (k : ℝ)) * Real.sqrt (dbar - δE - 9 * (k : ℝ)))) * Real.sqrt S_eps ≤
      (dbar - δE - 9 * (k : ℝ)) / (8 * (dbar + δE)))
    (i : Fin 4) (v : ZMod n) (hv : v ∈ X i) :
    |y i v| ≤ 1 / (8 * d0) := by
  set dmin := dbar - δE - 9 * (k : ℝ)
  set dmax := dbar + δE
  let H_edges : Finset (ZMod n × ZMod n) := Finset.univ.filter fun p => ∀ r : Fin 4, pi n r p ∈ X r
  let dX (r : Fin 4) (u : ZMod n) : ℕ := (H_edges.filter fun p => pi n r p = u).card
  have hd0_pos : 0 < d0 := lt_of_lt_of_le hdmin_pos hd0_bounds.1
  have hdXv_pos : 0 < (dX i v : ℝ) := lt_of_lt_of_le hdmin_pos (hdX_bounds i v hv).1
  have hrow : (dX i v : ℝ) * y i v +
      ∑ j ∈ Finset.univ.erase i, ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p) =
      1 - (dX i v : ℝ) / d0 := by
    rw [← hMy_eq i v hv]
    have hsplit : ∀ p ∈ H_edges.filter (fun p => pi n i p = v),
        ∑ j : Fin 4, y j (pi n j p) = y i v + ∑ j ∈ Finset.univ.erase i, y j (pi n j p) := by
      intro p hp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), (Finset.mem_filter.mp hp).2]
    calc (dX i v : ℝ) * y i v +
          ∑ j ∈ Finset.univ.erase i, ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p)
        = (∑ _p ∈ H_edges.filter (fun p => pi n i p = v), y i v) +
          ∑ p ∈ H_edges.filter (fun p => pi n i p = v), ∑ j ∈ Finset.univ.erase i, y j (pi n j p) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
      _ = ∑ p ∈ H_edges.filter (fun p => pi n i p = v),
            (y i v + ∑ j ∈ Finset.univ.erase i, y j (pi n j p)) := (Finset.sum_add_distrib).symm
      _ = ∑ p ∈ H_edges.filter (fun p => pi n i p = v), ∑ j : Fin 4, y j (pi n j p) :=
          Finset.sum_congr rfl (fun p hp => (hsplit p hp).symm)
  have hoff_row : ∀ j ∈ Finset.univ.erase i,
      |∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p)| ≤
        Real.sqrt (dX i v : ℝ) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hcs := sq_sum_le_card_mul_sum_sq
      (s := H_edges.filter (fun p => pi n i p = v)) (f := fun p => |y j (pi n j p)|)
    simp_rw [sq_abs] at hcs
    have hsum_inj : ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p) ^ 2 ≤
        ∑ u ∈ X j, y j u ^ 2 := by
      have himg : ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p) ^ 2 =
          ∑ u ∈ (H_edges.filter (fun p => pi n i p = v)).image (pi n j), y j u ^ 2 := by
        symm
        apply Finset.sum_image
        intro p hp q hq hEq
        exact eq_of_pi_eq hn hji.symm
          ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hEq
      rw [himg]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro u hu
        rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 j
      · intro u _ _; exact sq_nonneg _
    have hsum_all : ∑ u ∈ X j, y j u ^ 2 ≤ ∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2 :=
      Finset.single_le_sum (fun r _ => Finset.sum_nonneg (fun u _ => sq_nonneg _)) (Finset.mem_univ j)
    have hsq_le : (∑ p ∈ H_edges.filter (fun p => pi n i p = v), |y j (pi n j p)|) ^ 2 ≤
        (dX i v : ℝ) * ∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2 :=
      le_trans hcs (mul_le_mul_of_nonneg_left (le_trans hsum_inj hsum_all) (Nat.cast_nonneg _))
    calc |∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p)|
        ≤ ∑ p ∈ H_edges.filter (fun p => pi n i p = v), |y j (pi n j p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = Real.sqrt ((∑ p ∈ H_edges.filter (fun p => pi n i p = v), |y j (pi n j p)|) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg (fun p _ => abs_nonneg _))).symm
      _ ≤ Real.sqrt ((dX i v : ℝ) * ∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (dX i v : ℝ) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg _) _
  have hrow_abs : (dX i v : ℝ) * |y i v| ≤
      |1 - (dX i v : ℝ) / d0| + 3 * Real.sqrt (dX i v : ℝ) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) := by
    have heq : (dX i v : ℝ) * y i v = (1 - (dX i v : ℝ) / d0) -
        ∑ j ∈ Finset.univ.erase i, ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p) := by
      linarith only [hrow]
    have h1 : (dX i v : ℝ) * |y i v| = |(dX i v : ℝ) * y i v| := by
      rw [abs_mul, abs_of_pos hdXv_pos]
    rw [h1, heq]
    have htri := abs_sub (1 - (dX i v : ℝ) / d0)
      (∑ j ∈ Finset.univ.erase i, ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p))
    have hsum3 : |∑ j ∈ Finset.univ.erase i, ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p)| ≤
        3 * Real.sqrt (dX i v : ℝ) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) := by
      calc |∑ j ∈ Finset.univ.erase i, ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p)|
          ≤ ∑ j ∈ Finset.univ.erase i, |∑ p ∈ H_edges.filter (fun p => pi n i p = v), y j (pi n j p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase i,
            Real.sqrt (dX i v : ℝ) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) :=
            Finset.sum_le_sum hoff_row
        _ = 3 * Real.sqrt (dX i v : ℝ) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]; norm_num; ring
    linarith only [htri, hsum3]
  have hneps_pt : |1 - (dX i v : ℝ) / d0| ≤ (2 * δE + 9 * (k : ℝ)) / d0 := by
    have heq : 1 - (dX i v : ℝ) / d0 = (d0 - (dX i v : ℝ)) / d0 := by field_simp [hd0_pos.ne']
    rw [heq, abs_div, abs_of_pos hd0_pos]
    apply div_le_div_of_nonneg_right _ hd0_pos.le
    rw [abs_le]
    have hxb := hdX_bounds i v hv
    constructor <;> linarith only [hxb.1, hxb.2, hd0_bounds.1, hd0_bounds.2]
  have hdiv_row : |y i v| ≤
      |1 - (dX i v : ℝ) / d0| / (dX i v : ℝ) +
      (3 / Real.sqrt (dX i v : ℝ)) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) := by
    have h1 := (le_div_iff₀' hdXv_pos).mpr hrow_abs
    rw [add_div] at h1
    have h2 : 3 * Real.sqrt (dX i v : ℝ) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) / (dX i v : ℝ) =
        (3 / Real.sqrt (dX i v : ℝ)) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) := by
      have hsp : 0 < Real.sqrt (dX i v : ℝ) := Real.sqrt_pos.mpr hdXv_pos
      field_simp [hdXv_pos.ne', hsp.ne']
      rw [Real.sq_sqrt hdXv_pos.le, mul_comm]
    linarith only [h1, h2]
  have hterm1 : |1 - (dX i v : ℝ) / d0| / (dX i v : ℝ) ≤ (2 * δE + 9 * (k : ℝ)) / dmin / d0 := by
    calc |1 - (dX i v : ℝ) / d0| / (dX i v : ℝ)
        ≤ ((2 * δE + 9 * (k : ℝ)) / d0) / dmin :=
          div_le_div₀ (by positivity) hneps_pt hdmin_pos (hdX_bounds i v hv).1
      _ = (2 * δE + 9 * (k : ℝ)) / dmin / d0 := by rw [div_right_comm]
  have hterm2 : (3 / Real.sqrt (dX i v : ℝ)) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2) ≤
      (6 / (dmin * Real.sqrt dmin)) * Real.sqrt S_eps / d0 := by
    have hsle : Real.sqrt dmin ≤ Real.sqrt (dX i v : ℝ) := Real.sqrt_le_sqrt (hdX_bounds i v hv).1
    have hsp : 0 < Real.sqrt dmin := Real.sqrt_pos.mpr hdmin_pos
    have h3le : 3 / Real.sqrt (dX i v : ℝ) ≤ 3 / Real.sqrt dmin :=
      div_le_div_of_nonneg_left (by norm_num) hsp hsle
    calc (3 / Real.sqrt (dX i v : ℝ)) * Real.sqrt (∑ r : Fin 4, ∑ u ∈ X r, y r u ^ 2)
        ≤ (3 / Real.sqrt dmin) * ((2 / dmin) * (Real.sqrt S_eps / d0)) :=
          mul_le_mul h3le hy_norm2 (Real.sqrt_nonneg _) (by positivity)
      _ = (6 / (dmin * Real.sqrt dmin)) * Real.sqrt S_eps / d0 := by ring
  have hcomb : |y i v| ≤ (dmin / (8 * dmax)) / d0 := by
    have h1 : (2 * δE + 9 * (k : ℝ)) / dmin / d0 +
        (6 / (dmin * Real.sqrt dmin)) * Real.sqrt S_eps / d0 =
        ((2 * δE + 9 * (k : ℝ)) / dmin + (6 / (dmin * Real.sqrt dmin)) * Real.sqrt S_eps) / d0 := by
      rw [← add_div]
    have h2 := div_le_div_of_nonneg_right hy_small hd0_pos.le
    linarith only [hdiv_row, hterm1, hterm2, h1, h2]
  have hfin : (dmin / (8 * dmax)) / d0 ≤ 1 / (8 * d0) := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hdmin_le_dmax : dmin ≤ dmax := by linarith only [hδE, hk0]
    have hdmax_pos : 0 < dmax := by linarith only [hdmin_pos, hdmin_le_dmax]
    have h1 : dmin / (8 * dmax) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hdmin_le_dmax]
    calc (dmin / (8 * dmax)) / d0 ≤ (1 / 8) / d0 := div_le_div_of_nonneg_right h1 hd0_pos.le
      _ = 1 / (8 * d0) := by rw [div_div]
  exact le_trans hcomb hfin

private lemma eps_sq_bound_aux {n : ℕ} [NeZero n]
    (E S : Fin 4 → Finset (ZMod n))
    (hSE : ∀ i, S i ⊆ E i)
    (hEcard : ∀ i, (E i).card = (E 0).card)
    (hScard : ∀ i, (S i).card = (S 0).card)
    {k : ℕ} {dbar δE d0 : ℝ}
    (hδE : 0 ≤ δE) (hmX_pos : 0 < (E 0).card - (S 0).card)
    (hd0_pos : 0 < d0) (hd0_le : d0 ≤ dbar + δE)
    (dE dX : Fin 4 → ZMod n → ℕ)
    (hdX_le_dE : ∀ i v, dX i v ≤ dE i v)
    (hdE_abs : ∀ i : Fin 4, ∀ v ∈ E i, |(dE i v : ℝ) - dbar| ≤ δE)
    (hd_del_le : ∀ i : Fin 4, ∀ v ∈ E i \ S i, dE i v - dX i v ≤ 9 * k)
    (hsum_dX : ∀ i : Fin 4, ∑ v ∈ E i \ S i, dX i v = ∑ v ∈ E 0 \ S 0, dX 0 v)
    (hHcard : ((∑ v ∈ E 0 \ S 0, dX 0 v : ℕ) : ℝ) / (((E 0).card - (S 0).card : ℕ) : ℝ) = d0)
    (hsum_del : ∀ i : Fin 4, ∑ v ∈ E i \ S i, ((dE i v - dX i v : ℕ) : ℝ) ≤ 9 * (k : ℝ) * (dbar + δE)) :
    let X := fun i => E i \ S i
    let mE := (E 0).card
    let mX := (E 0).card - (S 0).card
    let dmax := dbar + δE
    let S_eps : ℝ := 3 * (4 * (mE : ℝ) * δE ^ 2 +
      4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * dmax / (mX : ℝ)) ^ 2 +
      324 * (k : ℝ) ^ 2 * dmax)
    ∑ i : Fin 4, ∑ v ∈ X i, (1 - (dX i v : ℝ) / d0) ^ 2 ≤ S_eps / d0 ^ 2 := by
  intro X mE mX dmax S_eps
  have hXcard : ∀ i : Fin 4, (X i).card = mX := fun i => by
    change (E i \ S i).card = mX
    rw [Finset.card_sdiff_of_subset (hSE i), hEcard i, hScard i]
  have hmX_r : (0 : ℝ) < (mX : ℝ) := Nat.cast_pos.mpr hmX_pos
  have hmX_le_mE : mX ≤ mE := Nat.sub_le _ _
  have hdmax_pos : 0 < dmax := by linarith only [hd0_pos, hd0_le]
  have hdiff_d0 : |dbar - d0| ≤ δE + 9 * (k : ℝ) * dmax / (mX : ℝ) := by
    rw [abs_le]
    have hhi : d0 - dbar ≤ δE + 9 * (k : ℝ) * dmax / (mX : ℝ) := by
      have hnn : 0 ≤ 9 * (k : ℝ) * dmax / (mX : ℝ) := by positivity
      linarith only [hd0_le, hnn]
    have hlo : dbar - d0 ≤ δE + 9 * (k : ℝ) * dmax / (mX : ℝ) := by
      have hsum_split : ((∑ v ∈ X 0, dX 0 v : ℕ) : ℝ) =
          (∑ v ∈ X 0, (dE 0 v : ℝ)) - ∑ v ∈ X 0, ((dE 0 v - dX 0 v : ℕ) : ℝ) := by
        rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro v _
        rw [Nat.cast_sub (hdX_le_dE 0 v)]; ring
      have hsum_E_lo : (mX : ℝ) * (dbar - δE) ≤ ∑ v ∈ X 0, (dE 0 v : ℝ) := by
        rw [← hXcard 0]
        calc ((X 0).card : ℝ) * (dbar - δE) = ∑ _v ∈ X 0, (dbar - δE) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ X 0, (dE 0 v : ℝ) :=
              Finset.sum_le_sum (fun v hv => by
                have h := abs_le.mp (hdE_abs 0 v (Finset.mem_sdiff.mp hv).1)
                linarith only [h.1])
      have hcard_lo : (mX : ℝ) * (dbar - δE) - 9 * (k : ℝ) * dmax ≤ ((∑ v ∈ X 0, dX 0 v : ℕ) : ℝ) := by
        linarith only [hsum_split, hsum_E_lo, hsum_del 0]
      have hdiv_lo := (le_div_iff₀' hmX_r).mpr (show (mX : ℝ) * (dbar - δE - 9 * (k : ℝ) * dmax / (mX : ℝ)) ≤
        ((∑ v ∈ X 0, dX 0 v : ℕ) : ℝ) by
        have hmul_eq : (mX : ℝ) * (dbar - δE - 9 * (k : ℝ) * dmax / (mX : ℝ)) =
            (mX : ℝ) * (dbar - δE) - 9 * (k : ℝ) * dmax := by field_simp [hmX_r.ne']
        linarith only [hcard_lo, hmul_eq])
      rw [hHcard] at hdiv_lo
      linarith only [hdiv_lo]
    exact ⟨by linarith only [hhi], hlo⟩
  have hnum_le : ∑ i : Fin 4, ∑ v ∈ X i, ((dX i v : ℝ) - d0) ^ 2 ≤ S_eps := by
    have hpt : ∀ i : Fin 4, ∀ v ∈ X i, ((dX i v : ℝ) - d0) ^ 2 ≤
        3 * (((dE i v : ℝ) - dbar) ^ 2 + (dbar - d0) ^ 2 + ((dE i v - dX i v : ℕ) : ℝ) ^ 2) := by
      intro i v _
      have hsub : (dX i v : ℝ) - d0 = ((dE i v : ℝ) - dbar) + (dbar - d0) - ((dE i v - dX i v : ℕ) : ℝ) := by
        rw [Nat.cast_sub (hdX_le_dE i v)]; ring
      rw [hsub]
      set a := (dE i v : ℝ) - dbar
      set b := dbar - d0
      set c := ((dE i v - dX i v : ℕ) : ℝ)
      nlinarith only [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]
    calc ∑ i : Fin 4, ∑ v ∈ X i, ((dX i v : ℝ) - d0) ^ 2
        ≤ ∑ i : Fin 4, ∑ v ∈ X i,
            3 * (((dE i v : ℝ) - dbar) ^ 2 + (dbar - d0) ^ 2 + ((dE i v - dX i v : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun v hv => hpt i v hv))
      _ = 3 * ((∑ i : Fin 4, ∑ v ∈ X i, ((dE i v : ℝ) - dbar) ^ 2) +
               (∑ i : Fin 4, ∑ _v ∈ X i, (dbar - d0) ^ 2) +
               (∑ i : Fin 4, ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ) ^ 2)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ S_eps := by
          have h1 : ∑ i : Fin 4, ∑ v ∈ X i, ((dE i v : ℝ) - dbar) ^ 2 ≤ 4 * (mE : ℝ) * δE ^ 2 := by
            calc ∑ i : Fin 4, ∑ v ∈ X i, ((dE i v : ℝ) - dbar) ^ 2
                ≤ ∑ i : Fin 4, ∑ _v ∈ X i, δE ^ 2 := by
                  apply Finset.sum_le_sum; intro i _
                  apply Finset.sum_le_sum; intro v hv
                  have hab := abs_le.mp (hdE_abs i v (Finset.mem_sdiff.mp hv).1)
                  nlinarith only [hab.1, hab.2]
              _ = 4 * (mX : ℝ) * δE ^ 2 := by
                  simp_rw [Finset.sum_const, nsmul_eq_mul, hXcard, Finset.sum_const,
                    Finset.card_univ, Fintype.card_fin]
                  norm_num; ring
              _ ≤ 4 * (mE : ℝ) * δE ^ 2 := by
                  have hmle : (mX : ℝ) ≤ (mE : ℝ) := by exact_mod_cast hmX_le_mE
                  nlinarith only [hmle, sq_nonneg δE]
          have h2 : ∑ i : Fin 4, ∑ _v ∈ X i, (dbar - d0) ^ 2 ≤
              4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * dmax / (mX : ℝ)) ^ 2 := by
            have hsq : (dbar - d0) ^ 2 ≤ (δE + 9 * (k : ℝ) * dmax / (mX : ℝ)) ^ 2 := by
              rw [← sq_abs]
              have hnn : 0 ≤ δE + 9 * (k : ℝ) * dmax / (mX : ℝ) := by positivity
              nlinarith only [hdiff_d0, hnn, abs_nonneg (dbar - d0)]
            have hmle : (mX : ℝ) ≤ (mE : ℝ) := by exact_mod_cast hmX_le_mE
            simp_rw [Finset.sum_const, nsmul_eq_mul, hXcard, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin]
            norm_num
            nlinarith only [hsq, hmle, sq_nonneg (δE + 9 * (k : ℝ) * dmax / (mX : ℝ))]
          have h3 : ∑ i : Fin 4, ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ) ^ 2 ≤
              324 * (k : ℝ) ^ 2 * dmax := by
            have hpart : ∀ i : Fin 4, ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ) ^ 2 ≤
                81 * (k : ℝ) ^ 2 * dmax := by
              intro i
              calc ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ) ^ 2
                  ≤ ∑ v ∈ X i, (9 * (k : ℝ)) * ((dE i v - dX i v : ℕ) : ℝ) := by
                    apply Finset.sum_le_sum; intro v hv
                    have hle : ((dE i v - dX i v : ℕ) : ℝ) ≤ 9 * (k : ℝ) := by
                      exact_mod_cast hd_del_le i v hv
                    rw [sq]
                    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
                _ = (9 * (k : ℝ)) * ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ) := by
                    rw [← Finset.mul_sum]
                _ ≤ (9 * (k : ℝ)) * (9 * (k : ℝ) * dmax) :=
                    mul_le_mul_of_nonneg_left (hsum_del i) (by positivity)
                _ = 81 * (k : ℝ) ^ 2 * dmax := by ring
            calc ∑ i : Fin 4, ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ) ^ 2
                ≤ ∑ _i : Fin 4, (81 * (k : ℝ) ^ 2 * dmax) := Finset.sum_le_sum (fun i _ => hpart i)
              _ = 324 * (k : ℝ) ^ 2 * dmax := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring
          have h_unused := hsum_dX
          simp only [S_eps]; linarith only [h1, h2, h3]
  have heq_eps : ∑ i : Fin 4, ∑ v ∈ X i, (1 - (dX i v : ℝ) / d0) ^ 2 =
      (∑ i : Fin 4, ∑ v ∈ X i, ((dX i v : ℝ) - d0) ^ 2) / d0 ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro v _
    field_simp [hd0_pos.ne']; ring
  rw [heq_eps]
  exact div_le_div_of_nonneg_right hnum_le (sq_nonneg d0)

private theorem frac_matching_of_quasirandom {n : ℕ} [NeZero n] (hn : Odd n)
    (E S : Fin 4 → Finset (ZMod n))
    (hSE : ∀ i, S i ⊆ E i)
    (hEcard : ∀ i, (E i).card = (E 0).card)
    (hScard : ∀ i, (S i).card = (S 0).card)
    {k : ℕ} (hSk : (S 0).card ≤ 3 * k)
    {dbar δE μ_c cdev wmax : ℝ}
    (hδE : 0 ≤ δE) (hμc : 0 ≤ μ_c) (hcdev : 0 ≤ cdev)
    (hdegE : ∀ i : Fin 4, ∀ v ∈ E i,
      |((Finset.univ.filter fun p : ZMod n × ZMod n =>
          pi n i p = v ∧ ∀ j : Fin 4, pi n j p ∈ E j).card : ℝ) - dbar| ≤ δE)
    (hcodegE : ∀ i j : Fin 4, (hij : i ≠ j) → ∀ u ∈ E i, ∀ u' ∈ E i, u ≠ u' →
      |((Finset.univ.filter fun x : ZMod n =>
          x ∈ E j ∧
          (∀ r : Fin 4, pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E r) ∧
          (∀ r : Fin 4, pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E r)).card : ℝ) - μ_c| ≤ cdev)
    (hmX_pos : 0 < (E 0).card - (S 0).card)
    (hdmin_pos : 0 < dbar - δE - 9 * (k : ℝ))
    (hcoerc : 3 * Real.sqrt ((dbar + δE) + ((E 0).card : ℝ) * cdev) + 18 * (k : ℝ) +
        4 * (2 * δE + 9 * (k : ℝ)) ≤ (dbar - δE - 9 * (k : ℝ)) / 2)
    (hy_small : (2 * δE + 9 * (k : ℝ)) / (dbar - δE - 9 * (k : ℝ)) +
        (6 / ((dbar - δE - 9 * (k : ℝ)) * Real.sqrt (dbar - δE - 9 * (k : ℝ)))) *
          Real.sqrt (3 * (4 * ((E 0).card : ℝ) * δE ^ 2 +
            4 * ((E 0).card : ℝ) *
              (δE + 9 * (k : ℝ) * (dbar + δE) / (((E 0).card - (S 0).card : ℕ) : ℝ)) ^ 2 +
            324 * (k : ℝ) ^ 2 * (dbar + δE))) ≤
        (dbar - δE - 9 * (k : ℝ)) / (8 * (dbar + δE)))
    (hwmax : 3 / (2 * (dbar - δE - 9 * (k : ℝ))) ≤ wmax) :
    let X := fun i => E i \ S i
    ∃ w : ZMod n × ZMod n → ℝ,
      (∀ p, 0 ≤ w p ∧ w p ≤ wmax) ∧
      (∀ p, ¬ (∀ i : Fin 4, pi n i p ∈ X i) → w p = 0) ∧
      (∀ i : Fin 4, ∀ v ∈ X i, ∑ p ∈ Finset.univ.filter (fun p => pi n i p = v), w p = 1) := by
  intro X
  set mE := (E 0).card
  set mX := (E 0).card - (S 0).card
  set dmin := dbar - δE - 9 * (k : ℝ)
  set dmax := dbar + δE
  have hXcard : ∀ i : Fin 4, (X i).card = mX := by
    intro i
    change (E i \ S i).card = mX
    rw [Finset.card_sdiff_of_subset (hSE i), hEcard i, hScard i]
  have hmX_r : (0 : ℝ) < (mX : ℝ) := Nat.cast_pos.mpr hmX_pos
  have hmX_le_mE : mX ≤ mE := Nat.sub_le _ _
  have hdmax_pos : 0 < dmax := by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  let E_edges : Finset (ZMod n × ZMod n) := Finset.univ.filter fun p => ∀ i : Fin 4, pi n i p ∈ E i
  let H_edges : Finset (ZMod n × ZMod n) := Finset.univ.filter fun p => ∀ i : Fin 4, pi n i p ∈ X i
  have hHsubE : H_edges ⊆ E_edges := by
    intro p hp
    simp only [H_edges, E_edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro i; exact (Finset.mem_sdiff.mp (hp i)).1
  let dE (i : Fin 4) (v : ZMod n) : ℕ := (E_edges.filter fun p => pi n i p = v).card
  let dX (i : Fin 4) (v : ZMod n) : ℕ := (H_edges.filter fun p => pi n i p = v).card
  have hdE_eq : ∀ i v, dE i v =
      (Finset.univ.filter fun p : ZMod n × ZMod n => pi n i p = v ∧ ∀ j : Fin 4, pi n j p ∈ E j).card := by
    intro i v; unfold dE E_edges; congr 1; ext p; simp [and_comm]
  have hdX_le_dE : ∀ i v, dX i v ≤ dE i v := by
    intro i v; exact Finset.card_le_card (Finset.filter_subset_filter _ hHsubE)
  have hdE_bounds : ∀ i : Fin 4, ∀ v ∈ E i, dbar - δE ≤ (dE i v : ℝ) ∧ (dE i v : ℝ) ≤ dmax := by
    intro i v hv
    have h := abs_le.mp (hdegE i v hv)
    rw [← hdE_eq i v] at h
    exact ⟨by linarith, by linarith⟩
  have hbad_card : ∀ (i j : Fin 4), i ≠ j → ∀ (v : ZMod n),
      (E_edges.filter fun p => pi n i p = v ∧ pi n j p ∈ S j).card ≤ (S j).card := by
    intro i j hij v
    refine Finset.card_le_card_of_injOn (pi n j) (fun p hp => (Finset.mem_filter.mp hp).2.2) ?_
    intro p hp q hq hEq
    exact eq_of_pi_eq hn hij
      ((Finset.mem_filter.mp hp).2.1.trans (Finset.mem_filter.mp hq).2.1.symm) hEq
  have hd_del_le : ∀ i : Fin 4, ∀ v ∈ X i, dE i v - dX i v ≤ 9 * k := by
    intro i v hv
    have hsub : (E_edges.filter fun p => pi n i p = v) \ (H_edges.filter fun p => pi n i p = v) ⊆
        (Finset.univ.erase i).biUnion fun j =>
          E_edges.filter fun p => pi n i p = v ∧ pi n j p ∈ S j := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpE, hpH⟩
      rcases Finset.mem_filter.mp hpE with ⟨hpE', hpi⟩
      have hpnotH : p ∉ H_edges := fun h => hpH (Finset.mem_filter.mpr ⟨h, hpi⟩)
      simp only [H_edges, Finset.mem_filter, Finset.mem_univ, true_and] at hpnotH
      push Not at hpnotH
      rcases hpnotH with ⟨j, hj⟩
      have hpEj : pi n j p ∈ E j := (Finset.mem_filter.mp hpE').2 j
      have hpSj : pi n j p ∈ S j := by
        by_contra hnot; exact hj (Finset.mem_sdiff.mpr ⟨hpEj, hnot⟩)
      have hji : j ≠ i := by
        rintro rfl; rw [hpi] at hpSj; exact (Finset.mem_sdiff.mp hv).2 hpSj
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
        Finset.mem_filter.mpr ⟨hpE', hpi, hpSj⟩⟩
    have hcard_sdiff : ((E_edges.filter fun p => pi n i p = v) \
        (H_edges.filter fun p => pi n i p = v)).card = dE i v - dX i v := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hHsubE)]
    rw [← hcard_sdiff]
    calc ((E_edges.filter fun p => pi n i p = v) \ (H_edges.filter fun p => pi n i p = v)).card
        ≤ ((Finset.univ.erase i).biUnion fun j =>
            E_edges.filter fun p => pi n i p = v ∧ pi n j p ∈ S j).card := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.univ.erase i, (E_edges.filter fun p => pi n i p = v ∧ pi n j p ∈ S j).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.univ.erase i, (S j).card := by
            apply Finset.sum_le_sum; intro j hj
            exact hbad_card i j (Finset.mem_erase.mp hj).1.symm v
      _ = 3 * (S 0).card := by
            simp_rw [hScard]
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
            norm_num
      _ ≤ 9 * k := by omega
  have hdX_bounds : ∀ i : Fin 4, ∀ v ∈ X i, dmin ≤ (dX i v : ℝ) ∧ (dX i v : ℝ) ≤ dmax := by
    intro i v hv
    have hvE : v ∈ E i := (Finset.mem_sdiff.mp hv).1
    have hE := hdE_bounds i v hvE
    have hle : dX i v ≤ dE i v := hdX_le_dE i v
    have hdel_r : (dE i v : ℝ) - (dX i v : ℝ) ≤ 9 * (k : ℝ) := by
      rw [← Nat.cast_sub hle]; exact_mod_cast hd_del_le i v hv
    have hle_r : (dX i v : ℝ) ≤ (dE i v : ℝ) := by exact_mod_cast hle
    exact ⟨by linarith, by linarith⟩
  have hsum_dX : ∀ i : Fin 4, ∑ v ∈ X i, dX i v = H_edges.card := by
    intro i
    simp only [dX]
    rw [← Finset.card_biUnion]
    · congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨v, _, hpH, _⟩; exact hpH
      · intro hpH; exact ⟨pi n i p, (Finset.mem_filter.mp hpH).2 i, hpH, rfl⟩
    · intro u _ v _ huv
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact huv ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  set d0 : ℝ := (H_edges.card : ℝ) / (mX : ℝ)
  have hd0_bounds : dmin ≤ d0 ∧ d0 ≤ dmax := by
    have hsum_r : ∑ v ∈ X 0, (dX 0 v : ℝ) = (H_edges.card : ℝ) := by exact_mod_cast hsum_dX 0
    have hlo : (mX : ℝ) * dmin ≤ (H_edges.card : ℝ) := by
      rw [← hsum_r, ← hXcard 0]
      calc ((X 0).card : ℝ) * dmin = ∑ _v ∈ X 0, dmin := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ X 0, (dX 0 v : ℝ) := Finset.sum_le_sum (fun v hv => (hdX_bounds 0 v hv).1)
    have hhi : (H_edges.card : ℝ) ≤ (mX : ℝ) * dmax := by
      rw [← hsum_r, ← hXcard 0]
      calc ∑ v ∈ X 0, (dX 0 v : ℝ) ≤ ∑ _v ∈ X 0, dmax :=
            Finset.sum_le_sum (fun v hv => (hdX_bounds 0 v hv).2)
        _ = ((X 0).card : ℝ) * dmax := by rw [Finset.sum_const, nsmul_eq_mul]
    exact ⟨(le_div_iff₀ hmX_r).mpr (by linarith), (div_le_iff₀ hmX_r).mpr (by linarith)⟩
  have hd0_pos : 0 < d0 := lt_of_lt_of_le hdmin_pos hd0_bounds.1
  have hsum_del : ∀ i : Fin 4, ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ) ≤ 9 * (k : ℝ) * dmax := by
    intro i
    let Dset : Finset (ZMod n × ZMod n) := (E_edges.filter fun p => pi n i p ∈ X i) \ H_edges
    have hDcard : Dset.card = ∑ v ∈ X i, (dE i v - dX i v) := by
      have hbi : Dset = (X i).biUnion fun v =>
          (E_edges.filter fun p => pi n i p = v) \ (H_edges.filter fun p => pi n i p = v) := by
        ext p; simp only [Dset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨hpE, hpX⟩, hpH⟩
          exact ⟨pi n i p, hpX, ⟨hpE, rfl⟩, fun h => hpH h.1⟩
        · rintro ⟨v, hv, ⟨hpE, hpi⟩, hpH⟩
          exact ⟨⟨hpE, hpi ▸ hv⟩, fun h => hpH ⟨h, hpi⟩⟩
      rw [hbi, Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro v _
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hHsubE)]
      · intro u _ v _ huv
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p hp1 hp2
        exact huv ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hp1).1).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp2).1).2)
    have hDsub : Dset ⊆ (Finset.univ.erase i).biUnion fun j =>
        (S j).biUnion fun s => E_edges.filter fun p => pi n j p = s := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpEX, hpH⟩
      rcases Finset.mem_filter.mp hpEX with ⟨hpE, hpXi⟩
      simp only [H_edges, Finset.mem_filter, Finset.mem_univ, true_and] at hpH
      push Not at hpH
      rcases hpH with ⟨j, hj⟩
      have hpEj : pi n j p ∈ E j := (Finset.mem_filter.mp hpE).2 j
      have hpSj : pi n j p ∈ S j := by
        by_contra hnot; exact hj (Finset.mem_sdiff.mpr ⟨hpEj, hnot⟩)
      have hji : j ≠ i := by rintro rfl; exact (Finset.mem_sdiff.mp hpXi).2 hpSj
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
        Finset.mem_biUnion.mpr ⟨pi n j p, hpSj, Finset.mem_filter.mpr ⟨hpE, rfl⟩⟩⟩
    have hDle_nat : ∑ v ∈ X i, (dE i v - dX i v) ≤ ∑ j ∈ Finset.univ.erase i, ∑ s ∈ S j, dE j s := by
      rw [← hDcard]
      calc Dset.card
          ≤ ((Finset.univ.erase i).biUnion fun j =>
              (S j).biUnion fun s => E_edges.filter fun p => pi n j p = s).card :=
            Finset.card_le_card hDsub
        _ ≤ ∑ j ∈ Finset.univ.erase i,
              ((S j).biUnion fun s => E_edges.filter fun p => pi n j p = s).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.univ.erase i, ∑ s ∈ S j, dE j s :=
            Finset.sum_le_sum (fun j _ => Finset.card_biUnion_le)
    have hDle_r : ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.univ.erase i, ∑ s ∈ S j, (dE j s : ℝ) := by exact_mod_cast hDle_nat
    calc ∑ v ∈ X i, ((dE i v - dX i v : ℕ) : ℝ)
        ≤ ∑ j ∈ Finset.univ.erase i, ∑ s ∈ S j, (dE j s : ℝ) := hDle_r
      _ ≤ ∑ j ∈ Finset.univ.erase i, ∑ _s ∈ S j, dmax :=
          Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun s hs => (hdE_bounds j s (hSE j hs)).2))
      _ = 3 * ((S 0).card : ℝ) * dmax := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, hScard]
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
          norm_num; ring
      _ ≤ 9 * (k : ℝ) * dmax := by
          have hSk_r : ((S 0).card : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hSk
          nlinarith [hdmax_pos]
  let U : Submodule ℝ (Fin 4 → ZMod n → ℝ) :=
    { carrier := {y | (∀ i v, v ∉ X i → y i v = 0) ∧
        (∀ i j : Fin 4, ∑ v ∈ X i, y i v = ∑ v ∈ X j, y j v)}
      zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ => by simp⟩
      add_mem' := fun {x y} hx hy =>
        ⟨fun i v hv => by simp [hx.1 i v hv, hy.1 i v hv],
         fun i j => by simp only [Pi.add_apply, Finset.sum_add_distrib, hx.2 i j, hy.2 i j]⟩
      smul_mem' := fun c {x} hx =>
        ⟨fun i v hv => by simp [hx.1 i v hv],
         fun i j => by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx.2 i j]⟩ }
  let AT (y : Fin 4 → ZMod n → ℝ) (p : ZMod n × ZMod n) : ℝ := ∑ i : Fin 4, y i (pi n i p)
  let MopFun (y : Fin 4 → ZMod n → ℝ) : Fin 4 → ZMod n → ℝ :=
    fun i v => if v ∈ X i then ∑ p ∈ H_edges.filter (fun p => pi n i p = v), AT y p else 0
  have hMop_mem : ∀ y, MopFun y ∈ U := by
    intro y
    refine ⟨fun i v hv => by simp [MopFun, hv], fun i j => ?_⟩
    have hpart : ∀ r : Fin 4, ∑ v ∈ X r, MopFun y r v = ∑ p ∈ H_edges, AT y p := by
      intro r
      have h1 : ∑ v ∈ X r, MopFun y r v =
          ∑ v ∈ X r, ∑ p ∈ H_edges.filter (fun p => pi n r p = v), AT y p :=
        Finset.sum_congr rfl (fun v hv => by simp [MopFun, hv])
      rw [h1]
      exact Finset.sum_fiberwise_of_maps_to (g := pi n r) (t := X r)
        (by intro p hp; exact (Finset.mem_filter.mp hp).2 r) _
    rw [hpart i, hpart j]
  let M_lin : U →ₗ[ℝ] U :=
    { toFun := fun y => ⟨MopFun y.1, hMop_mem y.1⟩
      map_add' := fun x y => by
        ext i v; simp only [MopFun, AT, Submodule.coe_add, Pi.add_apply]
        by_cases hv : v ∈ X i
        · simp only [hv, ↓reduceIte, Finset.sum_add_distrib]
        · simp [hv]
      map_smul' := fun c x => by
        ext i v; simp only [MopFun, AT, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        by_cases hv : v ∈ X i
        · simp only [hv, ↓reduceIte, ← Finset.mul_sum]
        · simp [hv] }
  have hquad_eq : ∀ y : Fin 4 → ZMod n → ℝ,
      ∑ i : Fin 4, ∑ v ∈ X i, y i v * MopFun y i v = ∑ p ∈ H_edges, (AT y p) ^ 2 := by
    intro y
    have hstep : ∀ i : Fin 4,
        ∑ v ∈ X i, y i v * MopFun y i v = ∑ p ∈ H_edges, y i (pi n i p) * AT y p := by
      intro i
      calc ∑ v ∈ X i, y i v * MopFun y i v
          = ∑ v ∈ X i, ∑ p ∈ H_edges.filter (fun p => pi n i p = v), y i (pi n i p) * AT y p := by
            apply Finset.sum_congr rfl; intro v hv
            simp only [MopFun, hv, ↓reduceIte, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro p hp
            rw [(Finset.mem_filter.mp hp).2]
        _ = ∑ p ∈ H_edges, y i (pi n i p) * AT y p :=
            Finset.sum_fiberwise_of_maps_to (g := pi n i) (t := X i)
              (by intro p hp; exact (Finset.mem_filter.mp hp).2 i) _
    simp_rw [hstep]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [← Finset.sum_mul]; unfold AT; ring
  have hcoerc_U : ∀ y ∈ U,
      (dmin / 2) * (∑ i : Fin 4, ∑ v ∈ X i, y i v ^ 2) ≤
        ∑ i : Fin 4, ∑ v ∈ X i, y i v * MopFun y i v := by
    intro y hy
    rw [hquad_eq y]
    have hHcard_eq : (H_edges.card : ℝ) = (mX : ℝ) * d0 := by
      simp only [d0]; field_simp [hmX_r.ne']
    have hdE_b : ∀ i : Fin 4, ∀ v ∈ E i,
        dbar - δE ≤ ((Finset.univ.filter fun p : ZMod n × ZMod n =>
          pi n i p = v ∧ ∀ j : Fin 4, pi n j p ∈ E j).card : ℝ) ∧
        ((Finset.univ.filter fun p : ZMod n × ZMod n =>
          pi n i p = v ∧ ∀ j : Fin 4, pi n j p ∈ E j).card : ℝ) ≤ dbar + δE := by
      intro i v hv; rw [← hdE_eq i v]; exact hdE_bounds i v hv
    exact coercivity_on_U hn E S hSE hEcard hScard hSk hδE hμc hcdev hmX_pos hdmin_pos
      hdE_b hcodegE hdX_bounds hd0_bounds hHcard_eq hcoerc y hy.2
  have hM_inj : Function.Injective M_lin := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hzero : ∑ i : Fin 4, ∑ v ∈ X i, y.1 i v * MopFun y.1 i v = 0 := by
      have hcoe : MopFun y.1 = 0 := congrArg Subtype.val hy
      simp [hcoe]
    have hle := hcoerc_U y.1 y.2
    rw [hzero] at hle
    have hsum_zero : ∑ i : Fin 4, ∑ v ∈ X i, y.1 i v ^ 2 = 0 := by
      have hnonneg : 0 ≤ ∑ i : Fin 4, ∑ v ∈ X i, y.1 i v ^ 2 :=
        Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun v _ => sq_nonneg _))
      nlinarith only [hle, hdmin_pos, hnonneg]
    ext i v
    by_cases hv : v ∈ X i
    · have hi0 : ∑ u ∈ X i, y.1 i u ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
          Finset.sum_nonneg (fun u _ => sq_nonneg _))).mp hsum_zero i (Finset.mem_univ i)
      have hv0 : y.1 i v ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => sq_nonneg _)).mp hi0 v hv
      exact sq_eq_zero_iff.mp hv0
    · exact y.2.1 i v hv
  have hM_surj : Function.Surjective M_lin := LinearMap.surjective_of_injective hM_inj
  let neg_eps : Fin 4 → ZMod n → ℝ := fun i v => if v ∈ X i then 1 - (dX i v : ℝ) / d0 else 0
  have hneg_eps_mem : neg_eps ∈ U := by
    refine ⟨fun i v hv => by simp [neg_eps, hv], fun i j => ?_⟩
    have hzero : ∀ r : Fin 4, ∑ v ∈ X r, neg_eps r v = 0 := by
      intro r
      calc ∑ v ∈ X r, neg_eps r v
          = ∑ v ∈ X r, (1 - (dX r v : ℝ) / d0) :=
            Finset.sum_congr rfl (fun v hv => by simp [neg_eps, hv])
        _ = ((X r).card : ℝ) - (∑ v ∈ X r, (dX r v : ℝ)) / d0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
        _ = (mX : ℝ) - (H_edges.card : ℝ) / d0 := by
            rw [hXcard r]; congr 2; exact_mod_cast hsum_dX r
        _ = 0 := by
            have hHpos : (0 : ℝ) < (H_edges.card : ℝ) := by
              have h1 : (H_edges.card : ℝ) = (mX : ℝ) * d0 := by simp only [d0]; field_simp [hmX_r.ne']
              rw [h1]; exact mul_pos hmX_r hd0_pos
            simp only [d0]; field_simp [hmX_r.ne', hHpos.ne']; ring
    rw [hzero i, hzero j]
  rcases hM_surj ⟨neg_eps, hneg_eps_mem⟩ with ⟨⟨y, hyU⟩, hMy⟩
  have hMy_eq : MopFun y = neg_eps := congrArg Subtype.val hMy
  set S_eps : ℝ := 3 * (4 * (mE : ℝ) * δE ^ 2 +
    4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * dmax / (mX : ℝ)) ^ 2 +
    324 * (k : ℝ) ^ 2 * dmax)
  have heps_sq_bound : ∑ i : Fin 4, ∑ v ∈ X i, neg_eps i v ^ 2 ≤ S_eps / d0 ^ 2 := by
    have hsum_eq : ∑ i : Fin 4, ∑ v ∈ X i, neg_eps i v ^ 2 =
        ∑ i : Fin 4, ∑ v ∈ X i, (1 - (dX i v : ℝ) / d0) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun v hv => by simp only [neg_eps, hv, ↓reduceIte]))
    rw [hsum_eq]
    have hdE_abs : ∀ i : Fin 4, ∀ v ∈ E i, |(dE i v : ℝ) - dbar| ≤ δE := by
      intro i v hv; rw [hdE_eq i v]; exact hdegE i v hv
    have hsum_dX_eq : ∀ i : Fin 4, ∑ v ∈ E i \ S i, dX i v = ∑ v ∈ E 0 \ S 0, dX 0 v := fun i => by
      rw [hsum_dX i, hsum_dX 0]
    have hHcard_d0 : ((∑ v ∈ E 0 \ S 0, dX 0 v : ℕ) : ℝ) / (((E 0).card - (S 0).card : ℕ) : ℝ) = d0 := by
      rw [hsum_dX 0]
    exact eps_sq_bound_aux E S hSE hEcard hScard hδE hmX_pos hd0_pos hd0_bounds.2 dE dX
      hdX_le_dE hdE_abs hd_del_le hsum_dX_eq hHcard_d0 hsum_del
  have hy_norm2 : Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y i v ^ 2) ≤
      (2 / dmin) * (Real.sqrt S_eps / d0) := by
    set ny := Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, y i v ^ 2)
    set neps := Real.sqrt (∑ i : Fin 4, ∑ v ∈ X i, neg_eps i v ^ 2)
    have hny_sq : ny ^ 2 = ∑ i : Fin 4, ∑ v ∈ X i, y i v ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun v _ => sq_nonneg _)))
    have hcs_y_eps : ∑ i : Fin 4, ∑ v ∈ X i, y i v * neg_eps i v ≤ ny * neps := by
      have hpart : ∀ i : Fin 4, ∑ v ∈ X i, y i v * neg_eps i v ≤
          Real.sqrt (∑ v ∈ X i, y i v ^ 2) * Real.sqrt (∑ v ∈ X i, neg_eps i v ^ 2) :=
        fun i => Real.sum_mul_le_sqrt_mul_sqrt (X i) (y i) (neg_eps i)
      calc ∑ i : Fin 4, ∑ v ∈ X i, y i v * neg_eps i v
          ≤ ∑ i : Fin 4, Real.sqrt (∑ v ∈ X i, y i v ^ 2) *
              Real.sqrt (∑ v ∈ X i, neg_eps i v ^ 2) :=
            Finset.sum_le_sum (fun i _ => hpart i)
        _ ≤ Real.sqrt (∑ i : Fin 4, Real.sqrt (∑ v ∈ X i, y i v ^ 2) ^ 2) *
            Real.sqrt (∑ i : Fin 4, Real.sqrt (∑ v ∈ X i, neg_eps i v ^ 2) ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ = ny * neps := by
            congr 2
            · apply Finset.sum_congr rfl; intro i _
              exact Real.sq_sqrt (Finset.sum_nonneg (fun v _ => sq_nonneg _))
            · apply Finset.sum_congr rfl; intro i _
              exact Real.sq_sqrt (Finset.sum_nonneg (fun v _ => sq_nonneg _))
    have hco := hcoerc_U y hyU
    rw [hMy_eq, ← hny_sq] at hco
    have hneps_le : neps ≤ Real.sqrt S_eps / d0 := by
      calc neps ≤ Real.sqrt (S_eps / d0 ^ 2) := Real.sqrt_le_sqrt heps_sq_bound
        _ = Real.sqrt S_eps / Real.sqrt (d0 ^ 2) := Real.sqrt_div (by positivity) _
        _ = Real.sqrt S_eps / d0 := by rw [Real.sqrt_sq hd0_pos.le]
    have hny_le_neps : ny ≤ (2 / dmin) * neps := by
      by_cases hny0 : ny = 0
      · rw [hny0]; positivity
      · have hny_pos : 0 < ny := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hny0)
        have h1 : (dmin / 2) * ny ≤ neps := by nlinarith only [hco, hcs_y_eps, hny_pos]
        have h2 : ny ≤ neps / (dmin / 2) := (le_div_iff₀' (by positivity)).mpr h1
        have h3 : neps / (dmin / 2) = (2 / dmin) * neps := by field_simp [hdmin_pos.ne']
        linarith only [h2, h3]
    exact le_trans hny_le_neps (mul_le_mul_of_nonneg_left hneps_le (by positivity))
  have hy_pt : ∀ i : Fin 4, ∀ v ∈ X i, |y i v| ≤ 1 / (8 * d0) := by
    intro i v hv
    have hMy_pt : ∀ r : Fin 4, ∀ u ∈ X r,
        ∑ p ∈ (Finset.univ.filter fun p : ZMod n × ZMod n => ∀ j : Fin 4, pi n j p ∈ X j).filter
          (fun p => pi n r p = u), (∑ j : Fin 4, y j (pi n j p)) =
        1 - (((Finset.univ.filter fun p : ZMod n × ZMod n => ∀ j : Fin 4, pi n j p ∈ X j).filter
          fun p => pi n r p = u).card : ℝ) / d0 := by
      intro r u hu
      have h1 : MopFun y r u = neg_eps r u := congrFun (congrFun hMy_eq r) u
      simpa only [MopFun, neg_eps, hu, ↓reduceIte, AT] using h1
    exact pt_bound_of_l2 hn X hδE hdmin_pos hd0_bounds hdX_bounds y hMy_pt hy_norm2 hy_small i v hv
  refine ⟨fun p => if p ∈ H_edges then 1 / d0 + AT y p else 0, ?_, ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ H_edges
    · simp only [hp, ↓reduceIte]
      have hpX := (Finset.mem_filter.mp hp).2
      have hAT_abs : |AT y p| ≤ 1 / (2 * d0) := by
        unfold AT
        calc |∑ i : Fin 4, y i (pi n i p)|
            ≤ ∑ i : Fin 4, |y i (pi n i p)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin 4, (1 / (8 * d0)) := Finset.sum_le_sum (fun i _ => hy_pt i (pi n i p) (hpX i))
          _ = 1 / (2 * d0) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring
      have hAT_bounds := abs_le.mp hAT_abs
      constructor
      · have hpos2 : 0 ≤ 1 / (2 * d0) := by positivity
        have heq1 : 1 / d0 - 1 / (2 * d0) = 1 / (2 * d0) := by ring
        linarith only [hAT_bounds.1, hpos2, heq1]
      · have h32 : 3 / (2 * d0) ≤ 3 / (2 * dmin) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hd0_bounds.1])
        have heq2 : 1 / d0 + 1 / (2 * d0) = 3 / (2 * d0) := by ring
        linarith only [hAT_bounds.2, h32, hwmax, heq2]
    · simp only [hp, ↓reduceIte]
      exact ⟨le_rfl, le_trans (by positivity) hwmax⟩
  · intro p hp
    have hnot : p ∉ H_edges := by
      simp only [H_edges, Finset.mem_filter, Finset.mem_univ, true_and]; exact hp
    simp [hnot]
  · intro i v hv
    have hfilt : ∑ p ∈ Finset.univ.filter (fun p => pi n i p = v),
          (if p ∈ H_edges then 1 / d0 + AT y p else 0) =
        ∑ p ∈ H_edges.filter (fun p => pi n i p = v), (1 / d0 + AT y p) := by
      rw [← Finset.sum_filter]
      congr 1; ext p; simp [and_comm]
    rw [hfilt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hMop_v : ∑ p ∈ H_edges.filter (fun p => pi n i p = v), AT y p = 1 - (dX i v : ℝ) / d0 := by
      have h1 : MopFun y i v = neg_eps i v := congrFun (congrFun hMy_eq i) v
      simpa only [MopFun, neg_eps, hv, ↓reduceIte] using h1
    rw [hMop_v]
    change (dX i v : ℝ) * (1 / d0) + (1 - (dX i v : ℝ) / d0) = 1
    ring

/- === Section 4: Probabilistic Existence of Quasirandom Outer Reserve === -/

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {F : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion F, f x ≤ ∑ a ∈ s, ∑ x ∈ F a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (sum_union_le_of_nonneg hf) (add_le_add le_rfl ih)

private lemma card_abs_sub_le_of_sdiff {α : Type*} [DecidableEq α]
    {S T : Finset α} {K : ℕ} (h1 : (S \ T).card ≤ K) (h2 : (T \ S).card ≤ K) :
    |(S.card : ℝ) - (T.card : ℝ)| ≤ (K : ℝ) := by
  have hST : S.card ≤ T.card + K := by
    have hsub : S ⊆ T ∪ (S \ T) := by
      intro x hx
      by_cases hxt : x ∈ T
      · exact Finset.mem_union_left _ hxt
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxt⟩)
    calc S.card ≤ (T ∪ (S \ T)).card := Finset.card_le_card hsub
      _ ≤ T.card + (S \ T).card := Finset.card_union_le _ _
      _ ≤ T.card + K := Nat.add_le_add_left h1 _
  have hTS : T.card ≤ S.card + K := by
    have hsub : T ⊆ S ∪ (T \ S) := by
      intro x hx
      by_cases hxs : x ∈ S
      · exact Finset.mem_union_left _ hxs
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxs⟩)
    calc T.card ≤ (S ∪ (T \ S)).card := Finset.card_le_card hsub
      _ ≤ S.card + (T \ S).card := Finset.card_union_le _ _
      _ ≤ S.card + K := Nat.add_le_add_left h2 _
  have h1r : (S.card : ℝ) ≤ (T.card : ℝ) + (K : ℝ) := by exact_mod_cast hST
  have h2r : (T.card : ℝ) ≤ (S.card : ℝ) + (K : ℝ) := by exact_mod_cast hTS
  rw [abs_le]
  exact ⟨by linarith only [h2r], by linarith only [h1r]⟩

private lemma adjust_finset_card {n : ℕ} [NeZero n]
    (B A0 : Finset (ZMod n)) {t mE : ℕ} {δ : ℝ}
    (hdisj : Disjoint A0 B) (hB : B.card = t) (hmE : mE ≤ n - t)
    (hdev : |(A0.card : ℝ) - (mE : ℝ)| ≤ δ) :
    ∃ A : Finset (ZMod n),
      Disjoint A B ∧ A.card = mE ∧ (((A \ A0) ∪ (A0 \ A)).card : ℝ) ≤ δ := by
  by_cases hle : A0.card ≤ mE
  · let R : Finset (ZMod n) := (Finset.univ \ B) \ A0
    have hA0sub : A0 ⊆ Finset.univ \ B := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hx⟩
    have hRcard : R.card = (n - t) - A0.card := by
      rw [Finset.card_sdiff_of_subset hA0sub, Finset.card_sdiff_of_subset (Finset.subset_univ B),
        Finset.card_univ, ZMod.card, hB]
    have hd_le : mE - A0.card ≤ R.card := by omega
    rcases Finset.exists_subset_card_eq hd_le with ⟨C, hCR, hCcard⟩
    have hCdisjA0 : Disjoint C A0 := by
      rw [Finset.disjoint_left]
      intro x hxC hxA0
      exact (Finset.mem_sdiff.mp (hCR hxC)).2 hxA0
    have hCdisjB : Disjoint C B := by
      rw [Finset.disjoint_left]
      intro x hxC hxB
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hCR hxC)).1).2 hxB
    refine ⟨A0 ∪ C, Finset.disjoint_union_left.mpr ⟨hdisj, hCdisjB⟩, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hCdisjA0.symm, hCcard]; omega
    · have h1 : (A0 ∪ C) \ A0 = C := Finset.union_sdiff_cancel_left hCdisjA0.symm
      have h2 : A0 \ (A0 ∪ C) = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left
      rw [h1, h2, Finset.union_empty, hCcard]
      have hcast : ((mE - A0.card : ℕ) : ℝ) = (mE : ℝ) - (A0.card : ℝ) := Nat.cast_sub hle
      rw [hcast]
      have habs := abs_le.mp hdev
      linarith only [habs.1]
  · push Not at hle
    rcases Finset.exists_subset_card_eq (Nat.le_of_lt hle) with ⟨A, hAA0, hAcard⟩
    refine ⟨A, Finset.disjoint_of_subset_left hAA0 hdisj, hAcard, ?_⟩
    have h1 : A \ A0 = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hAA0
    rw [h1, Finset.empty_union, Finset.card_sdiff_of_subset hAA0, hAcard]
    have hcast : ((A0.card - mE : ℕ) : ℝ) = (A0.card : ℝ) - (mE : ℝ) := Nat.cast_sub (Nat.le_of_lt hle)
    rw [hcast]
    have habs := abs_le.mp hdev
    linarith only [habs.2]

private lemma deg_perturbation_bound {n : ℕ} [NeZero n] (hn : Odd n)
    (diff : Fin 4 → Finset (ZMod n))
    (P1 P2 : Fin 4 → ZMod n → Prop) [∀ j, DecidablePred (P1 j)] [∀ j, DecidablePred (P2 j)]
    (hagree : ∀ j : Fin 4, ∀ w : ZMod n, w ∉ diff j → (P1 j w ↔ P2 j w))
    (i : Fin 4) (v : ZMod n) :
    |((Finset.univ.filter fun q : ZMod n × ZMod n =>
        pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → P1 j (pi n j q)).card : ℝ) -
     ((Finset.univ.filter fun q : ZMod n × ZMod n =>
        pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → P2 j (pi n j q)).card : ℝ)| ≤
      ∑ j ∈ Finset.univ.erase i, ((diff j).card : ℝ) := by
  let S1 := Finset.univ.filter fun q : ZMod n × ZMod n =>
    pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → P1 j (pi n j q)
  let S2 := Finset.univ.filter fun q : ZMod n × ZMod n =>
    pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → P2 j (pi n j q)
  have hbad : ∀ (Q1 Q2 : Fin 4 → ZMod n → Prop)
      [∀ j, DecidablePred (Q1 j)] [∀ j, DecidablePred (Q2 j)],
      (∀ j w, w ∉ diff j → (Q1 j w ↔ Q2 j w)) →
      ((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → Q1 j (pi n j q)) \
       (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → Q2 j (pi n j q))).card ≤
        ∑ j ∈ Finset.univ.erase i, (diff j).card := by
    intro Q1 Q2 _ _ hQ
    have hsub :
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → Q1 j (pi n j q)) \
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → Q2 j (pi n j q)) ⊆
        (Finset.univ.erase i).biUnion fun j =>
          Finset.univ.filter fun q : ZMod n × ZMod n => pi n i q = v ∧ pi n j q ∈ diff j := by
      intro q hq
      rcases Finset.mem_sdiff.mp hq with ⟨hq1, hq2⟩
      rcases (Finset.mem_filter.mp hq1).2 with ⟨hqi, hQ1⟩
      have hnotQ2 : ¬ ∀ j : Fin 4, j ≠ i → Q2 j (pi n j q) := fun h =>
        hq2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqi, h⟩)
      push Not at hnotQ2
      rcases hnotQ2 with ⟨j, hji, hnj⟩
      have hjdiff : pi n j q ∈ diff j := by
        by_contra hnd
        exact hnj ((hQ j (pi n j q) hnd).mp (hQ1 j hji))
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqi, hjdiff⟩⟩
    calc _ ≤ ((Finset.univ.erase i).biUnion fun j =>
            Finset.univ.filter fun q : ZMod n × ZMod n => pi n i q = v ∧ pi n j q ∈ diff j).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.univ.erase i,
            (Finset.univ.filter fun q : ZMod n × ZMod n => pi n i q = v ∧ pi n j q ∈ diff j).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.univ.erase i, (diff j).card := by
          apply Finset.sum_le_sum; intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          refine Finset.card_le_card_of_injOn (pi n j)
            (fun q hq => (Finset.mem_filter.mp hq).2.2) ?_
          intro q1 hq1 q2 hq2 hEq
          exact eq_of_pi_eq hn hji.symm
            ((Finset.mem_filter.mp hq1).2.1.trans (Finset.mem_filter.mp hq2).2.1.symm) hEq
  have h1 := hbad P1 P2 hagree
  have h2 := hbad P2 P1 (fun j w hw => (hagree j w hw).symm)
  have hcast : ((∑ j ∈ Finset.univ.erase i, (diff j).card : ℕ) : ℝ) =
      ∑ j ∈ Finset.univ.erase i, ((diff j).card : ℝ) := by push_cast; rfl
  rw [← hcast]
  exact card_abs_sub_le_of_sdiff h1 h2

private lemma codeg_perturbation_bound {n : ℕ} [NeZero n] (hn : Odd n)
    (E E0 diff : Fin 4 → Finset (ZMod n))
    (hagree : ∀ r : Fin 4, ∀ w : ZMod n, w ∉ diff r → (w ∈ E r ↔ w ∈ E0 r))
    (i j : Fin 4) (hij : i ≠ j) (u u' : ZMod n) :
    let R := (Finset.univ.erase i).erase j
    |((Finset.univ.filter fun x : ZMod n =>
        x ∈ E j ∧ ∀ r ∈ R,
          pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E r ∧
          pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E r).card : ℝ) -
     ((Finset.univ.filter fun x : ZMod n =>
        x ∈ E0 j ∧ ∀ r ∈ R,
          pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E0 r ∧
          pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E0 r).card : ℝ)| ≤
      ((diff j).card : ℝ) + ∑ r ∈ R, (2 * ((diff r).card : ℝ)) := by
  intro R
  let K : ℕ := (diff j).card + ∑ r ∈ R, (2 * (diff r).card)
  have hbad : ∀ (F1 F2 : Fin 4 → Finset (ZMod n)),
      (∀ r w, w ∉ diff r → (w ∈ F1 r ↔ w ∈ F2 r)) →
      ((Finset.univ.filter fun x : ZMod n =>
          x ∈ F1 j ∧ ∀ r ∈ R,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ F1 r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ F1 r) \
       (Finset.univ.filter fun x : ZMod n =>
          x ∈ F2 j ∧ ∀ r ∈ R,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ F2 r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ F2 r)).card ≤ K := by
    intro F1 F2 hF
    let A1 := diff j
    let A2 := R.biUnion fun r =>
      (Finset.univ.filter fun x : ZMod n => pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ diff r) ∪
      (Finset.univ.filter fun x : ZMod n => pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ diff r)
    have hsub :
        (Finset.univ.filter fun x : ZMod n =>
          x ∈ F1 j ∧ ∀ r ∈ R,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ F1 r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ F1 r) \
        (Finset.univ.filter fun x : ZMod n =>
          x ∈ F2 j ∧ ∀ r ∈ R,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ F2 r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ F2 r) ⊆ A1 ∪ A2 := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
      rcases (Finset.mem_filter.mp hx1).2 with ⟨hxj, hxr⟩
      by_cases hxd : x ∈ diff j
      · exact Finset.mem_union_left _ hxd
      · refine Finset.mem_union_right _ ?_
        have hxj2 : x ∈ F2 j := (hF j x hxd).mp hxj
        have hnot : ¬ ∀ r ∈ R,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ F2 r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ F2 r := fun h =>
          hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj2, h⟩)
        push Not at hnot
        rcases hnot with ⟨r, hr, hfail⟩
        refine Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩
        by_cases h1d : pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ diff r
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1d⟩)
        · refine Finset.mem_union_right _ ?_
          have h1ok : pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ F2 r :=
            (hF r _ h1d).mp (hxr r hr).1
          have h2no : pi n r ((pairEquiv hn i j hij).symm (u', x)) ∉ F2 r := hfail h1ok
          have h2d : pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ diff r := by
            by_contra hnd
            exact h2no ((hF r _ hnd).mp (hxr r hr).2)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2d⟩
    have hA2le : A2.card ≤ ∑ r ∈ R, (2 * (diff r).card) := by
      calc A2.card
          ≤ ∑ r ∈ R,
              ((Finset.univ.filter fun x : ZMod n => pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ diff r) ∪
               (Finset.univ.filter fun x : ZMod n => pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ diff r)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ r ∈ R, (2 * (diff r).card) := by
            apply Finset.sum_le_sum; intro r hr
            have hir : i ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1.symm
            have hle_u : ∀ w : ZMod n,
                (Finset.univ.filter fun x : ZMod n =>
                  pi n r ((pairEquiv hn i j hij).symm (w, x)) ∈ diff r).card ≤ (diff r).card := by
              intro w
              refine Finset.card_le_card_of_injOn (projEquiv hn i j r hij hir w)
                (fun x hx => (Finset.mem_filter.mp hx).2) ?_
              intro x1 _ x2 _ hEq
              exact (projEquiv hn i j r hij hir w).injective hEq
            have hu1 := hle_u u
            have hu2 := hle_u u'
            calc _ ≤ (Finset.univ.filter fun x : ZMod n =>
                    pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ diff r).card +
                  (Finset.univ.filter fun x : ZMod n =>
                    pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ diff r).card :=
                  Finset.card_union_le _ _
              _ ≤ (diff r).card + (diff r).card := add_le_add hu1 hu2
              _ = 2 * (diff r).card := by ring
    calc _ ≤ (A1 ∪ A2).card := Finset.card_le_card hsub
      _ ≤ A1.card + A2.card := Finset.card_union_le _ _
      _ ≤ K := add_le_add le_rfl hA2le
  have h1 := hbad E E0 hagree
  have h2 := hbad E0 E (fun r w hw => (hagree r w hw).symm)
  have hcast : (K : ℝ) = ((diff j).card : ℝ) + ∑ r ∈ R, (2 * ((diff r).card : ℝ)) := by
    simp only [K]; push_cast; rfl
  rw [← hcast]
  exact card_abs_sub_le_of_sdiff h1 h2

private lemma card_fiber_pi {n : ℕ} [NeZero n] (hn : Odd n) (i : Fin 4) (v : ZMod n) :
    (Finset.univ.filter fun q : ZMod n × ZMod n => pi n i q = v).card = n := by
  have hij : i ≠ i + 1 := by fin_cases i <;> decide
  have hcard : (Finset.univ.filter fun q : ZMod n × ZMod n => pi n i q = v).card =
      (Finset.univ : Finset (ZMod n)).card := by
    refine Finset.card_bij (fun q _ => pi n (i + 1) q) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro q1 hq1 q2 hq2 hEq
      exact eq_of_pi_eq hn hij
        ((Finset.mem_filter.mp hq1).2.trans (Finset.mem_filter.mp hq2).2.symm) hEq
    · intro x _
      exact ⟨(pairEquiv hn i (i + 1) hij).symm (v, x),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, pi_pairEquiv_symm_fst hn i (i + 1) hij v x⟩,
        pi_pairEquiv_symm_snd hn i (i + 1) hij v x⟩
  rw [hcard, Finset.card_univ, ZMod.card]

private lemma prob_bad_size {n : ℕ} [NeZero n]
    (B : Fin 4 → Finset (ZMod n)) {t mE : ℕ} {L : ℝ}
    (hBcard : ∀ i : Fin 4, (B i).card = t)
    (ht_lt : t < n) (hmE_le : mE ≤ n - t)
    (hL_pos : 0 < L) (hL_le : L ≤ 2 * Real.sqrt (n : ℝ)) (i : Fin 4) :
    let p : ℝ := (mE : ℝ) / ((n - t : ℕ) : ℝ)
    let prob : Fin 4 × ZMod n → ℝ := fun _ => p
    let E0 (ω : (Fin 4 × ZMod n) → Bool) (r : Fin 4) : Finset (ZMod n) :=
      (Finset.univ \ B r).filter fun v => ω (r, v)
    ∑ ω ∈ Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
        Real.sqrt (n : ℝ) * L ≤ |((E0 ω i).card : ℝ) - (mE : ℝ)|),
      prodWeight prob ω ≤ 2 * Real.exp (-(L ^ 2) / 4) := by
  intro p prob E0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht_lt)
  have hp : ∀ x : Fin 4 × ZMod n, 0 ≤ prob x ∧ prob x ≤ 1 := fun _ =>
    ⟨div_nonneg (Nat.cast_nonneg _) hnt_pos.le,
     (div_le_one hnt_pos).mpr (by exact_mod_cast hmE_le)⟩
  let s : Finset (ZMod n) := Finset.univ \ B i
  let S (v : ZMod n) : Finset (Fin 4 × ZMod n) := {(i, v)}
  let g (v : ZMod n) (ω : (Fin 4 × ZMod n) → Bool) : ℝ := if ω (i, v) then 1 else 0
  have hcard_s : s.card = n - t := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, hBcard i]
  have hμ : ∀ v : ZMod n, ∑ ω, prodWeight prob ω * g v ω = p := by
    intro v
    have h1 : ∀ ω, g v ω = if ∀ y ∈ ({(i, v)} : Finset (Fin 4 × ZMod n)), ω y = true then 1 else 0 := by
      intro ω; simp [g]
    simp_rw [h1]
    rw [sum_prodWeight_indicator_tuple prob {(i, v)} (fun _ => true)]
    simp [prob]
  have hsum_eq : ∀ ω : (Fin 4 × ZMod n) → Bool,
      ∑ v ∈ s, (g v ω - ∑ ω', prodWeight prob ω' * g v ω') = ((E0 ω i).card : ℝ) - (mE : ℝ) := by
    intro ω
    simp_rw [hμ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_s]
    have h1 : ∑ v ∈ s, g v ω = ((E0 ω i).card : ℝ) := by
      simp [g, E0, s, Finset.sum_boole]
    have h2 : ((n - t : ℕ) : ℝ) * p = (mE : ℝ) := by
      simp only [p]; field_simp [hnt_pos.ne']
    rw [h1, h2]
  have hscard_le : (s.card : ℝ) ≤ (n : ℝ) := by
    rw [hcard_s]; exact_mod_cast Nat.sub_le n t
  have hlam0 : 0 < Real.sqrt (n : ℝ) * L := mul_pos (Real.sqrt_pos.mpr hn_pos) hL_pos
  have hlamM : Real.sqrt (n : ℝ) * L ≤ 2 * (n : ℝ) := by
    calc Real.sqrt (n : ℝ) * L
        ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hL_le (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = 2 * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  have hhoef := hoeffding_two_sided hp s S g
    (fun a _ b _ hab => Finset.disjoint_singleton.mpr (fun h => hab (congrArg Prod.snd h)))
    (fun a _ ω1 ω2 h => by simp [g, h (i, a) (Finset.mem_singleton_self _)])
    (fun a _ ω => by unfold g; split_ifs <;> simp)
    hn_pos hscard_le hlam0 hlamM
  simp_rw [hsum_eq] at hhoef
  have hexp_eq : -((Real.sqrt (n : ℝ) * L) ^ 2) / (4 * (n : ℝ)) = -(L ^ 2) / 4 := by
    rw [mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
  rw [hexp_eq] at hhoef
  exact hhoef

private lemma prob_bad_deg {n : ℕ} [NeZero n] (hn : Odd n)
    (B : Fin 4 → Finset (ZMod n)) {t mE : ℕ} {L : ℝ}
    (hBcard : ∀ i : Fin 4, (B i).card = t)
    (ht_lt : t < n) (hmE_le : mE ≤ n - t)
    (hL_pos : 0 < L) (hL_le : L ≤ 2 * Real.sqrt (n : ℝ))
    (target : Bool) (i : Fin 4) (v : ZMod n) :
    let p : ℝ := (mE : ℝ) / ((n - t : ℕ) : ℝ)
    let prob : Fin 4 × ZMod n → ℝ := fun _ => p
    let qval : ℝ := if target then p else 1 - p
    let cnt (ω : (Fin 4 × ZMod n) → Bool) : ℕ :=
      (Finset.univ.filter fun q : ZMod n × ZMod n =>
        pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ B j ∧ ω (j, pi n j q) = target).card
    ∑ ω ∈ Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
        3 * (t : ℝ) + Real.sqrt (n : ℝ) * L ≤ |(cnt ω : ℝ) - (n : ℝ) * qval ^ 3|),
      prodWeight prob ω ≤ 2 * Real.exp (-(L ^ 2) / 4) := by
  intro p prob qval cnt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht_lt)
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hnt_pos.le
  have hp1 : p ≤ 1 := (div_le_one hnt_pos).mpr (by exact_mod_cast hmE_le)
  have hp : ∀ x : Fin 4 × ZMod n, 0 ≤ prob x ∧ prob x ≤ 1 := fun _ => ⟨hp0, hp1⟩
  have hq0 : 0 ≤ qval := by unfold qval; cases target <;> simp <;> linarith only [hp0, hp1]
  have hq1 : qval ≤ 1 := by unfold qval; cases target <;> simp <;> linarith only [hp0, hp1]
  let P_iv : Finset (ZMod n × ZMod n) := Finset.univ.filter fun q => pi n i q = v
  have hPcard : P_iv.card = n := card_fiber_pi hn i v
  let S (q : ZMod n × ZMod n) : Finset (Fin 4 × ZMod n) :=
    (Finset.univ.erase i).image fun j => (j, pi n j q)
  have hScard : ∀ q, (S q).card = 3 := by
    intro q
    rw [Finset.card_image_of_injective _ (fun j1 j2 h => congrArg Prod.fst h),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hSdisj : ∀ q1 ∈ P_iv, ∀ q2 ∈ P_iv, q1 ≠ q2 → Disjoint (S q1) (S q2) := by
    intro q1 hq1 q2 hq2 hne
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨j1, hj1, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨j2, hj2, hEq⟩
    have hj : j2 = j1 := congrArg Prod.fst hEq
    subst hj
    have hvj : pi n j2 q2 = pi n j2 q1 := congrArg Prod.snd hEq
    have hji : j2 ≠ i := (Finset.mem_erase.mp hj2).1
    exact hne (eq_of_pi_eq hn hji.symm
      ((Finset.mem_filter.mp hq1).2.trans (Finset.mem_filter.mp hq2).2.symm) hvj.symm)
  let good (q : ZMod n × ZMod n) : Prop := ∀ j : Fin 4, j ≠ i → pi n j q ∉ B j
  let g (q : ZMod n × ZMod n) (ω : (Fin 4 × ZMod n) → Bool) : ℝ :=
    if ∀ j : Fin 4, j ≠ i → pi n j q ∉ B j ∧ ω (j, pi n j q) = target then 1 else 0
  have hdep : ∀ q ∈ P_iv, ∀ ω1 ω2, (∀ y ∈ S q, ω1 y = ω2 y) → g q ω1 = g q ω2 := by
    intro q _ ω1 ω2 hω
    unfold g
    congr 1; apply propext
    constructor <;> intro h j hji <;>
      have hy : (j, pi n j q) ∈ S q := Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, rfl⟩
    · exact ⟨(h j hji).1, (hω _ hy).symm.trans (h j hji).2⟩
    · exact ⟨(h j hji).1, (hω _ hy).trans (h j hji).2⟩
  let μ (q : ZMod n × ZMod n) : ℝ := ∑ ω, prodWeight prob ω * g q ω
  have hμ_val : ∀ q, μ q = if good q then qval ^ 3 else 0 := by
    intro q
    by_cases hg : good q
    · rw [if_pos hg]
      have h1 : ∀ ω, g q ω = if ∀ y ∈ S q, ω y = target then 1 else 0 := by
        intro ω; unfold g; congr 1; apply propext
        constructor
        · intro h y hy
          rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
          exact (h j (Finset.mem_erase.mp hj).1).2
        · intro h j hji
          exact ⟨hg j hji, h (j, pi n j q) (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, rfl⟩)⟩
      change ∑ ω, prodWeight prob ω * g q ω = qval ^ 3
      simp_rw [h1]
      rw [sum_prodWeight_indicator_tuple prob (S q) (fun _ => target)]
      have hprod : ∏ _y ∈ S q, (if target then p else 1 - p) = qval ^ 3 := by
        rw [Finset.prod_const, hScard q]
      simpa only [prob] using hprod
    · rw [if_neg hg]
      have h0 : ∀ ω, g q ω = 0 := by
        intro ω; unfold g; rw [if_neg]; intro h; exact hg (fun j hji => (h j hji).1)
      change ∑ ω, prodWeight prob ω * g q ω = 0
      simp [h0]
  have hbad_B : (P_iv \ P_iv.filter good).card ≤ 3 * t := by
    have hsub : P_iv \ P_iv.filter good ⊆
        (Finset.univ.erase i).biUnion fun j => P_iv.filter fun q => pi n j q ∈ B j := by
      intro q hq
      rcases Finset.mem_sdiff.mp hq with ⟨hqP, hqnot⟩
      have hng : ¬ good q := fun hg => hqnot (Finset.mem_filter.mpr ⟨hqP, hg⟩)
      unfold good at hng; push Not at hng
      rcases hng with ⟨j, hji, hjB⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
        Finset.mem_filter.mpr ⟨hqP, hjB⟩⟩
    calc (P_iv \ P_iv.filter good).card
        ≤ ((Finset.univ.erase i).biUnion fun j => P_iv.filter fun q => pi n j q ∈ B j).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.univ.erase i, (P_iv.filter fun q => pi n j q ∈ B j).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.univ.erase i, (B j).card := by
          apply Finset.sum_le_sum; intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          refine Finset.card_le_card_of_injOn (pi n j)
            (fun q hq => (Finset.mem_filter.mp hq).2) ?_
          intro q1 hq1 q2 hq2 hEq
          exact eq_of_pi_eq hn hji.symm
            ((Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).2.trans
              (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2.symm) hEq
      _ = 3 * t := by
          simp_rw [hBcard, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]; norm_num
  have hμ_close : |(∑ q ∈ P_iv, μ q) - (n : ℝ) * qval ^ 3| ≤ 3 * (t : ℝ) := by
    have hsum_μ : ∑ q ∈ P_iv, μ q = ((P_iv.filter good).card : ℝ) * qval ^ 3 := by
      simp_rw [hμ_val, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_μ]
    have hcard_sub : (P_iv.filter good).card + (P_iv \ P_iv.filter good).card = n := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hPcard]
      have : (P_iv.filter good).card ≤ n :=
        le_trans (Finset.card_filter_le _ _) (le_of_eq hPcard)
      omega
    have hdiff_eq : ((P_iv.filter good).card : ℝ) * qval ^ 3 - (n : ℝ) * qval ^ 3 =
        -(((P_iv \ P_iv.filter good).card : ℝ) * qval ^ 3) := by
      have hcast : ((P_iv.filter good).card : ℝ) + ((P_iv \ P_iv.filter good).card : ℝ) = (n : ℝ) := by
        exact_mod_cast hcard_sub
      rw [← hcast]; ring
    rw [hdiff_eq, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 3))]
    have hq3 : qval ^ 3 ≤ 1 := by
      calc qval ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hq0 hq1 3
        _ = 1 := one_pow 3
    have htr : ((P_iv \ P_iv.filter good).card : ℝ) ≤ 3 * (t : ℝ) := by exact_mod_cast hbad_B
    calc ((P_iv \ P_iv.filter good).card : ℝ) * qval ^ 3
        ≤ ((P_iv \ P_iv.filter good).card : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hq3 (Nat.cast_nonneg _)
      _ ≤ 3 * (t : ℝ) := by linarith only [htr]
  have hcnt_eq : ∀ ω, ∑ q ∈ P_iv, g q ω = (cnt ω : ℝ) := by
    intro ω
    simp only [g, cnt, P_iv, Finset.sum_boole]
    congr 2; ext q; simp
  have hlam0 : 0 < Real.sqrt (n : ℝ) * L := mul_pos (Real.sqrt_pos.mpr hn_pos) hL_pos
  have hlamM : Real.sqrt (n : ℝ) * L ≤ 2 * (n : ℝ) := by
    calc Real.sqrt (n : ℝ) * L
        ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hL_le (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = 2 * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  have hhoef := hoeffding_two_sided hp P_iv S g hSdisj hdep
    (fun q _ ω => by unfold g; split_ifs <;> simp)
    hn_pos (by rw [hPcard]) hlam0 hlamM
  have hexp_eq : -((Real.sqrt (n : ℝ) * L) ^ 2) / (4 * (n : ℝ)) = -(L ^ 2) / 4 := by
    rw [mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
  rw [hexp_eq] at hhoef
  have hsub : Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
        3 * (t : ℝ) + Real.sqrt (n : ℝ) * L ≤ |(cnt ω : ℝ) - (n : ℝ) * qval ^ 3|) ⊆
      Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
        Real.sqrt (n : ℝ) * L ≤ |∑ q ∈ P_iv, (g q ω - μ q)|) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    rw [Finset.sum_sub_distrib, hcnt_eq ω]
    have htri : |(cnt ω : ℝ) - (n : ℝ) * qval ^ 3| ≤
        |(cnt ω : ℝ) - ∑ q ∈ P_iv, μ q| + |(∑ q ∈ P_iv, μ q) - (n : ℝ) * qval ^ 3| := by
      have := abs_add_le ((cnt ω : ℝ) - ∑ q ∈ P_iv, μ q) ((∑ q ∈ P_iv, μ q) - (n : ℝ) * qval ^ 3)
      simpa only [sub_add_sub_cancel] using this
    linarith only [hω, htri, hμ_close]
  exact le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => prodWeight_nonneg hp ω)) hhoef

private lemma prob_bad_codeg {n : ℕ} [NeZero n] (hn : Odd n)
    (B : Fin 4 → Finset (ZMod n)) {t mE : ℕ} {L : ℝ}
    (hBcard : ∀ i : Fin 4, (B i).card = t)
    (ht_lt : t < n) (hmE_le : mE ≤ n - t)
    (hL_pos : 0 < L) (hL_le : L ≤ 2 * Real.sqrt (n : ℝ))
    (i j : Fin 4) (hij : i ≠ j) (u u' : ZMod n) (hu : u ≠ u') :
    let p : ℝ := (mE : ℝ) / ((n - t : ℕ) : ℝ)
    let prob : Fin 4 × ZMod n → ℝ := fun _ => p
    let R := (Finset.univ.erase i).erase j
    let E0 (ω : (Fin 4 × ZMod n) → Bool) (r : Fin 4) : Finset (ZMod n) :=
      (Finset.univ \ B r).filter fun v => ω (r, v)
    let cnt (ω : (Fin 4 × ZMod n) → Bool) : ℕ :=
      (Finset.univ.filter fun x : ZMod n =>
        x ∈ E0 ω j ∧ ∀ r ∈ R,
          pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E0 ω r ∧
          pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E0 ω r).card
    ∑ ω ∈ Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
        5 * (t : ℝ) + 5 * Real.sqrt (n : ℝ) * L ≤ |(cnt ω : ℝ) - (n : ℝ) * p ^ 5|),
      prodWeight prob ω ≤ 10 * Real.exp (-(L ^ 2) / 4) := by
  intro p prob R E0 cnt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht_lt)
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hnt_pos.le
  have hp1 : p ≤ 1 := (div_le_one hnt_pos).mpr (by exact_mod_cast hmE_le)
  have hp : ∀ x : Fin 4 × ZMod n, 0 ≤ prob x ∧ prob x ≤ 1 := fun _ => ⟨hp0, hp1⟩
  have hRcard : R.card = 2 := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  let q1 (x : ZMod n) := (pairEquiv hn i j hij).symm (u, x)
  let q2 (x : ZMod n) := (pairEquiv hn i j hij).symm (u', x)
  let S (x : ZMod n) : Finset (Fin 4 × ZMod n) :=
    insert (j, x) (R.biUnion fun r => {(r, pi n r (q1 x)), (r, pi n r (q2 x))})
  have hScard : ∀ x : ZMod n, (S x).card = 5 := by
    intro x
    have hnotj : (j, x) ∉ R.biUnion fun r => {(r, pi n r (q1 x)), (r, pi n r (q2 x))} := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨r, hr, hpair⟩
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpair
      rcases hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hrj h.symm
    rw [Finset.card_insert_of_notMem hnotj, Finset.card_biUnion]
    · have hpair_card : ∀ r ∈ R, ({(r, pi n r (q1 x)), (r, pi n r (q2 x))} : Finset (Fin 4 × ZMod n)).card = 2 := by
        intro r hr
        have hir : i ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1.symm
        have hjr : j ≠ r := (Finset.mem_erase.mp hr).1.symm
        have hne : pi n r (q1 x) ≠ pi n r (q2 x) := projEquiv_ne_of_ne hn i j r hij hir hjr hu x
        rw [Finset.card_pair (fun h => hne (congrArg Prod.snd h))]
      rw [Finset.sum_congr rfl hpair_card, Finset.sum_const, hRcard]; norm_num
    · intro r1 _ r2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
      rcases hy1 with rfl | rfl <;> rcases hy2 with h | h <;> exact hne (congrArg Prod.fst h)
  let good (x : ZMod n) : Prop := ∀ y ∈ S x, y.2 ∉ B y.1
  let g (x : ZMod n) (ω : (Fin 4 × ZMod n) → Bool) : ℝ :=
    if ∀ y ∈ S x, y.2 ∉ B y.1 ∧ ω y = true then 1 else 0
  have hg_iff : ∀ x ω,
      (x ∈ E0 ω j ∧ ∀ r ∈ R, pi n r (q1 x) ∈ E0 ω r ∧ pi n r (q2 x) ∈ E0 ω r) ↔
      (∀ y ∈ S x, y.2 ∉ B y.1 ∧ ω y = true) := by
    intro x ω
    simp only [E0, S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hxB, hxω⟩, hR⟩ y (rfl | ⟨r, hr, rfl | rfl⟩)
      · exact ⟨hxB, hxω⟩
      · exact (hR r hr).1
      · exact (hR r hr).2
    · intro h
      refine ⟨h (j, x) (Or.inl rfl), fun r hr => ⟨?_, ?_⟩⟩
      · exact h (r, pi n r (q1 x)) (Or.inr ⟨r, hr, Or.inl rfl⟩)
      · exact h (r, pi n r (q2 x)) (Or.inr ⟨r, hr, Or.inr rfl⟩)
  have hcnt_eq : ∀ ω, ∑ x : ZMod n, g x ω = (cnt ω : ℝ) := by
    intro ω
    simp only [g, cnt, Finset.sum_boole]
    congr 2; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hg_iff x ω).symm
  let μ (x : ZMod n) : ℝ := ∑ ω, prodWeight prob ω * g x ω
  have hμ_val : ∀ x, μ x = if good x then p ^ 5 else 0 := by
    intro x
    by_cases hg : good x
    · rw [if_pos hg]
      have h1 : ∀ ω, g x ω = if ∀ y ∈ S x, ω y = true then 1 else 0 := by
        intro ω; unfold g; congr 1; apply propext
        exact ⟨fun h y hy => (h y hy).2, fun h y hy => ⟨hg y hy, h y hy⟩⟩
      change ∑ ω, prodWeight prob ω * g x ω = p ^ 5
      simp_rw [h1]
      rw [sum_prodWeight_indicator_tuple prob (S x) (fun _ => true)]
      have hprod : ∏ _y ∈ S x, p = p ^ 5 := by rw [Finset.prod_const, hScard x]
      simpa only [prob, ↓reduceIte] using hprod
    · rw [if_neg hg]
      have h0 : ∀ ω, g x ω = 0 := by
        intro ω; unfold g; rw [if_neg]; intro h; exact hg (fun y hy => (h y hy).1)
      change ∑ ω, prodWeight prob ω * g x ω = 0
      simp [h0]
  have hbad_B : ((Finset.univ : Finset (ZMod n)) \ Finset.univ.filter good).card ≤ 5 * t := by
    have hsub : (Finset.univ : Finset (ZMod n)) \ Finset.univ.filter good ⊆
        B j ∪ R.biUnion fun r =>
          (Finset.univ.filter fun x : ZMod n => pi n r (q1 x) ∈ B r) ∪
          (Finset.univ.filter fun x : ZMod n => pi n r (q2 x) ∈ B r) := by
      intro x hx
      have hng : ¬ good x := fun hg =>
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
      unfold good at hng; push Not at hng
      rcases hng with ⟨y, hyS, hyB⟩
      simp only [S, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton] at hyS
      rcases hyS with rfl | ⟨r, hr, rfl | rfl⟩
      · exact Finset.mem_union_left _ hyB
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr,
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB⟩)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr,
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB⟩)⟩)
    have hRle : (R.biUnion fun r =>
          (Finset.univ.filter fun x : ZMod n => pi n r (q1 x) ∈ B r) ∪
          (Finset.univ.filter fun x : ZMod n => pi n r (q2 x) ∈ B r)).card ≤ 4 * t := by
      calc _ ≤ ∑ r ∈ R,
              ((Finset.univ.filter fun x : ZMod n => pi n r (q1 x) ∈ B r) ∪
               (Finset.univ.filter fun x : ZMod n => pi n r (q2 x) ∈ B r)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ r ∈ R, (2 * t) := by
            apply Finset.sum_le_sum; intro r hr
            have hir : i ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1.symm
            have hle_w : ∀ w : ZMod n,
                (Finset.univ.filter fun x : ZMod n =>
                  pi n r ((pairEquiv hn i j hij).symm (w, x)) ∈ B r).card ≤ t := by
              intro w
              rw [← hBcard r]
              refine Finset.card_le_card_of_injOn (projEquiv hn i j r hij hir w)
                (fun x hx => (Finset.mem_filter.mp hx).2) ?_
              intro x1 _ x2 _ hEq; exact (projEquiv hn i j r hij hir w).injective hEq
            calc _ ≤ (Finset.univ.filter fun x : ZMod n => pi n r (q1 x) ∈ B r).card +
                  (Finset.univ.filter fun x : ZMod n => pi n r (q2 x) ∈ B r).card :=
                  Finset.card_union_le _ _
              _ ≤ t + t := add_le_add (hle_w u) (hle_w u')
              _ = 2 * t := by ring
        _ = 4 * t := by rw [Finset.sum_const, hRcard]; ring
    calc _ ≤ (B j ∪ R.biUnion fun r =>
            (Finset.univ.filter fun x : ZMod n => pi n r (q1 x) ∈ B r) ∪
            (Finset.univ.filter fun x : ZMod n => pi n r (q2 x) ∈ B r)).card :=
          Finset.card_le_card hsub
      _ ≤ (B j).card + (R.biUnion fun r =>
            (Finset.univ.filter fun x : ZMod n => pi n r (q1 x) ∈ B r) ∪
            (Finset.univ.filter fun x : ZMod n => pi n r (q2 x) ∈ B r)).card :=
          Finset.card_union_le _ _
      _ ≤ t + 4 * t := add_le_add (le_of_eq (hBcard j)) hRle
      _ = 5 * t := by ring
  have hμ_close : |(∑ x : ZMod n, μ x) - (n : ℝ) * p ^ 5| ≤ 5 * (t : ℝ) := by
    have hsum_μ : ∑ x : ZMod n, μ x = (((Finset.univ : Finset (ZMod n)).filter good).card : ℝ) * p ^ 5 := by
      simp_rw [hμ_val, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_μ]
    have hcard_sub : ((Finset.univ : Finset (ZMod n)).filter good).card +
        ((Finset.univ : Finset (ZMod n)) \ Finset.univ.filter good).card = n := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ, ZMod.card]
      have : ((Finset.univ : Finset (ZMod n)).filter good).card ≤ n := by
        calc _ ≤ (Finset.univ : Finset (ZMod n)).card := Finset.card_filter_le _ _
          _ = n := ZMod.card n
      omega
    have hdiff_eq : (((Finset.univ : Finset (ZMod n)).filter good).card : ℝ) * p ^ 5 - (n : ℝ) * p ^ 5 =
        -((((Finset.univ : Finset (ZMod n)) \ Finset.univ.filter good).card : ℝ) * p ^ 5) := by
      have hcast : (((Finset.univ : Finset (ZMod n)).filter good).card : ℝ) +
          (((Finset.univ : Finset (ZMod n)) \ Finset.univ.filter good).card : ℝ) = (n : ℝ) := by
        exact_mod_cast hcard_sub
      rw [← hcast]; ring
    rw [hdiff_eq, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 5))]
    have hp5 : p ^ 5 ≤ 1 := by
      calc p ^ 5 ≤ 1 ^ 5 := pow_le_pow_left₀ hp0 hp1 5
        _ = 1 := one_pow 5
    have htr : (((Finset.univ : Finset (ZMod n)) \ Finset.univ.filter good).card : ℝ) ≤ 5 * (t : ℝ) := by
      exact_mod_cast hbad_B
    calc _ ≤ (((Finset.univ : Finset (ZMod n)) \ Finset.univ.filter good).card : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hp5 (Nat.cast_nonneg _)
      _ ≤ 5 * (t : ℝ) := by linarith only [htr]
  let adj (x x' : ZMod n) : Prop := ¬ Disjoint (S x) (S x')
  have hdeg4 : ∀ x ∈ (Finset.univ : Finset (ZMod n)),
      ((Finset.univ : Finset (ZMod n)).filter fun x' => x' ≠ x ∧ adj x x').card ≤ 4 := by
    intro x _
    let nbrs : Finset (ZMod n) := R.biUnion fun r =>
      if hir : i ≠ r then
        {(projEquiv hn i j r hij hir u').symm (pi n r (q1 x)),
         (projEquiv hn i j r hij hir u).symm (pi n r (q2 x))}
      else ∅
    have hsub : ((Finset.univ : Finset (ZMod n)).filter fun x' => x' ≠ x ∧ adj x x') ⊆ nbrs := by
      intro x' hx'
      rcases (Finset.mem_filter.mp hx').2 with ⟨hne, hadj⟩
      change ¬ Disjoint (S x) (S x') at hadj
      rw [Finset.not_disjoint_iff] at hadj
      rcases hadj with ⟨y, hy1, hy2⟩
      simp only [S, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton] at hy1 hy2
      rcases hy1 with rfl | ⟨r1, hr1, rfl | rfl⟩ <;>
      rcases hy2 with h2 | ⟨r2, hr2, h2 | h2⟩
      · exact absurd (congrArg Prod.snd h2).symm hne
      · exact absurd (congrArg Prod.fst h2).symm (Finset.mem_erase.mp hr2).1
      · exact absurd (congrArg Prod.fst h2).symm (Finset.mem_erase.mp hr2).1
      · exact absurd (congrArg Prod.fst h2) (Finset.mem_erase.mp hr1).1
      · have hr : r1 = r2 := congrArg Prod.fst h2
        subst hr
        have hir : i ≠ r1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr1).2).1.symm
        have heq : projEquiv hn i j r1 hij hir u x = projEquiv hn i j r1 hij hir u x' :=
          congrArg Prod.snd h2
        exact absurd ((projEquiv hn i j r1 hij hir u).injective heq).symm hne
      · have hr : r1 = r2 := congrArg Prod.fst h2
        subst hr
        have hir : i ≠ r1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr1).2).1.symm
        have heq : projEquiv hn i j r1 hij hir u' x' = pi n r1 (q1 x) := (congrArg Prod.snd h2).symm
        have hx'eq : x' = (projEquiv hn i j r1 hij hir u').symm (pi n r1 (q1 x)) :=
          (Equiv.eq_symm_apply _).mpr heq
        refine Finset.mem_biUnion.mpr ⟨r1, hr1, ?_⟩
        rw [dif_pos hir]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl hx'eq
      · exact absurd (congrArg Prod.fst h2) (Finset.mem_erase.mp hr1).1
      · have hr : r1 = r2 := congrArg Prod.fst h2
        subst hr
        have hir : i ≠ r1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr1).2).1.symm
        have heq : projEquiv hn i j r1 hij hir u x' = pi n r1 (q2 x) := (congrArg Prod.snd h2).symm
        have hx'eq : x' = (projEquiv hn i j r1 hij hir u).symm (pi n r1 (q2 x)) :=
          (Equiv.eq_symm_apply _).mpr heq
        refine Finset.mem_biUnion.mpr ⟨r1, hr1, ?_⟩
        rw [dif_pos hir]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr hx'eq
      · have hr : r1 = r2 := congrArg Prod.fst h2
        subst hr
        have hir : i ≠ r1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr1).2).1.symm
        have heq : projEquiv hn i j r1 hij hir u' x = projEquiv hn i j r1 hij hir u' x' :=
          congrArg Prod.snd h2
        exact absurd ((projEquiv hn i j r1 hij hir u').injective heq).symm hne
    calc _ ≤ nbrs.card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ R, (if hir : i ≠ r then
            ({(projEquiv hn i j r hij hir u').symm (pi n r (q1 x)),
              (projEquiv hn i j r hij hir u).symm (pi n r (q2 x))} : Finset (ZMod n)) else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ R, 2 := by
          apply Finset.sum_le_sum; intro r _
          split_ifs
          · exact Finset.card_le_two
          · simp
      _ = 4 := by rw [Finset.sum_const, hRcard]; norm_num
  rcases greedy_five_coloring (Finset.univ : Finset (ZMod n)) adj
    (fun a b h hd => h hd.symm) hdeg4 with ⟨col, hcol⟩
  let C (c : Fin 5) : Finset (ZMod n) := Finset.univ.filter fun x => col x = c
  have hlam0 : 0 < Real.sqrt (n : ℝ) * L := mul_pos (Real.sqrt_pos.mpr hn_pos) hL_pos
  have hlamM : Real.sqrt (n : ℝ) * L ≤ 2 * (n : ℝ) := by
    calc Real.sqrt (n : ℝ) * L
        ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hL_le (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = 2 * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  let badC (c : Fin 5) : Finset ((Fin 4 × ZMod n) → Bool) :=
    Finset.univ.filter fun ω => Real.sqrt (n : ℝ) * L ≤ |∑ x ∈ C c, (g x ω - μ x)|
  have hbadC_le : ∀ c : Fin 5, ∑ ω ∈ badC c, prodWeight prob ω ≤ 2 * Real.exp (-(L ^ 2) / 4) := by
    intro c
    have hdisj_c : ∀ x ∈ C c, ∀ x' ∈ C c, x ≠ x' → Disjoint (S x) (S x') := by
      intro x hx x' hx' hne
      by_contra hnd
      exact hcol x (Finset.mem_univ _) x' (Finset.mem_univ _) hne hnd
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx').2.symm)
    have hcard_c : ((C c).card : ℝ) ≤ (n : ℝ) := by
      have : (C c).card ≤ (Finset.univ : Finset (ZMod n)).card := Finset.card_filter_le _ _
      rw [Finset.card_univ, ZMod.card] at this
      exact_mod_cast this
    have hhoef := hoeffding_two_sided hp (C c) S g hdisj_c
      (fun x _ ω1 ω2 hω => by
        unfold g; congr 1; apply propext
        exact ⟨fun h y hy => ⟨(h y hy).1, (hω y hy).symm.trans (h y hy).2⟩,
               fun h y hy => ⟨(h y hy).1, (hω y hy).trans (h y hy).2⟩⟩)
      (fun x _ ω => by unfold g; split_ifs <;> simp)
      hn_pos hcard_c hlam0 hlamM
    have hexp_eq : -((Real.sqrt (n : ℝ) * L) ^ 2) / (4 * (n : ℝ)) = -(L ^ 2) / 4 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    rw [hexp_eq] at hhoef
    exact hhoef
  have hsub_all : Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
        5 * (t : ℝ) + 5 * Real.sqrt (n : ℝ) * L ≤ |(cnt ω : ℝ) - (n : ℝ) * p ^ 5|) ⊆
      (Finset.univ : Finset (Fin 5)).biUnion badC := by
    intro ω hω
    have hω' := (Finset.mem_filter.mp hω).2
    have htri : |(cnt ω : ℝ) - (n : ℝ) * p ^ 5| ≤
        |(cnt ω : ℝ) - ∑ x : ZMod n, μ x| + |(∑ x : ZMod n, μ x) - (n : ℝ) * p ^ 5| := by
      have := abs_add_le ((cnt ω : ℝ) - ∑ x : ZMod n, μ x) ((∑ x : ZMod n, μ x) - (n : ℝ) * p ^ 5)
      simpa only [sub_add_sub_cancel] using this
    have hsum_part : (cnt ω : ℝ) - ∑ x : ZMod n, μ x =
        ∑ c : Fin 5, ∑ x ∈ C c, (g x ω - μ x) := by
      rw [← hcnt_eq ω, ← Finset.sum_sub_distrib]
      symm
      exact Finset.sum_fiberwise_of_maps_to (g := col) (t := (Finset.univ : Finset (Fin 5)))
        (fun _ _ => Finset.mem_univ _) _
    have h5le : 5 * (Real.sqrt (n : ℝ) * L) ≤ ∑ c : Fin 5, |∑ x ∈ C c, (g x ω - μ x)| := by
      have h1 : 5 * Real.sqrt (n : ℝ) * L ≤ |(cnt ω : ℝ) - ∑ x : ZMod n, μ x| := by
        linarith only [hω', htri, hμ_close]
      have h2 : |(cnt ω : ℝ) - ∑ x : ZMod n, μ x| ≤ ∑ c : Fin 5, |∑ x ∈ C c, (g x ω - μ x)| := by
        rw [hsum_part]; exact Finset.abs_sum_le_sum_abs _ _
      linarith only [h1, h2]
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, badC, Finset.mem_filter] at hnot
    push Not at hnot
    have hlt : ∑ c : Fin 5, |∑ x ∈ C c, (g x ω - μ x)| <
        ∑ _c : Fin 5, (Real.sqrt (n : ℝ) * L) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hnot c)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hlt
    linarith only [h5le, hlt]
  calc _ ≤ ∑ ω ∈ (Finset.univ : Finset (Fin 5)).biUnion badC, prodWeight prob ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_all (fun ω _ _ => prodWeight_nonneg hp ω)
    _ ≤ ∑ c : Fin 5, ∑ ω ∈ badC c, prodWeight prob ω :=
        sum_biUnion_le_of_nonneg (fun ω => prodWeight_nonneg hp ω)
    _ ≤ ∑ _c : Fin 5, (2 * Real.exp (-(L ^ 2) / 4)) :=
        Finset.sum_le_sum (fun c _ => hbadC_le c)
    _ = 10 * Real.exp (-(L ^ 2) / 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring

private theorem exists_quasirandom_outer_reserve {n : ℕ} [NeZero n] (hn : Odd n)
    (B : Fin 4 → Finset (ZMod n)) {t mE : ℕ} {L : ℝ}
    (hBcard : ∀ i : Fin 4, (B i).card = t)
    (ht_lt : t < n) (hmE_le : mE ≤ n - t)
    (hL_pos : 0 < L) (hL_le : L ≤ 2 * Real.sqrt (n : ℝ))
    (hunion : 200 * (n : ℝ) ^ 2 * Real.exp (-(L ^ 2) / 4) < 1) :
    let p : ℝ := (mE : ℝ) / ((n - t : ℕ) : ℝ)
    ∃ E : Fin 4 → Finset (ZMod n),
      (∀ i : Fin 4, Disjoint (E i) (B i)) ∧
      (∀ i : Fin 4, (E i).card = mE) ∧
      (∀ i : Fin 4, ∀ v : ZMod n,
        |((Finset.univ.filter fun q : ZMod n × ZMod n =>
            pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ E j ∪ B j).card : ℝ) -
          (n : ℝ) * (1 - p) ^ 3| ≤ 3 * (t : ℝ) + 4 * Real.sqrt (n : ℝ) * L) ∧
      (∀ i : Fin 4, ∀ v : ZMod n,
        |((Finset.univ.filter fun q : ZMod n × ZMod n =>
            pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∈ E j).card : ℝ) -
          (n : ℝ) * p ^ 3| ≤ 3 * (t : ℝ) + 4 * Real.sqrt (n : ℝ) * L) ∧
      (∀ i j : Fin 4, (hij : i ≠ j) → ∀ u u' : ZMod n, u ≠ u' →
        |((Finset.univ.filter fun x : ZMod n =>
            x ∈ E j ∧
            ∀ r ∈ (Finset.univ.erase i).erase j,
              pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E r ∧
              pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E r).card : ℝ) -
          (n : ℝ) * p ^ 5| ≤ 5 * (t : ℝ) + 10 * Real.sqrt (n : ℝ) * L) := by
  intro p
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.one_le (n := n)
  have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht_lt)
  let prob : Fin 4 × ZMod n → ℝ := fun _ => p
  have hp : ∀ x : Fin 4 × ZMod n, 0 ≤ prob x ∧ prob x ≤ 1 := fun _ =>
    ⟨div_nonneg (Nat.cast_nonneg _) hnt_pos.le,
     (div_le_one hnt_pos).mpr (by exact_mod_cast hmE_le)⟩
  let E0 (ω : (Fin 4 × ZMod n) → Bool) (r : Fin 4) : Finset (ZMod n) :=
    (Finset.univ \ B r).filter fun v => ω (r, v)
  let badSize := (Finset.univ : Finset (Fin 4)).biUnion fun i =>
    Finset.univ.filter fun ω : (Fin 4 × ZMod n) → Bool =>
      Real.sqrt (n : ℝ) * L ≤ |((E0 ω i).card : ℝ) - (mE : ℝ)|
  let badOut := (Finset.univ : Finset (Fin 4 × ZMod n)).biUnion fun iv =>
    Finset.univ.filter fun ω : (Fin 4 × ZMod n) → Bool =>
      3 * (t : ℝ) + Real.sqrt (n : ℝ) * L ≤
        |((Finset.univ.filter fun q : ZMod n × ZMod n =>
            pi n iv.1 q = iv.2 ∧ ∀ j : Fin 4, j ≠ iv.1 → pi n j q ∉ B j ∧ ω (j, pi n j q) = false).card : ℝ) -
          (n : ℝ) * (1 - p) ^ 3|
  let badIn := (Finset.univ : Finset (Fin 4 × ZMod n)).biUnion fun iv =>
    Finset.univ.filter fun ω : (Fin 4 × ZMod n) → Bool =>
      3 * (t : ℝ) + Real.sqrt (n : ℝ) * L ≤
        |((Finset.univ.filter fun q : ZMod n × ZMod n =>
            pi n iv.1 q = iv.2 ∧ ∀ j : Fin 4, j ≠ iv.1 → pi n j q ∉ B j ∧ ω (j, pi n j q) = true).card : ℝ) -
          (n : ℝ) * p ^ 3|
  let badCodeg := (Finset.univ : Finset ((Fin 4 × Fin 4) × (ZMod n × ZMod n))).biUnion fun tup =>
    if h : tup.1.1 ≠ tup.1.2 ∧ tup.2.1 ≠ tup.2.2 then
      Finset.univ.filter fun ω : (Fin 4 × ZMod n) → Bool =>
        5 * (t : ℝ) + 5 * Real.sqrt (n : ℝ) * L ≤
          |((Finset.univ.filter fun x : ZMod n =>
              x ∈ E0 ω tup.1.2 ∧ ∀ r ∈ (Finset.univ.erase tup.1.1).erase tup.1.2,
                pi n r ((pairEquiv hn tup.1.1 tup.1.2 h.1).symm (tup.2.1, x)) ∈ E0 ω r ∧
                pi n r ((pairEquiv hn tup.1.1 tup.1.2 h.1).symm (tup.2.2, x)) ∈ E0 ω r).card : ℝ) -
            (n : ℝ) * p ^ 5|
    else ∅
  let badAll := badSize ∪ badOut ∪ badIn ∪ badCodeg
  have hw_size : ∑ ω ∈ badSize, prodWeight prob ω ≤ 8 * Real.exp (-(L ^ 2) / 4) := by
    calc _ ≤ ∑ i : Fin 4, ∑ ω ∈ Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
            Real.sqrt (n : ℝ) * L ≤ |((E0 ω i).card : ℝ) - (mE : ℝ)|), prodWeight prob ω :=
          sum_biUnion_le_of_nonneg (fun ω => prodWeight_nonneg hp ω)
      _ ≤ ∑ _i : Fin 4, (2 * Real.exp (-(L ^ 2) / 4)) :=
          Finset.sum_le_sum (fun i _ => prob_bad_size B hBcard ht_lt hmE_le hL_pos hL_le i)
      _ = 8 * Real.exp (-(L ^ 2) / 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring
  have hw_out : ∑ ω ∈ badOut, prodWeight prob ω ≤ 8 * (n : ℝ) * Real.exp (-(L ^ 2) / 4) := by
    calc _ ≤ ∑ iv : Fin 4 × ZMod n,
            ∑ ω ∈ Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
              3 * (t : ℝ) + Real.sqrt (n : ℝ) * L ≤
                |((Finset.univ.filter fun q : ZMod n × ZMod n =>
                    pi n iv.1 q = iv.2 ∧ ∀ j : Fin 4, j ≠ iv.1 → pi n j q ∉ B j ∧ ω (j, pi n j q) = false).card : ℝ) -
                  (n : ℝ) * (1 - p) ^ 3|), prodWeight prob ω :=
          sum_biUnion_le_of_nonneg (fun ω => prodWeight_nonneg hp ω)
      _ ≤ ∑ _iv : Fin 4 × ZMod n, (2 * Real.exp (-(L ^ 2) / 4)) :=
          Finset.sum_le_sum (fun iv _ => by
            simpa only [Bool.false_eq_true, ↓reduceIte] using
              prob_bad_deg hn B hBcard ht_lt hmE_le hL_pos hL_le false iv.1 iv.2)
      _ = 8 * (n : ℝ) * Real.exp (-(L ^ 2) / 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]
          simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hw_in : ∑ ω ∈ badIn, prodWeight prob ω ≤ 8 * (n : ℝ) * Real.exp (-(L ^ 2) / 4) := by
    calc _ ≤ ∑ iv : Fin 4 × ZMod n,
            ∑ ω ∈ Finset.univ.filter (fun ω : (Fin 4 × ZMod n) → Bool =>
              3 * (t : ℝ) + Real.sqrt (n : ℝ) * L ≤
                |((Finset.univ.filter fun q : ZMod n × ZMod n =>
                    pi n iv.1 q = iv.2 ∧ ∀ j : Fin 4, j ≠ iv.1 → pi n j q ∉ B j ∧ ω (j, pi n j q) = true).card : ℝ) -
                  (n : ℝ) * p ^ 3|), prodWeight prob ω :=
          sum_biUnion_le_of_nonneg (fun ω => prodWeight_nonneg hp ω)
      _ ≤ ∑ _iv : Fin 4 × ZMod n, (2 * Real.exp (-(L ^ 2) / 4)) :=
          Finset.sum_le_sum (fun iv _ => by
            simpa only [↓reduceIte] using
              prob_bad_deg hn B hBcard ht_lt hmE_le hL_pos hL_le true iv.1 iv.2)
      _ = 8 * (n : ℝ) * Real.exp (-(L ^ 2) / 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]
          simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hw_codeg : ∑ ω ∈ badCodeg, prodWeight prob ω ≤ 160 * (n : ℝ) ^ 2 * Real.exp (-(L ^ 2) / 4) := by
    calc _ ≤ ∑ tup : (Fin 4 × Fin 4) × (ZMod n × ZMod n),
            ∑ ω ∈ (if h : tup.1.1 ≠ tup.1.2 ∧ tup.2.1 ≠ tup.2.2 then
              Finset.univ.filter fun ω : (Fin 4 × ZMod n) → Bool =>
                5 * (t : ℝ) + 5 * Real.sqrt (n : ℝ) * L ≤
                  |((Finset.univ.filter fun x : ZMod n =>
                      x ∈ E0 ω tup.1.2 ∧ ∀ r ∈ (Finset.univ.erase tup.1.1).erase tup.1.2,
                        pi n r ((pairEquiv hn tup.1.1 tup.1.2 h.1).symm (tup.2.1, x)) ∈ E0 ω r ∧
                        pi n r ((pairEquiv hn tup.1.1 tup.1.2 h.1).symm (tup.2.2, x)) ∈ E0 ω r).card : ℝ) -
                    (n : ℝ) * p ^ 5|
              else ∅), prodWeight prob ω :=
          sum_biUnion_le_of_nonneg (fun ω => prodWeight_nonneg hp ω)
      _ ≤ ∑ _tup : (Fin 4 × Fin 4) × (ZMod n × ZMod n), (10 * Real.exp (-(L ^ 2) / 4)) := by
          apply Finset.sum_le_sum; intro tup _
          split_ifs with h
          · exact prob_bad_codeg hn B hBcard ht_lt hmE_le hL_pos hL_le tup.1.1 tup.1.2 h.1 tup.2.1 tup.2.2 h.2
          · rw [Finset.sum_empty]; positivity
      _ = 160 * (n : ℝ) ^ 2 * Real.exp (-(L ^ 2) / 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, ZMod.card]
          push_cast; ring
  have hw_all : ∑ ω ∈ badAll, prodWeight prob ω < 1 := by
    have h1 := sum_union_le_of_nonneg (s := badSize ∪ badOut ∪ badIn) (t := badCodeg) (fun ω => prodWeight_nonneg hp ω)
    have h2 := sum_union_le_of_nonneg (s := badSize ∪ badOut) (t := badIn) (fun ω => prodWeight_nonneg hp ω)
    have h3 := sum_union_le_of_nonneg (s := badSize) (t := badOut) (fun ω => prodWeight_nonneg hp ω)
    have hexp_pos : 0 < Real.exp (-(L ^ 2) / 4) := Real.exp_pos _
    have hcoef : (8 + 8 * (n : ℝ) + 8 * (n : ℝ) + 160 * (n : ℝ) ^ 2) ≤ 200 * (n : ℝ) ^ 2 := by
      nlinarith only [hn1]
    have hmul : (8 + 8 * (n : ℝ) + 8 * (n : ℝ) + 160 * (n : ℝ) ^ 2) * Real.exp (-(L ^ 2) / 4) ≤
        200 * (n : ℝ) ^ 2 * Real.exp (-(L ^ 2) / 4) :=
      mul_le_mul_of_nonneg_right hcoef hexp_pos.le
    change ∑ ω ∈ badSize ∪ badOut ∪ badIn ∪ badCodeg, prodWeight prob ω < 1
    linarith only [h1, h2, h3, hw_size, hw_out, hw_in, hw_codeg, hmul, hunion]
  have hex_good : ∃ ω : (Fin 4 × ZMod n) → Bool, ω ∉ badAll := by
    by_contra hnot
    push Not at hnot
    have huniv : badAll = Finset.univ := Finset.eq_univ_iff_forall.mpr hnot
    rw [huniv, sum_prodWeight] at hw_all
    exact lt_irrefl 1 hw_all
  rcases hex_good with ⟨ω, hω⟩
  have hω_size : ∀ i : Fin 4, |((E0 ω i).card : ℝ) - (mE : ℝ)| ≤ Real.sqrt (n : ℝ) * L := by
    intro i
    have hnot : ω ∉ badSize := fun h => hω (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    simp only [badSize, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hnot
    push Not at hnot
    exact (hnot i).le
  have hω_out : ∀ i : Fin 4, ∀ v : ZMod n,
      |((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ E0 ω j ∪ B j).card : ℝ) -
        (n : ℝ) * (1 - p) ^ 3| ≤ 3 * (t : ℝ) + Real.sqrt (n : ℝ) * L := by
    intro i v
    have hnot : ω ∉ badOut := fun h => hω (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    simp only [badOut, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hnot
    push Not at hnot
    have hlt := (hnot (i, v)).le
    have hfilt_eq :
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ E0 ω j ∪ B j) =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ B j ∧ ω (j, pi n j q) = false) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, E0,
        Finset.mem_sdiff, not_or, not_and]
      constructor
      · rintro ⟨hqi, h⟩; refine ⟨hqi, fun j hji => ⟨(h j hji).2, ?_⟩⟩
        cases hval : ω (j, pi n j q)
        · rfl
        · exact absurd hval ((h j hji).1 (h j hji).2)
      · rintro ⟨hqi, h⟩; refine ⟨hqi, fun j hji => ⟨?_, (h j hji).1⟩⟩
        intro _; simp [(h j hji).2]
    rw [hfilt_eq]; exact hlt
  have hω_in : ∀ i : Fin 4, ∀ v : ZMod n,
      |((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∈ E0 ω j).card : ℝ) -
        (n : ℝ) * p ^ 3| ≤ 3 * (t : ℝ) + Real.sqrt (n : ℝ) * L := by
    intro i v
    have hnot : ω ∉ badIn := fun h => hω (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    simp only [badIn, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hnot
    push Not at hnot
    have hlt := (hnot (i, v)).le
    have hfilt_eq :
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∈ E0 ω j) =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ B j ∧ ω (j, pi n j q) = true) := by
      ext q; simp [E0]
    rw [hfilt_eq]; exact hlt
  have hω_codeg : ∀ i j : Fin 4, (hij : i ≠ j) → ∀ u u' : ZMod n, u ≠ u' →
      |((Finset.univ.filter fun x : ZMod n =>
          x ∈ E0 ω j ∧ ∀ r ∈ (Finset.univ.erase i).erase j,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E0 ω r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E0 ω r).card : ℝ) -
        (n : ℝ) * p ^ 5| ≤ 5 * (t : ℝ) + 5 * Real.sqrt (n : ℝ) * L := by
    intro i j hij u u' hu
    have hnot : ω ∉ badCodeg := fun h => hω (Finset.mem_union_right _ h)
    have hnot_tup : ω ∉ (if h : i ≠ j ∧ u ≠ u' then
        Finset.univ.filter fun ω : (Fin 4 × ZMod n) → Bool =>
          5 * (t : ℝ) + 5 * Real.sqrt (n : ℝ) * L ≤
            |((Finset.univ.filter fun x : ZMod n =>
                x ∈ E0 ω j ∧ ∀ r ∈ (Finset.univ.erase i).erase j,
                  pi n r ((pairEquiv hn i j h.1).symm (u, x)) ∈ E0 ω r ∧
                  pi n r ((pairEquiv hn i j h.1).symm (u', x)) ∈ E0 ω r).card : ℝ) -
              (n : ℝ) * p ^ 5|
      else ∅) := fun hmem =>
      hnot (Finset.mem_biUnion.mpr ⟨((i, j), (u, u')), Finset.mem_univ _, hmem⟩)
    rw [dif_pos ⟨hij, hu⟩] at hnot_tup
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_tup
    exact hnot_tup.le
  have hadj : ∀ i : Fin 4, ∃ Ai : Finset (ZMod n),
      Disjoint Ai (B i) ∧ Ai.card = mE ∧ (((Ai \ E0 ω i) ∪ (E0 ω i \ Ai)).card : ℝ) ≤ Real.sqrt (n : ℝ) * L := by
    intro i
    have hdisj0 : Disjoint (E0 ω i) (B i) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 hx2
    exact adjust_finset_card (B i) (E0 ω i) hdisj0 (hBcard i) hmE_le (hω_size i)
  choose E hEdisj hEcard hEdiff using hadj
  let diff (i : Fin 4) : Finset (ZMod n) := (E i \ E0 ω i) ∪ (E0 ω i \ E i)
  have hagree : ∀ r : Fin 4, ∀ w : ZMod n, w ∉ diff r → (w ∈ E r ↔ w ∈ E0 ω r) := by
    intro r w hw
    simp only [diff, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hw
    exact ⟨hw.1, hw.2⟩
  refine ⟨E, hEdisj, hEcard, ?_, ?_, ?_⟩
  · intro i v
    have hpert := deg_perturbation_bound hn diff
      (fun j w => w ∉ E j ∪ B j) (fun j w => w ∉ E0 ω j ∪ B j)
      (fun j w hw => by simp only [Finset.mem_union, not_or, hagree j w hw]) i v
    have hsum_d : ∑ j ∈ Finset.univ.erase i, ((diff j).card : ℝ) ≤ 3 * (Real.sqrt (n : ℝ) * L) := by
      calc ∑ j ∈ Finset.univ.erase i, ((diff j).card : ℝ)
          ≤ ∑ _j ∈ Finset.univ.erase i, (Real.sqrt (n : ℝ) * L) :=
            Finset.sum_le_sum (fun j _ => hEdiff j)
        _ = 3 * (Real.sqrt (n : ℝ) * L) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]; norm_num
    have htri := abs_add_le
      (((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ E j ∪ B j).card : ℝ) -
       ((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ E0 ω j ∪ B j).card : ℝ))
      (((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∉ E0 ω j ∪ B j).card : ℝ) -
        (n : ℝ) * (1 - p) ^ 3)
    simp only [sub_add_sub_cancel] at htri
    linarith only [htri, hpert, hsum_d, hω_out i v]
  · intro i v
    have hpert := deg_perturbation_bound hn diff
      (fun j w => w ∈ E j) (fun j w => w ∈ E0 ω j) hagree i v
    have hsum_d : ∑ j ∈ Finset.univ.erase i, ((diff j).card : ℝ) ≤ 3 * (Real.sqrt (n : ℝ) * L) := by
      calc ∑ j ∈ Finset.univ.erase i, ((diff j).card : ℝ)
          ≤ ∑ _j ∈ Finset.univ.erase i, (Real.sqrt (n : ℝ) * L) :=
            Finset.sum_le_sum (fun j _ => hEdiff j)
        _ = 3 * (Real.sqrt (n : ℝ) * L) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]; norm_num
    have htri := abs_add_le
      (((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∈ E j).card : ℝ) -
       ((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∈ E0 ω j).card : ℝ))
      (((Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∈ E0 ω j).card : ℝ) -
        (n : ℝ) * p ^ 3)
    simp only [sub_add_sub_cancel] at htri
    linarith only [htri, hpert, hsum_d, hω_in i v]
  · intro i j hij u u' hu
    have hpert := codeg_perturbation_bound hn E (E0 ω) diff hagree i j hij u u'
    have hRcard : ((Finset.univ.erase i).erase j).card = 2 := by
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    have hsum_d : ((diff j).card : ℝ) + ∑ r ∈ (Finset.univ.erase i).erase j, (2 * ((diff r).card : ℝ)) ≤
        5 * (Real.sqrt (n : ℝ) * L) := by
      have h1 : ∑ r ∈ (Finset.univ.erase i).erase j, (2 * ((diff r).card : ℝ)) ≤
          4 * (Real.sqrt (n : ℝ) * L) := by
        calc _ ≤ ∑ _r ∈ (Finset.univ.erase i).erase j, (2 * (Real.sqrt (n : ℝ) * L)) :=
              Finset.sum_le_sum (fun r _ => by linarith only [hEdiff r])
          _ = 4 * (Real.sqrt (n : ℝ) * L) := by rw [Finset.sum_const, hRcard]; norm_num; ring
      linarith only [hEdiff j, h1]
    have htri := abs_add_le
      (((Finset.univ.filter fun x : ZMod n =>
          x ∈ E j ∧ ∀ r ∈ (Finset.univ.erase i).erase j,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E r).card : ℝ) -
       ((Finset.univ.filter fun x : ZMod n =>
          x ∈ E0 ω j ∧ ∀ r ∈ (Finset.univ.erase i).erase j,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E0 ω r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E0 ω r).card : ℝ))
      (((Finset.univ.filter fun x : ZMod n =>
          x ∈ E0 ω j ∧ ∀ r ∈ (Finset.univ.erase i).erase j,
            pi n r ((pairEquiv hn i j hij).symm (u, x)) ∈ E0 ω r ∧
            pi n r ((pairEquiv hn i j hij).symm (u', x)) ∈ E0 ω r).card : ℝ) -
        (n : ℝ) * p ^ 5)
    simp only [sub_add_sub_cancel] at htri
    linarith only [htri, hpert, hsum_d, hω_codeg i j hij u u' hu]

/- === Section 5: Asymptotic Inequalities and Main Theorem === -/

private lemma pow100_le_two_pow : ∀ m : ℕ, 1500 ≤ m → (2 * m + 1) ^ 100 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    calc (2 * 1500 + 1) ^ 100 ≤ (2 ^ 12) ^ 100 := Nat.pow_le_pow_left (by norm_num) 100
      _ = 2 ^ 1200 := by rw [← pow_mul]
      _ ≤ 2 ^ 1500 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  | succ m hm ih =>
    have hstep_r : ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ 100 ≤ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 100 := by
      have hm1_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
      have hm_ge : (3001 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3001 ≤ 2 * m + 1 by omega)
      have hdiv_eq : ((2 * (m + 1) + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) =
          1 + 2 / ((2 * m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hm1_pos.ne']; ring
      have hratio_le : (((2 * (m + 1) + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) ^ 100 ≤ 2 := by
        rw [hdiv_eq]
        have h1 : 1 + 2 / ((2 * m + 1 : ℕ) : ℝ) ≤ Real.exp (2 / ((2 * m + 1 : ℕ) : ℝ)) := by
          linarith only [Real.add_one_le_exp (2 / ((2 * m + 1 : ℕ) : ℝ))]
        have h2 : (1 + 2 / ((2 * m + 1 : ℕ) : ℝ)) ^ 100 ≤ Real.exp (200 / ((2 * m + 1 : ℕ) : ℝ)) := by
          calc (1 + 2 / ((2 * m + 1 : ℕ) : ℝ)) ^ 100
              ≤ (Real.exp (2 / ((2 * m + 1 : ℕ) : ℝ))) ^ 100 := pow_le_pow_left₀ (by positivity) h1 100
            _ = Real.exp ((100 : ℕ) * (2 / ((2 * m + 1 : ℕ) : ℝ))) := (Real.exp_nat_mul _ 100).symm
            _ = Real.exp (200 / ((2 * m + 1 : ℕ) : ℝ)) := by congr 1; push_cast; ring
        have h3 : 200 / ((2 * m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hm1_pos (by norm_num : (0 : ℝ) < 2)]
          linarith only [hm_ge]
        have h4 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hexp := exp_le_one_add_add_sq (u := (1 / 2 : ℝ)) (by norm_num)
          norm_num at hexp
          linarith only [hexp]
        exact le_trans h2 (le_trans (Real.exp_le_exp.mpr h3) h4)
      rw [div_pow] at hratio_le
      exact (div_le_iff₀ (pow_pos hm1_pos 100)).mp hratio_le
    have hstep_nat : (2 * (m + 1) + 1) ^ 100 ≤ 2 * (2 * m + 1) ^ 100 := by exact_mod_cast hstep_r
    calc (2 * (m + 1) + 1) ^ 100 ≤ 2 * (2 * m + 1) ^ 100 := hstep_nat
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]

private lemma L_pow_100_le_sqrt_n {n : ℕ} (hn : 2 ^ 3000 ≤ n) :
    ((Nat.log 2 n : ℝ)) ^ 100 ≤ Real.sqrt (n : ℝ) := by
  set L := Nat.log 2 n
  have hL3000 : 3000 ≤ L := by
    have h := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h
  have hL_pow : L ^ 100 ≤ 2 ^ (L / 2) := by
    calc L ^ 100 ≤ (2 * (L / 2) + 1) ^ 100 := Nat.pow_le_pow_left (by omega) 100
      _ ≤ 2 ^ (L / 2) := pow100_le_two_pow (L / 2) (by omega)
  have hsq_nat : (L ^ 100) ^ 2 ≤ n := by
    calc (L ^ 100) ^ 2 ≤ (2 ^ (L / 2)) ^ 2 := Nat.pow_le_pow_left hL_pow 2
      _ = 2 ^ (2 * (L / 2)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hsq_r : ((L : ℝ) ^ 100) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hsq_nat
  calc (L : ℝ) ^ 100 = Real.sqrt (((L : ℝ) ^ 100) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq_r

private lemma union_bound_lt_one {n : ℕ} (hn : 2 ^ 3000 ≤ n) :
    200 * (n : ℝ) ^ 2 * Real.exp (-(((Nat.log 2 n : ℝ)) ^ 2) / 4) < 1 := by
  set L := Nat.log 2 n
  have hL3000 : 3000 ≤ L := by
    have h := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h
  have hLr : (3000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL3000
  have hn_lt : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hn_exp : (n : ℝ) ≤ Real.exp ((L : ℝ) + 1) := by
    calc (n : ℝ) ≤ (2 : ℝ) ^ (L + 1) := hn_lt.le
      _ ≤ (Real.exp 1) ^ (L + 1) := pow_le_pow_left₀ (by norm_num) h2_le_e (L + 1)
      _ = Real.exp (((L + 1 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 (L + 1)).symm
      _ = Real.exp ((L : ℝ) + 1) := by congr 1; push_cast; ring
  have h200_exp : (200 : ℝ) ≤ Real.exp 8 := by
    calc (200 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
      _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h2_le_e 8
      _ = Real.exp ((8 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 8).symm
      _ = Real.exp 8 := by norm_num
  have hprod : 200 * (n : ℝ) ^ 2 * Real.exp (-((L : ℝ) ^ 2) / 4) ≤
      Real.exp (8 + 2 * ((L : ℝ) + 1) - (L : ℝ) ^ 2 / 4) := by
    have hnsq : (n : ℝ) ^ 2 ≤ Real.exp (2 * ((L : ℝ) + 1)) := by
      calc (n : ℝ) ^ 2 ≤ (Real.exp ((L : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_exp 2
        _ = Real.exp ((2 : ℕ) * ((L : ℝ) + 1)) := (Real.exp_nat_mul _ 2).symm
        _ = Real.exp (2 * ((L : ℝ) + 1)) := by norm_num
    calc 200 * (n : ℝ) ^ 2 * Real.exp (-((L : ℝ) ^ 2) / 4)
        ≤ Real.exp 8 * Real.exp (2 * ((L : ℝ) + 1)) * Real.exp (-((L : ℝ) ^ 2) / 4) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul h200_exp hnsq (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (8 + 2 * ((L : ℝ) + 1) + -((L : ℝ) ^ 2) / 4) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ = Real.exp (8 + 2 * ((L : ℝ) + 1) - (L : ℝ) ^ 2 / 4) := by congr 1; ring
  have hexp_neg : 8 + 2 * ((L : ℝ) + 1) - (L : ℝ) ^ 2 / 4 < 0 := by nlinarith only [hLr]
  calc 200 * (n : ℝ) ^ 2 * Real.exp (-((L : ℝ) ^ 2) / 4)
      ≤ Real.exp (8 + 2 * ((L : ℝ) + 1) - (L : ℝ) ^ 2 / 4) := hprod
    _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
    _ = 1 := Real.exp_zero

private def finToZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun x := (x.val : ZMod n)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private lemma asymp_params_ok {n : ℕ} (hn : 2 ^ 3000 ≤ n) :
    let L := Nat.log 2 n
    let s := n / L ^ 2
    let k := n / L ^ 8
    let Δ := n / L ^ 40
    let t := n / L ^ 50
    let mE := s - t
    let p : ℝ := (mE : ℝ) / ((n - t : ℕ) : ℝ)
    let dbar : ℝ := (n : ℝ) * p ^ 3
    let δE : ℝ := 3 * (t : ℝ) + 4 * Real.sqrt (n : ℝ) * (L : ℝ)
    let cdev : ℝ := 5 * (t : ℝ) + 10 * Real.sqrt (n : ℝ) * (L : ℝ)
    t < n ∧ mE ≤ n - t ∧ t ≤ s ∧ 3 * s ≤ n ∧
    (0 : ℝ) < (L : ℝ) ∧ (L : ℝ) ≤ 2 * Real.sqrt (n : ℝ) ∧
    (1 - (s : ℝ) / (n : ℝ) ≤ 1 - p) ∧
    δE + 1 ≤ (Δ : ℝ) ∧
    12 * (k : ℝ) ≤ dbar - δE ∧
    0 < dbar - δE - 9 * (k : ℝ) ∧
    3 / (2 * (dbar - δE - 9 * (k : ℝ))) ≤ (L : ℝ) ^ 7 / (n : ℝ) ∧
    3 * Real.sqrt ((dbar + δE) + (mE : ℝ) * cdev) + 18 * (k : ℝ) +
      4 * (2 * δE + 9 * (k : ℝ)) ≤ (dbar - δE - 9 * (k : ℝ)) / 2 ∧
    ∀ mS : ℕ, mS ≤ 3 * k →
      0 < mE - mS ∧
      (2 * δE + 9 * (k : ℝ)) / (dbar - δE - 9 * (k : ℝ)) +
        (6 / ((dbar - δE - 9 * (k : ℝ)) * Real.sqrt (dbar - δE - 9 * (k : ℝ)))) *
          Real.sqrt (3 * (4 * (mE : ℝ) * δE ^ 2 +
            4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * (dbar + δE) / (((mE - mS : ℕ) : ℝ))) ^ 2 +
            324 * (k : ℝ) ^ 2 * (dbar + δE))) ≤
        (dbar - δE - 9 * (k : ℝ)) / (8 * (dbar + δE)) := by
  intro L s k Δ t mE p dbar δE cdev
  have hL3000 : 3000 ≤ L := by
    have h := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h
  have hLr : (3000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL3000
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith only [hLr]
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by linarith only [hLr]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this
  have hL100 : (L : ℝ) ^ 100 ≤ Real.sqrt (n : ℝ) := L_pow_100_le_sqrt_n hn
  have hL200_le_n : (L : ℝ) ^ 200 ≤ (n : ℝ) := by
    have hsq := pow_le_pow_left₀ (by positivity) hL100 2
    rw [Real.sq_sqrt hn_pos.le, ← pow_mul] at hsq
    exact hsq
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 100 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) ^ 100)]
    calc Real.sqrt (n : ℝ) * (L : ℝ) ^ 100
        ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left hL100 (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hsqrtL_le : Real.sqrt (n : ℝ) * (L : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 99 := by
    calc Real.sqrt (n : ℝ) * (L : ℝ)
        ≤ ((n : ℝ) / (L : ℝ) ^ 100) * (L : ℝ) := mul_le_mul_of_nonneg_right hsqrt_le hLpos.le
      _ = (n : ℝ) / (L : ℝ) ^ 99 := by field_simp [hLpos.ne']
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → (L : ℝ) ^ a ≤ (L : ℝ) ^ b := fun hab =>
    pow_le_pow_right₀ hL1 hab
  have hdiv_pow : ∀ {a b : ℕ}, a ≤ b → (n : ℝ) / (L : ℝ) ^ b ≤ (n : ℝ) / (L : ℝ) ^ a := fun hab =>
    div_le_div_of_nonneg_left hn_pos.le (by positivity) (hpow_mono hab)
  have hone_le_n200 : (1 : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 200 :=
    (one_le_div (by positivity : (0 : ℝ) < (L : ℝ) ^ 200)).mpr hL200_le_n
  have hdiv_le_self : ∀ {d : ℕ}, 0 < d → ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
    intro d hd
    rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]
    exact_mod_cast Nat.div_mul_le_self n d
  have hdiv_ge_sub : ∀ {d : ℕ}, 0 < d → (n : ℝ) / (d : ℝ) - 1 ≤ ((n / d : ℕ) : ℝ) := by
    intro d hd
    have hlt : n < (n / d + 1) * d := by
      have h1 := Nat.div_add_mod n d
      have h2 := Nat.mod_lt n hd
      nlinarith
    have hlt_r : (n : ℝ) < (((n / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
    have hdiv_lt : (n : ℝ) / (d : ℝ) < ((n / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ (Nat.cast_pos.mpr hd)).mpr hlt_r
    linarith only [hdiv_lt]
  have hs_hi : (s : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 2 := by
    have h := hdiv_le_self (d := L ^ 2) (by positivity); push_cast at h; exact h
  have hs_lo : (n : ℝ) / (L : ℝ) ^ 2 - 1 ≤ (s : ℝ) := by
    have h := hdiv_ge_sub (d := L ^ 2) (by positivity); push_cast at h; exact h
  have hk_hi : (k : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 8 := by
    have h := hdiv_le_self (d := L ^ 8) (by positivity); push_cast at h; exact h
  have hΔ_lo : (n : ℝ) / (L : ℝ) ^ 40 - 1 ≤ (Δ : ℝ) := by
    have h := hdiv_ge_sub (d := L ^ 40) (by positivity); push_cast at h; exact h
  have ht_hi : (t : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 50 := by
    have h := hdiv_le_self (d := L ^ 50) (by positivity); push_cast at h; exact h
  have ht_le_s : t ≤ s := Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) (by norm_num)) (by positivity)
  have hs_le_n3 : 3 * s ≤ n := by
    have h3 : 3 * (s : ℝ) ≤ (n : ℝ) := by
      have hL2 : (9 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hLr]
      have h1 : (n : ℝ) / (L : ℝ) ^ 2 ≤ (n : ℝ) / 9 :=
        div_le_div_of_nonneg_left hn_pos.le (by norm_num) hL2
      linarith only [hs_hi, h1]
    exact_mod_cast h3
  have ht_lt_n : t < n := by omega
  have hmE_le_nt : mE ≤ n - t := by omega
  have hL_le_2sqrt : (L : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 : (L : ℝ) ≤ (L : ℝ) ^ 100 := le_self_pow₀ hL1 (by norm_num)
    linarith only [h1, hL100]
  have hp_le_sn : p ≤ (s : ℝ) / (n : ℝ) := by
    have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht_lt_n)
    rw [div_le_div_iff₀ hnt_pos hn_pos]
    have hmE_r : (mE : ℝ) = (s : ℝ) - (t : ℝ) := Nat.cast_sub ht_le_s
    have hnt_r : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub ht_lt_n.le
    rw [hmE_r, hnt_r]
    have hsn : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show s ≤ n by omega)
    nlinarith only [hsn, show (0 : ℝ) ≤ (t : ℝ) from Nat.cast_nonneg t]
  have hp_hi : p ≤ 1 / (L : ℝ) ^ 2 := by
    calc p ≤ (s : ℝ) / (n : ℝ) := hp_le_sn
      _ ≤ ((n : ℝ) / (L : ℝ) ^ 2) / (n : ℝ) := div_le_div_of_nonneg_right hs_hi hn_pos.le
      _ = 1 / (L : ℝ) ^ 2 := by field_simp [hn_pos.ne']
  have hmE_lo : (9 / 10 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 2) ≤ (mE : ℝ) := by
    have hmE_r : (mE : ℝ) = (s : ℝ) - (t : ℝ) := Nat.cast_sub ht_le_s
    have h1 : (1 : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 2 / 20 := by
      have hL198 : (20 : ℝ) * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 200 := by
        have h1 : (20 : ℝ) ≤ (L : ℝ) ^ 198 := le_trans (by linarith only [hLr]) (le_self_pow₀ hL1 (by norm_num))
        calc (20 : ℝ) * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 198 * (L : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (L : ℝ) ^ 200 := by ring
      have := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 20 * (L : ℝ) ^ 2) hL198
      rw [div_mul_eq_div_div_swap] at this
      linarith only [hone_le_n200, this]
    have h2 : (n : ℝ) / (L : ℝ) ^ 50 ≤ (n : ℝ) / (L : ℝ) ^ 2 / 20 := by
      have hL48 : (20 : ℝ) * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 50 := by
        have h1 : (20 : ℝ) ≤ (L : ℝ) ^ 48 := le_trans (by linarith only [hLr]) (le_self_pow₀ hL1 (by norm_num))
        calc (20 : ℝ) * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 48 * (L : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (L : ℝ) ^ 50 := by ring
      have := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 20 * (L : ℝ) ^ 2) hL48
      rw [div_mul_eq_div_div_swap] at this
      exact this
    linarith only [hmE_r, hs_lo, ht_hi, h1, h2]
  have hp_lo : (9 / 10 : ℝ) / (L : ℝ) ^ 2 ≤ p := by
    have hnt_le : ((n - t : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n t
    have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht_lt_n)
    calc (9 / 10 : ℝ) / (L : ℝ) ^ 2
        = ((9 / 10 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 2)) / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ (mE : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hmE_lo hn_pos.le
      _ ≤ (mE : ℝ) / ((n - t : ℕ) : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hnt_pos hnt_le
  have hdbar_lo : (1 / 2 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6) ≤ dbar := by
    have hp3 : (1 / 2 : ℝ) / (L : ℝ) ^ 6 ≤ p ^ 3 := by
      calc (1 / 2 : ℝ) / (L : ℝ) ^ 6
          ≤ ((9 / 10 : ℝ) / (L : ℝ) ^ 2) ^ 3 := by
            rw [div_pow, ← pow_mul]
            exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ p ^ 3 := pow_le_pow_left₀ (by positivity) hp_lo 3
    calc (1 / 2 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6)
        = (n : ℝ) * ((1 / 2 : ℝ) / (L : ℝ) ^ 6) := by ring
      _ ≤ (n : ℝ) * p ^ 3 := mul_le_mul_of_nonneg_left hp3 hn_pos.le
  have hdbar_hi : dbar ≤ (n : ℝ) / (L : ℝ) ^ 6 := by
    have hp0 : 0 ≤ p := le_trans (by positivity) hp_lo
    have hp3 : p ^ 3 ≤ 1 / (L : ℝ) ^ 6 := by
      calc p ^ 3 ≤ (1 / (L : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ hp0 hp_hi 3
        _ = 1 / (L : ℝ) ^ 6 := by rw [div_pow, one_pow, ← pow_mul]
    calc dbar = (n : ℝ) * p ^ 3 := rfl
      _ ≤ (n : ℝ) * (1 / (L : ℝ) ^ 6) := mul_le_mul_of_nonneg_left hp3 hn_pos.le
      _ = (n : ℝ) / (L : ℝ) ^ 6 := by ring
  have hδE_hi : δE ≤ 4 * ((n : ℝ) / (L : ℝ) ^ 50) := by
    have h4 : 4 * (Real.sqrt (n : ℝ) * (L : ℝ)) ≤ (n : ℝ) / (L : ℝ) ^ 50 := by
      have hL49 : (4 : ℝ) * (L : ℝ) ^ 50 ≤ (L : ℝ) ^ 99 := by
        have h1 : (4 : ℝ) ≤ (L : ℝ) ^ 49 := le_trans (by linarith only [hLr]) (le_self_pow₀ hL1 (by norm_num))
        calc (4 : ℝ) * (L : ℝ) ^ 50 ≤ (L : ℝ) ^ 49 * (L : ℝ) ^ 50 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (L : ℝ) ^ 99 := by ring
      have hdiv := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 4 * (L : ℝ) ^ 50) hL49
      have hmul : 4 * ((n : ℝ) / (L : ℝ) ^ 99) ≤ (n : ℝ) / (L : ℝ) ^ 50 := by
        rw [div_mul_eq_div_div_swap] at hdiv
        linarith only [hdiv]
      linarith only [hsqrtL_le, hmul]
    show 3 * (t : ℝ) + 4 * Real.sqrt (n : ℝ) * (L : ℝ) ≤ 4 * ((n : ℝ) / (L : ℝ) ^ 50)
    linarith only [ht_hi, h4]
  have hcdev_hi : cdev ≤ 6 * ((n : ℝ) / (L : ℝ) ^ 50) := by
    have h10 : 10 * (Real.sqrt (n : ℝ) * (L : ℝ)) ≤ (n : ℝ) / (L : ℝ) ^ 50 := by
      have hL49 : (10 : ℝ) * (L : ℝ) ^ 50 ≤ (L : ℝ) ^ 99 := by
        have h1 : (10 : ℝ) ≤ (L : ℝ) ^ 49 := le_trans (by linarith only [hLr]) (le_self_pow₀ hL1 (by norm_num))
        calc (10 : ℝ) * (L : ℝ) ^ 50 ≤ (L : ℝ) ^ 49 * (L : ℝ) ^ 50 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (L : ℝ) ^ 99 := by ring
      have hdiv := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 10 * (L : ℝ) ^ 50) hL49
      have hmul : 10 * ((n : ℝ) / (L : ℝ) ^ 99) ≤ (n : ℝ) / (L : ℝ) ^ 50 := by
        rw [div_mul_eq_div_div_swap] at hdiv
        linarith only [hdiv]
      linarith only [hsqrtL_le, hmul]
    show 5 * (t : ℝ) + 10 * Real.sqrt (n : ℝ) * (L : ℝ) ≤ 6 * ((n : ℝ) / (L : ℝ) ^ 50)
    linarith only [ht_hi, h10]
  have hδE_le_12 : δE ≤ (n : ℝ) / (L : ℝ) ^ 12 := by
    have hL38 : (4 : ℝ) * (L : ℝ) ^ 12 ≤ (L : ℝ) ^ 50 := by
      have h1 : (4 : ℝ) ≤ (L : ℝ) ^ 38 := le_trans (by linarith only [hLr]) (le_self_pow₀ hL1 (by norm_num))
      calc (4 : ℝ) * (L : ℝ) ^ 12 ≤ (L : ℝ) ^ 38 * (L : ℝ) ^ 12 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (L : ℝ) ^ 50 := by ring
    have hdiv := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 4 * (L : ℝ) ^ 12) hL38
    rw [div_mul_eq_div_div_swap] at hdiv
    linarith only [hδE_hi, hdiv]
  have hδE_le_8 : δE ≤ (n : ℝ) / (L : ℝ) ^ 8 :=
    le_trans hδE_le_12 (hdiv_pow (by norm_num))
  have houter : δE + 1 ≤ (Δ : ℝ) := by
    have h1 : 4 * ((n : ℝ) / (L : ℝ) ^ 50) ≤ (n : ℝ) / (L : ℝ) ^ 40 / 2 := by
      have hL10 : (8 : ℝ) * (L : ℝ) ^ 40 ≤ (L : ℝ) ^ 50 := by
        have h1 : (8 : ℝ) ≤ (L : ℝ) ^ 10 := le_trans (by linarith only [hLr]) (le_self_pow₀ hL1 (by norm_num))
        calc (8 : ℝ) * (L : ℝ) ^ 40 ≤ (L : ℝ) ^ 10 * (L : ℝ) ^ 40 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (L : ℝ) ^ 50 := by ring
      have hdiv := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 8 * (L : ℝ) ^ 40) hL10
      rw [div_mul_eq_div_div_swap] at hdiv
      linarith only [hdiv]
    have h2 : (2 : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 40 / 2 := by
      have hL160 : (4 : ℝ) * (L : ℝ) ^ 40 ≤ (L : ℝ) ^ 200 := by
        have h1 : (4 : ℝ) ≤ (L : ℝ) ^ 160 := le_trans (by linarith only [hLr]) (le_self_pow₀ hL1 (by norm_num))
        calc (4 : ℝ) * (L : ℝ) ^ 40 ≤ (L : ℝ) ^ 160 * (L : ℝ) ^ 40 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (L : ℝ) ^ 200 := by ring
      have hdiv := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 4 * (L : ℝ) ^ 40) hL160
      rw [div_mul_eq_div_div_swap] at hdiv
      linarith only [hone_le_n200, hdiv]
    linarith only [hδE_hi, h1, h2, hΔ_lo]
  have hL2_ge : (1000000 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hLr]
  have hn8_le_n6 : (n : ℝ) / (L : ℝ) ^ 8 ≤ ((n : ℝ) / (L : ℝ) ^ 6) / 1000000 := by
    have hL8 : (1000000 : ℝ) * (L : ℝ) ^ 6 ≤ (L : ℝ) ^ 8 := by
      calc (1000000 : ℝ) * (L : ℝ) ^ 6 ≤ (L : ℝ) ^ 2 * (L : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right hL2_ge (by positivity)
        _ = (L : ℝ) ^ 8 := by ring
    have hdiv := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 1000000 * (L : ℝ) ^ 6) hL8
    rwa [div_mul_eq_div_div_swap] at hdiv
  have hdmin_lo : (1 / 3 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6) ≤ dbar - δE - 9 * (k : ℝ) := by
    linarith only [hdbar_lo, hδE_le_8, hk_hi, hn8_le_n6]
  have hdmax_hi : dbar + δE ≤ 2 * ((n : ℝ) / (L : ℝ) ^ 6) := by
    have hn6_pos : (0 : ℝ) < (n : ℝ) / (L : ℝ) ^ 6 := by positivity
    linarith only [hdbar_hi, hδE_le_8, hn8_le_n6, hn6_pos]
  have hdmin_pos : 0 < dbar - δE - 9 * (k : ℝ) := by
    have hpos : (0 : ℝ) < (1 / 3 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6) := by positivity
    linarith only [hdmin_lo, hpos]
  have hcov : 12 * (k : ℝ) ≤ dbar - δE := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith only [hdmin_lo, hk_hi, hn8_le_n6, hk0]
  have hwmax : 3 / (2 * (dbar - δE - 9 * (k : ℝ))) ≤ (L : ℝ) ^ 7 / (n : ℝ) := by
    calc 3 / (2 * (dbar - δE - 9 * (k : ℝ)))
        ≤ 3 / (2 * ((1 / 3 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6))) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hdmin_lo])
      _ = (9 / 2 : ℝ) * ((L : ℝ) ^ 6 / (n : ℝ)) := by field_simp [hn_pos.ne', hLpos.ne']; ring
      _ ≤ (L : ℝ) * ((L : ℝ) ^ 6 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hLr]) (by positivity)
      _ = (L : ℝ) ^ 7 / (n : ℝ) := by ring
  have hcoerc : 3 * Real.sqrt ((dbar + δE) + (mE : ℝ) * cdev) + 18 * (k : ℝ) +
      4 * (2 * δE + 9 * (k : ℝ)) ≤ (dbar - δE - 9 * (k : ℝ)) / 2 := by
    have hrad : (dbar + δE) + (mE : ℝ) * cdev ≤ (3 * ((n : ℝ) / (L : ℝ) ^ 26)) ^ 2 := by
      have hmE_hi : (mE : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 2 := by
        have : mE ≤ s := Nat.sub_le s t
        exact le_trans (by exact_mod_cast this) hs_hi
      have hterm2 : (mE : ℝ) * cdev ≤ 6 * ((n : ℝ) ^ 2 / (L : ℝ) ^ 52) := by
        calc (mE : ℝ) * cdev ≤ ((n : ℝ) / (L : ℝ) ^ 2) * (6 * ((n : ℝ) / (L : ℝ) ^ 50)) :=
              mul_le_mul hmE_hi hcdev_hi (by positivity) (by positivity)
          _ = 6 * ((n : ℝ) ^ 2 / (L : ℝ) ^ 52) := by ring
      have hterm1 : dbar + δE ≤ 2 * ((n : ℝ) ^ 2 / (L : ℝ) ^ 52) := by
        have hL46 : (L : ℝ) ^ 46 ≤ (n : ℝ) := le_trans (hpow_mono (by norm_num)) hL200_le_n
        have h1 : (n : ℝ) / (L : ℝ) ^ 6 ≤ (n : ℝ) ^ 2 / (L : ℝ) ^ 52 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc (n : ℝ) * (L : ℝ) ^ 52 = (n : ℝ) * (L : ℝ) ^ 46 * (L : ℝ) ^ 6 := by ring
            _ ≤ (n : ℝ) * (n : ℝ) * (L : ℝ) ^ 6 := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_left hL46 hn_pos.le
            _ = (n : ℝ) ^ 2 * (L : ℝ) ^ 6 := by ring
        linarith only [hdmax_hi, h1]
      have hsq : (3 * ((n : ℝ) / (L : ℝ) ^ 26)) ^ 2 = 9 * ((n : ℝ) ^ 2 / (L : ℝ) ^ 52) := by ring
      have hnn : 0 ≤ (n : ℝ) ^ 2 / (L : ℝ) ^ 52 := by positivity
      linarith only [hterm1, hterm2, hsq, hnn]
    have hsqrt_rad : 3 * Real.sqrt ((dbar + δE) + (mE : ℝ) * cdev) ≤ 9 * ((n : ℝ) / (L : ℝ) ^ 8) := by
      calc 3 * Real.sqrt ((dbar + δE) + (mE : ℝ) * cdev)
          ≤ 3 * Real.sqrt ((3 * ((n : ℝ) / (L : ℝ) ^ 26)) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (by norm_num)
        _ = 3 * (3 * ((n : ℝ) / (L : ℝ) ^ 26)) := by rw [Real.sqrt_sq (by positivity)]
        _ = 9 * ((n : ℝ) / (L : ℝ) ^ 26) := by ring
        _ ≤ 9 * ((n : ℝ) / (L : ℝ) ^ 8) :=
            mul_le_mul_of_nonneg_left (hdiv_pow (by norm_num)) (by norm_num)
    linarith only [hsqrt_rad, hk_hi, hδE_le_8, hn8_le_n6, hdmin_lo]
  refine ⟨ht_lt_n, hmE_le_nt, ht_le_s, hs_le_n3, hLpos, hL_le_2sqrt,
    by linarith only [hp_le_sn], houter, hcov, hdmin_pos, hwmax, hcoerc, ?_⟩
  intro mS hmS
  have hmS_hi : (mS : ℝ) ≤ 3 * ((n : ℝ) / (L : ℝ) ^ 8) := by
    have : (mS : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hmS
    linarith only [this, hk_hi]
  have hmX_lo : (1 / 2 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 2) ≤ (mE : ℝ) - (mS : ℝ) := by
    have h3 : 3 * ((n : ℝ) / (L : ℝ) ^ 8) ≤ (1 / 10 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 2) := by
      have hL6 : (30 : ℝ) * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 8 := by
        have h1 : (30 : ℝ) ≤ (L : ℝ) ^ 6 := le_trans (by linarith only [hLr]) (le_self_pow₀ hL1 (by norm_num))
        calc (30 : ℝ) * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 6 * (L : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (L : ℝ) ^ 8 := by ring
      have hdiv := div_le_div_of_nonneg_left hn_pos.le (by positivity : (0 : ℝ) < 30 * (L : ℝ) ^ 2) hL6
      rw [div_mul_eq_div_div_swap] at hdiv
      linarith only [hdiv]
    linarith only [hmE_lo, hmS_hi, h3]
  have hmX_pos_r : (0 : ℝ) < (mE : ℝ) - (mS : ℝ) := by
    have : (0 : ℝ) < (1 / 2 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 2) := by positivity
    linarith only [hmX_lo, this]
  have hmS_lt_mE : mS < mE := by
    have : (mS : ℝ) < (mE : ℝ) := by linarith only [hmX_pos_r]
    exact_mod_cast this
  refine ⟨Nat.sub_pos_of_lt hmS_lt_mE, ?_⟩
  have hmX_cast : ((mE - mS : ℕ) : ℝ) = (mE : ℝ) - (mS : ℝ) := Nat.cast_sub hmS_lt_mE.le
  rw [hmX_cast]
  have hmE_hi : (mE : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 2 := by
    have : mE ≤ s := Nat.sub_le s t
    exact le_trans (by exact_mod_cast this) hs_hi
  have h9kd_div : 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ)) ≤ 36 * ((n : ℝ) / (L : ℝ) ^ 12) := by
    have hnum : 9 * (k : ℝ) * (dbar + δE) ≤ 18 * ((n : ℝ) ^ 2 / (L : ℝ) ^ 14) := by
      have h1 : (k : ℝ) * (dbar + δE) ≤ ((n : ℝ) / (L : ℝ) ^ 8) * (2 * ((n : ℝ) / (L : ℝ) ^ 6)) :=
        mul_le_mul hk_hi hdmax_hi (by positivity) (by positivity)
      have h2 : 9 * (((n : ℝ) / (L : ℝ) ^ 8) * (2 * ((n : ℝ) / (L : ℝ) ^ 6))) =
          18 * ((n : ℝ) ^ 2 / (L : ℝ) ^ 14) := by ring
      linarith only [h1, h2]
    calc 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ))
        ≤ (18 * ((n : ℝ) ^ 2 / (L : ℝ) ^ 14)) / ((1 / 2 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 2)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hmX_lo
      _ = 36 * ((n : ℝ) / (L : ℝ) ^ 12) := by field_simp [hn_pos.ne', hLpos.ne']; ring
  have hSeps_le : 3 * (4 * (mE : ℝ) * δE ^ 2 +
      4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ))) ^ 2 +
      324 * (k : ℝ) ^ 2 * (dbar + δE)) ≤ (150 * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 11)) ^ 2 := by
    have hT1 : 4 * (mE : ℝ) * δE ^ 2 ≤ 4 * ((n : ℝ) ^ 3 / (L : ℝ) ^ 22) := by
      have h1 : δE ^ 2 ≤ ((n : ℝ) / (L : ℝ) ^ 12) ^ 2 := pow_le_pow_left₀ (by positivity) hδE_le_12 2
      have h2 : 4 * (mE : ℝ) * δE ^ 2 ≤ 4 * ((n : ℝ) / (L : ℝ) ^ 2) * ((n : ℝ) / (L : ℝ) ^ 12) ^ 2 := by
        apply mul_le_mul (by linarith only [hmE_hi]) h1 (sq_nonneg _) (by positivity)
      have h3 : 4 * ((n : ℝ) / (L : ℝ) ^ 2) * ((n : ℝ) / (L : ℝ) ^ 12) ^ 2 = 4 * ((n : ℝ) ^ 3 / (L : ℝ) ^ 26) := by ring
      have h4 : (n : ℝ) ^ 3 / (L : ℝ) ^ 26 ≤ (n : ℝ) ^ 3 / (L : ℝ) ^ 22 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hpow_mono (by norm_num))
      linarith only [h2, h3, h4]
    have hT2 : 4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ))) ^ 2 ≤
        5476 * ((n : ℝ) ^ 3 / (L : ℝ) ^ 22) := by
      have hsum37 : δE + 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ)) ≤ 37 * ((n : ℝ) / (L : ℝ) ^ 12) := by
        linarith only [hδE_le_12, h9kd_div]
      have h1 : (δE + 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ))) ^ 2 ≤
          (37 * ((n : ℝ) / (L : ℝ) ^ 12)) ^ 2 := pow_le_pow_left₀ (by positivity) hsum37 2
      have h2 : 4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ))) ^ 2 ≤
          4 * ((n : ℝ) / (L : ℝ) ^ 2) * (37 * ((n : ℝ) / (L : ℝ) ^ 12)) ^ 2 :=
        mul_le_mul (by linarith only [hmE_hi]) h1 (sq_nonneg _) (by positivity)
      have h3 : 4 * ((n : ℝ) / (L : ℝ) ^ 2) * (37 * ((n : ℝ) / (L : ℝ) ^ 12)) ^ 2 =
          5476 * ((n : ℝ) ^ 3 / (L : ℝ) ^ 26) := by ring
      have h4 : (n : ℝ) ^ 3 / (L : ℝ) ^ 26 ≤ (n : ℝ) ^ 3 / (L : ℝ) ^ 22 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hpow_mono (by norm_num))
      linarith only [h2, h3, h4]
    have hT3 : 324 * (k : ℝ) ^ 2 * (dbar + δE) ≤ 648 * ((n : ℝ) ^ 3 / (L : ℝ) ^ 22) := by
      have h1 : (k : ℝ) ^ 2 ≤ ((n : ℝ) / (L : ℝ) ^ 8) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_hi 2
      have h2 : 324 * (k : ℝ) ^ 2 * (dbar + δE) ≤
          324 * ((n : ℝ) / (L : ℝ) ^ 8) ^ 2 * (2 * ((n : ℝ) / (L : ℝ) ^ 6)) :=
        mul_le_mul (by linarith only [h1]) hdmax_hi (by positivity) (by positivity)
      have h3 : 324 * ((n : ℝ) / (L : ℝ) ^ 8) ^ 2 * (2 * ((n : ℝ) / (L : ℝ) ^ 6)) =
          648 * ((n : ℝ) ^ 3 / (L : ℝ) ^ 22) := by ring
      linarith only [h2, h3]
    have hsq_rhs : (150 * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 11)) ^ 2 =
        22500 * ((n : ℝ) ^ 3 / (L : ℝ) ^ 22) := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
    have hnn : 0 ≤ (n : ℝ) ^ 3 / (L : ℝ) ^ 22 := by positivity
    linarith only [hT1, hT2, hT3, hsq_rhs, hnn]
  have htermA : (2 * δE + 9 * (k : ℝ)) / (dbar - δE - 9 * (k : ℝ)) ≤ 33 / (L : ℝ) ^ 2 := by
    have hnum : 2 * δE + 9 * (k : ℝ) ≤ 11 * ((n : ℝ) / (L : ℝ) ^ 8) := by
      linarith only [hδE_le_8, hk_hi]
    calc (2 * δE + 9 * (k : ℝ)) / (dbar - δE - 9 * (k : ℝ))
        ≤ (11 * ((n : ℝ) / (L : ℝ) ^ 8)) / ((1 / 3 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hdmin_lo
      _ = 33 / (L : ℝ) ^ 2 := by field_simp [hn_pos.ne', hLpos.ne']; ring
  have hden_lo : (1 / 8 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 9) ≤
      (dbar - δE - 9 * (k : ℝ)) * Real.sqrt (dbar - δE - 9 * (k : ℝ)) := by
    have h14 : (1 / 4 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6) ≤ dbar - δE - 9 * (k : ℝ) := by
      have hpos : 0 ≤ (n : ℝ) / (L : ℝ) ^ 6 := by positivity
      linarith only [hdmin_lo, hpos]
    have hsq14 : (1 / 2 : ℝ) * (Real.sqrt (n : ℝ) / (L : ℝ) ^ 3) ≤ Real.sqrt (dbar - δE - 9 * (k : ℝ)) := by
      have heq : (1 / 4 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6) = ((1 / 2 : ℝ) * (Real.sqrt (n : ℝ) / (L : ℝ) ^ 3)) ^ 2 := by
        rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hn_pos.le]; ring
      rw [heq] at h14
      calc (1 / 2 : ℝ) * (Real.sqrt (n : ℝ) / (L : ℝ) ^ 3)
          = Real.sqrt (((1 / 2 : ℝ) * (Real.sqrt (n : ℝ) / (L : ℝ) ^ 3)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (dbar - δE - 9 * (k : ℝ)) := Real.sqrt_le_sqrt h14
    calc (1 / 8 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 9)
        = ((1 / 4 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6)) * ((1 / 2 : ℝ) * (Real.sqrt (n : ℝ) / (L : ℝ) ^ 3)) := by ring
      _ ≤ (dbar - δE - 9 * (k : ℝ)) * Real.sqrt (dbar - δE - 9 * (k : ℝ)) :=
          mul_le_mul h14 hsq14 (by positivity) hdmin_pos.le
  have htermB : (6 / ((dbar - δE - 9 * (k : ℝ)) * Real.sqrt (dbar - δE - 9 * (k : ℝ)))) *
      Real.sqrt (3 * (4 * (mE : ℝ) * δE ^ 2 +
        4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ))) ^ 2 +
        324 * (k : ℝ) ^ 2 * (dbar + δE))) ≤ 7200 / (L : ℝ) ^ 2 := by
    have hsqrt_le_150 : Real.sqrt (3 * (4 * (mE : ℝ) * δE ^ 2 +
        4 * (mE : ℝ) * (δE + 9 * (k : ℝ) * (dbar + δE) / ((mE : ℝ) - (mS : ℝ))) ^ 2 +
        324 * (k : ℝ) ^ 2 * (dbar + δE))) ≤ 150 * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 11) := by
      calc _ ≤ Real.sqrt ((150 * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 11)) ^ 2) := Real.sqrt_le_sqrt hSeps_le
        _ = 150 * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 11) := Real.sqrt_sq (by positivity)
    have h6_le : 6 / ((dbar - δE - 9 * (k : ℝ)) * Real.sqrt (dbar - δE - 9 * (k : ℝ))) ≤
        6 / ((1 / 8 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 9)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_lo
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    calc _ ≤ (6 / ((1 / 8 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 9))) *
            (150 * ((n : ℝ) * Real.sqrt (n : ℝ) / (L : ℝ) ^ 11)) :=
          mul_le_mul h6_le hsqrt_le_150 (Real.sqrt_nonneg _) (by positivity)
      _ = 7200 / (L : ℝ) ^ 2 := by field_simp [hn_pos.ne', hsn_pos.ne', hLpos.ne']; ring
  have hrhs_lo : (1 / 48 : ℝ) ≤ (dbar - δE - 9 * (k : ℝ)) / (8 * (dbar + δE)) := by
    calc (1 / 48 : ℝ)
        = ((1 / 3 : ℝ) * ((n : ℝ) / (L : ℝ) ^ 6)) / (8 * (2 * ((n : ℝ) / (L : ℝ) ^ 6))) := by
          field_simp [hn_pos.ne', hLpos.ne']; ring
      _ ≤ (dbar - δE - 9 * (k : ℝ)) / (8 * (dbar + δE)) :=
          div_le_div₀ (by positivity) hdmin_lo (by positivity) (by linarith only [hdmax_hi])
  have hsum_lt : 33 / (L : ℝ) ^ 2 + 7200 / (L : ℝ) ^ 2 ≤ 1 / 48 := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 48)]
    linarith only [hL2_ge]
  linarith only [htermA, htermB, hsum_lt, hrhs_lo]

end RandomReserve

private theorem fractional : FractionalReserve := by
  open Green97 RandomReserve in
  have hmod : ∀ᶠ n : ℕ in toroidalDegrees, n % 6 = 1 ∨ n % 6 = 5 :=
    Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h => h)
  have hge : ∀ᶠ n : ℕ in toroidalDegrees, 2 ^ 3000 ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop (2 ^ 3000))
  filter_upwards [hmod, hge] with n hmodn hn
  dsimp only
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have : NeZero n := ⟨by omega⟩
  have hodd : Odd n := by rcases hmodn with h | h <;> exact ⟨n / 2, by omega⟩
  set L := Nat.log 2 n
  set s := n / L ^ 2
  set k := n / L ^ 8
  set Δ := n / L ^ 40
  set t := n / L ^ 50
  set mE := s - t
  let dm : Fin n × Fin n → ZMod n := fun p => (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp : Fin n × Fin n → ZMod n := fun p => (p.2.val : ZMod n) + (p.1.val : ZMod n)
  intro B1 B2 B3 B4 hB1 hB2 hB3 hB4
  let e := finToZMod n
  let B : Fin 4 → Finset (ZMod n) := fun i =>
    match i with
    | ⟨0, _⟩ => B1.map e.toEmbedding
    | ⟨1, _⟩ => B2.map e.toEmbedding
    | ⟨2, _⟩ => B3
    | ⟨3, _⟩ => B4
  have hBcard : ∀ i : Fin 4, (B i).card = t := by
    intro i; fin_cases i
    · simp [B, hB1]
    · simp [B, hB2]
    · exact hB3
    · exact hB4
  rcases asymp_params_ok hn with
    ⟨ht_lt, hmE_le, ht_le_s, h3s_le, hLpos, hL_le_2sqrt, h1p_ge, houter, hcov,
     hdmin_pos, hwmax, hcoerc, hhy_all⟩
  have hunion := union_bound_lt_one hn
  rcases exists_quasirandom_outer_reserve hodd B hBcard ht_lt hmE_le hLpos hL_le_2sqrt hunion with
    ⟨E, hEdisj, hEcard, hEout, hEin, hEcodeg⟩
  set p : ℝ := (mE : ℝ) / ((n - t : ℕ) : ℝ)
  set dbar : ℝ := (n : ℝ) * p ^ 3
  set δE : ℝ := 3 * (t : ℝ) + 4 * Real.sqrt (n : ℝ) * (L : ℝ)
  set μ_c : ℝ := (n : ℝ) * p ^ 5
  set cdev : ℝ := 5 * (t : ℝ) + 10 * Real.sqrt (n : ℝ) * (L : ℝ)
  let E1 : Finset (Fin n) := (E 0).map e.symm.toEmbedding
  let E2 : Finset (Fin n) := (E 1).map e.symm.toEmbedding
  let E3 : Finset (ZMod n) := E 2
  let E4 : Finset (ZMod n) := E 3
  let D : ℕ := Nat.floor ((n : ℝ) * (1 - p) ^ 3)
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp1 : p ≤ 1 := (div_le_one (Nat.cast_pos.mpr (Nat.sub_pos_of_lt ht_lt))).mpr (by exact_mod_cast hmE_le)
  have hD_lo : n - 3 * s ≤ D := by
    refine Nat.le_floor ?_
    have hsn : (3 * s : ℕ) ≤ n := h3s_le
    rw [Nat.cast_sub hsn, Nat.cast_mul, Nat.cast_ofNat]
    have h1p3 : 1 - 3 * p ≤ (1 - p) ^ 3 := by nlinarith only [hp0, hp1, sq_nonneg p]
    have hps : p ≤ (s : ℝ) / (n : ℝ) := by linarith only [h1p_ge]
    have hnp_le : (n : ℝ) * p ≤ (s : ℝ) := (le_div_iff₀' (Nat.cast_pos.mpr hn_pos)).mp hps
    have hmul : (n : ℝ) * (1 - 3 * p) ≤ (n : ℝ) * (1 - p) ^ 3 :=
      mul_le_mul_of_nonneg_left h1p3 (Nat.cast_nonneg n)
    linarith only [hmul, hnp_le]
  have hD_hi : D ≤ n := by
    refine Nat.floor_le_of_le ?_
    have h1p3 : (1 - p) ^ 3 ≤ 1 := by
      calc (1 - p) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (by linarith only [hp1]) (by linarith only [hp0]) 3
        _ = 1 := one_pow 3
    have hmul : (n : ℝ) * (1 - p) ^ 3 ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left h1p3 (Nat.cast_nonneg n)
    linarith only [hmul]
  have hD_close : |(D : ℝ) - (n : ℝ) * (1 - p) ^ 3| ≤ 1 := by
    have hnn : 0 ≤ (n : ℝ) * (1 - p) ^ 3 := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (by linarith only [hp1]) 3)
    have h1 := Nat.floor_le hnn
    have h2 := Nat.lt_floor_add_one ((n : ℝ) * (1 - p) ^ 3)
    rw [abs_le]; exact ⟨by linarith only [h2], by linarith only [h1]⟩
  have hmem_E1 : ∀ x : Fin n, x ∈ E1 ↔ e x ∈ E 0 := by
    intro x; simp only [E1, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨z, hz, hzx⟩ => by rw [← hzx, Equiv.apply_symm_apply]; exact hz,
           fun hx => ⟨e x, hx, Equiv.symm_apply_apply e x⟩⟩
  have hmem_E2 : ∀ x : Fin n, x ∈ E2 ↔ e x ∈ E 1 := by
    intro x; simp only [E2, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨z, hz, hzx⟩ => by rw [← hzx, Equiv.apply_symm_apply]; exact hz,
           fun hx => ⟨e x, hx, Equiv.symm_apply_apply e x⟩⟩
  have hmem_B1 : ∀ x : Fin n, x ∈ B1 ↔ e x ∈ B 0 := by
    intro x; simp only [B, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => by rwa [← e.injective hyx]⟩
  have hmem_B2 : ∀ x : Fin n, x ∈ B2 ↔ e x ∈ B 1 := by
    intro x; simp only [B, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => by rwa [← e.injective hyx]⟩
  have hdisj1 : Disjoint E1 B1 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact Finset.disjoint_left.mp (hEdisj 0) ((hmem_E1 x).mp hx1) ((hmem_B1 x).mp hx2)
  have hdisj2 : Disjoint E2 B2 := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact Finset.disjoint_left.mp (hEdisj 1) ((hmem_E2 x).mp hx1) ((hmem_B2 x).mp hx2)
  have hok_of_abs : ∀ d : ℕ, |(d : ℝ) - (n : ℝ) * (1 - p) ^ 3| ≤ δE → D ≤ d + Δ ∧ d ≤ D + Δ := by
    intro d hd
    have htri : |(d : ℝ) - (D : ℝ)| ≤ δE + 1 := by
      have := abs_add_le ((d : ℝ) - (n : ℝ) * (1 - p) ^ 3) ((n : ℝ) * (1 - p) ^ 3 - (D : ℝ))
      rw [abs_sub_comm ((n : ℝ) * (1 - p) ^ 3) (D : ℝ)] at this
      simp only [sub_add_sub_cancel] at this
      linarith only [this, hd, hD_close]
    have hab := abs_le.mp htri
    have h1 : (D : ℝ) ≤ (d : ℝ) + (Δ : ℝ) := by linarith only [hab.1, houter]
    have h2 : (d : ℝ) ≤ (D : ℝ) + (Δ : ℝ) := by linarith only [hab.2, houter]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hcov_of_abs : ∀ d : ℕ, |(d : ℝ) - dbar| ≤ δE → 12 * k ≤ d := by
    intro d hd
    have hab := abs_le.mp hd
    have h1 : 12 * (k : ℝ) ≤ (d : ℝ) := by linarith only [hab.1, hcov]
    exact_mod_cast h1
  have hpi_eq : ∀ q : Fin n × Fin n,
      pi n 0 (e q.1, e q.2) = e q.1 ∧ pi n 1 (e q.1, e q.2) = e q.2 ∧
      pi n 2 (e q.1, e q.2) = dm q ∧ pi n 3 (e q.1, e q.2) = dp q := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  let eProd : (Fin n × Fin n) ≃ (ZMod n × ZMod n) := Equiv.prodCongr e e
  refine ⟨E1, E2, E1, E2, E3, E4, E3, E4, D,
    hdisj1, hdisj2, hEdisj 2, hEdisj 3,
    Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl,
    by simp only [E1, Finset.card_map, hEcard 0]; rfl,
    by simp only [E2, Finset.card_map, hEcard 1]; rfl,
    hEcard 2, hEcard 3,
    hD_lo, hD_hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    apply hok_of_abs
    have hcard_eq : (Finset.univ.filter fun c : Fin n =>
        r ∉ E1 ∪ B1 ∧ c ∉ E2 ∪ B2 ∧ dm (r, c) ∉ E3 ∪ B3 ∧ dp (r, c) ∉ E4 ∪ B4).card =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n 0 q = e r ∧ ∀ j : Fin 4, j ≠ 0 → pi n j q ∉ E j ∪ B j).card := by
      refine Finset.card_bij (fun c _ => (e r, e c)) ?_ ?_ ?_
      · intro c hc
        rcases (Finset.mem_filter.mp hc).2 with ⟨_, hc2, hcm, hcp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun j hj => ?_⟩
        fin_cases j
        · exact absurd rfl hj
        · change e c ∉ E 1 ∪ B 1
          simpa only [Finset.mem_union, not_or, hmem_E2, hmem_B2] using hc2
        · exact hcm
        · exact hcp
      · intro c1 _ c2 _ hEq; exact e.injective (congrArg Prod.snd hEq)
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hq0, hqrest⟩
        refine ⟨e.symm q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, ?_, ?_, ?_⟩,
          Prod.ext hq0.symm (Equiv.apply_symm_apply e q.2)⟩
        · have h1 := hqrest 1 (by decide)
          simpa only [Finset.mem_union, not_or, pi, hmem_E2, hmem_B2, Equiv.apply_symm_apply] using h1
        · have h2 := hqrest 2 (by decide)
          have hdm : dm (r, e.symm q.2) = pi n 2 q := by
            change e (e.symm q.2) - e r = q.2 - q.1
            rw [Equiv.apply_symm_apply, ← hq0]; rfl
          rwa [hdm]
        · have h3 := hqrest 3 (by decide)
          have hdp : dp (r, e.symm q.2) = pi n 3 q := by
            change e (e.symm q.2) + e r = q.2 + q.1
            rw [Equiv.apply_symm_apply, ← hq0]; rfl
          rwa [hdp]
    rw [hcard_eq]; exact hEout 0 (e r)
  · intro c hc
    apply hok_of_abs
    have hcard_eq : (Finset.univ.filter fun r : Fin n =>
        r ∉ E1 ∪ B1 ∧ c ∉ E2 ∪ B2 ∧ dm (r, c) ∉ E3 ∪ B3 ∧ dp (r, c) ∉ E4 ∪ B4).card =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n 1 q = e c ∧ ∀ j : Fin 4, j ≠ 1 → pi n j q ∉ E j ∪ B j).card := by
      refine Finset.card_bij (fun r _ => (e r, e c)) ?_ ?_ ?_
      · intro r hr
        rcases (Finset.mem_filter.mp hr).2 with ⟨hr1, _, hrm, hrp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun j hj => ?_⟩
        fin_cases j
        · change e r ∉ E 0 ∪ B 0
          simpa only [Finset.mem_union, not_or, hmem_E1, hmem_B1] using hr1
        · exact absurd rfl hj
        · exact hrm
        · exact hrp
      · intro r1 _ r2 _ hEq; exact e.injective (congrArg Prod.fst hEq)
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hq1, hqrest⟩
        refine ⟨e.symm q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hc, ?_, ?_⟩,
          Prod.ext (Equiv.apply_symm_apply e q.1) hq1.symm⟩
        · have h0 := hqrest 0 (by decide)
          simpa only [Finset.mem_union, not_or, pi, hmem_E1, hmem_B1, Equiv.apply_symm_apply] using h0
        · have h2 := hqrest 2 (by decide)
          have hdm : dm (e.symm q.1, c) = pi n 2 q := by
            change e c - e (e.symm q.1) = q.2 - q.1
            rw [Equiv.apply_symm_apply, ← hq1]; rfl
          rwa [hdm]
        · have h3 := hqrest 3 (by decide)
          have hdp : dp (e.symm q.1, c) = pi n 3 q := by
            change e c + e (e.symm q.1) = q.2 + q.1
            rw [Equiv.apply_symm_apply, ← hq1]; rfl
          rwa [hdp]
    rw [hcard_eq]; exact hEout 1 (e c)
  · intro m hm
    apply hok_of_abs
    have hcard_eq : (Finset.univ.filter fun q : Fin n × Fin n =>
        (q.1 ∉ E1 ∪ B1 ∧ q.2 ∉ E2 ∪ B2 ∧ dm q ∉ E3 ∪ B3 ∧ dp q ∉ E4 ∪ B4) ∧ dm q = m).card =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n 2 q = m ∧ ∀ j : Fin 4, j ≠ 2 → pi n j q ∉ E j ∪ B j).card := by
      refine Finset.card_bij (fun q _ => eProd q) ?_ ?_ ?_
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨⟨hq1, hq2, _, hq4⟩, hqm⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqm, fun j hj => ?_⟩
        fin_cases j
        · change e q.1 ∉ E 0 ∪ B 0
          simpa only [Finset.mem_union, not_or, hmem_E1, hmem_B1] using hq1
        · change e q.2 ∉ E 1 ∪ B 1
          simpa only [Finset.mem_union, not_or, hmem_E2, hmem_B2] using hq2
        · exact absurd rfl hj
        · exact hq4
      · intro q1 _ q2 _ hEq; exact eProd.injective hEq
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hq2, hqrest⟩
        refine ⟨eProd.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_, ?_⟩, ?_⟩,
          Equiv.apply_symm_apply eProd q⟩
        · have h0 := hqrest 0 (by decide)
          simpa only [Finset.mem_union, not_or, pi, eProd, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
            Prod.map_fst, hmem_E1, hmem_B1, Equiv.apply_symm_apply] using h0
        · have h1 := hqrest 1 (by decide)
          simpa only [Finset.mem_union, not_or, pi, eProd, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
            Prod.map_snd, hmem_E2, hmem_B2, Equiv.apply_symm_apply] using h1
        · have hdm : dm (eProd.symm q) = m := by
            change e (e.symm q.2) - e (e.symm q.1) = m
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hq2
          rw [hdm]; exact hm
        · have h3 := hqrest 3 (by decide)
          have hdp : dp (eProd.symm q) = pi n 3 q := by
            change e (e.symm q.2) + e (e.symm q.1) = q.2 + q.1
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rwa [hdp]
        · change e (e.symm q.2) - e (e.symm q.1) = m
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hq2
    rw [hcard_eq]; exact hEout 2 m
  · intro u hu
    apply hok_of_abs
    have hcard_eq : (Finset.univ.filter fun q : Fin n × Fin n =>
        (q.1 ∉ E1 ∪ B1 ∧ q.2 ∉ E2 ∪ B2 ∧ dm q ∉ E3 ∪ B3 ∧ dp q ∉ E4 ∪ B4) ∧ dp q = u).card =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n 3 q = u ∧ ∀ j : Fin 4, j ≠ 3 → pi n j q ∉ E j ∪ B j).card := by
      refine Finset.card_bij (fun q _ => eProd q) ?_ ?_ ?_
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨⟨hq1, hq2, hq3, _⟩, hqu⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqu, fun j hj => ?_⟩
        fin_cases j
        · change e q.1 ∉ E 0 ∪ B 0
          simpa only [Finset.mem_union, not_or, hmem_E1, hmem_B1] using hq1
        · change e q.2 ∉ E 1 ∪ B 1
          simpa only [Finset.mem_union, not_or, hmem_E2, hmem_B2] using hq2
        · exact hq3
        · exact absurd rfl hj
      · intro q1 _ q2 _ hEq; exact eProd.injective hEq
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hq3, hqrest⟩
        refine ⟨eProd.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_, ?_⟩, ?_⟩,
          Equiv.apply_symm_apply eProd q⟩
        · have h0 := hqrest 0 (by decide)
          simpa only [Finset.mem_union, not_or, pi, eProd, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
            Prod.map_fst, hmem_E1, hmem_B1, Equiv.apply_symm_apply] using h0
        · have h1 := hqrest 1 (by decide)
          simpa only [Finset.mem_union, not_or, pi, eProd, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
            Prod.map_snd, hmem_E2, hmem_B2, Equiv.apply_symm_apply] using h1
        · have h2 := hqrest 2 (by decide)
          have hdm : dm (eProd.symm q) = pi n 2 q := by
            change e (e.symm q.2) - e (e.symm q.1) = q.2 - q.1
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rwa [hdm]
        · have hdp : dp (eProd.symm q) = u := by
            change e (e.symm q.2) + e (e.symm q.1) = u
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hq3
          rw [hdp]; exact hu
        · change e (e.symm q.2) + e (e.symm q.1) = u
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hq3
    rw [hcard_eq]; exact hEout 3 u
  · intro r _
    apply hcov_of_abs
    have hcard_eq : (Finset.univ.filter fun c : Fin n => c ∈ E2 ∧ dm (r, c) ∈ E3 ∧ dp (r, c) ∈ E4).card =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n 0 q = e r ∧ ∀ j : Fin 4, j ≠ 0 → pi n j q ∈ E j).card := by
      refine Finset.card_bij (fun c _ => (e r, e c)) ?_ ?_ ?_
      · intro c hc
        rcases (Finset.mem_filter.mp hc).2 with ⟨hc2, hcm, hcp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun j hj => ?_⟩
        fin_cases j
        · exact absurd rfl hj
        · exact (hmem_E2 c).mp hc2
        · exact hcm
        · exact hcp
      · intro c1 _ c2 _ hEq; exact e.injective (congrArg Prod.snd hEq)
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hq0, hqrest⟩
        refine ⟨e.symm q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩,
          Prod.ext hq0.symm (Equiv.apply_symm_apply e q.2)⟩
        · rw [hmem_E2, Equiv.apply_symm_apply]; exact hqrest 1 (by decide)
        · change e (e.symm q.2) - e r ∈ E 2
          rw [Equiv.apply_symm_apply, ← hq0]; exact hqrest 2 (by decide)
        · change e (e.symm q.2) + e r ∈ E 3
          rw [Equiv.apply_symm_apply, ← hq0]; exact hqrest 3 (by decide)
    rw [hcard_eq]; exact hEin 0 (e r)
  · intro c _
    apply hcov_of_abs
    have hcard_eq : (Finset.univ.filter fun r : Fin n => r ∈ E1 ∧ dm (r, c) ∈ E3 ∧ dp (r, c) ∈ E4).card =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n 1 q = e c ∧ ∀ j : Fin 4, j ≠ 1 → pi n j q ∈ E j).card := by
      refine Finset.card_bij (fun r _ => (e r, e c)) ?_ ?_ ?_
      · intro r hr
        rcases (Finset.mem_filter.mp hr).2 with ⟨hr1, hrm, hrp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun j hj => ?_⟩
        fin_cases j
        · exact (hmem_E1 r).mp hr1
        · exact absurd rfl hj
        · exact hrm
        · exact hrp
      · intro r1 _ r2 _ hEq; exact e.injective (congrArg Prod.fst hEq)
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hq1, hqrest⟩
        refine ⟨e.symm q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩,
          Prod.ext (Equiv.apply_symm_apply e q.1) hq1.symm⟩
        · rw [hmem_E1, Equiv.apply_symm_apply]; exact hqrest 0 (by decide)
        · change e c - e (e.symm q.1) ∈ E 2
          rw [Equiv.apply_symm_apply, ← hq1]; exact hqrest 2 (by decide)
        · change e c + e (e.symm q.1) ∈ E 3
          rw [Equiv.apply_symm_apply, ← hq1]; exact hqrest 3 (by decide)
    rw [hcard_eq]; exact hEin 1 (e c)
  · intro m _
    apply hcov_of_abs
    have hcard_eq : (Finset.univ.filter fun q : Fin n × Fin n =>
        dm q = m ∧ q.1 ∈ E1 ∧ q.2 ∈ E2 ∧ dp q ∈ E4).card =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n 2 q = m ∧ ∀ j : Fin 4, j ≠ 2 → pi n j q ∈ E j).card := by
      refine Finset.card_bij (fun q _ => eProd q) ?_ ?_ ?_
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hqm, hq1, hq2, hq4⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqm, fun j hj => ?_⟩
        fin_cases j
        · exact (hmem_E1 q.1).mp hq1
        · exact (hmem_E2 q.2).mp hq2
        · exact absurd rfl hj
        · exact hq4
      · intro q1 _ q2 _ hEq; exact eProd.injective hEq
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hq2, hqrest⟩
        refine ⟨eProd.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩,
          Equiv.apply_symm_apply eProd q⟩
        · change e (e.symm q.2) - e (e.symm q.1) = m
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hq2
        · change e.symm q.1 ∈ E1; rw [hmem_E1, Equiv.apply_symm_apply]; exact hqrest 0 (by decide)
        · change e.symm q.2 ∈ E2; rw [hmem_E2, Equiv.apply_symm_apply]; exact hqrest 1 (by decide)
        · change e (e.symm q.2) + e (e.symm q.1) ∈ E 3
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hqrest 3 (by decide)
    rw [hcard_eq]; exact hEin 2 m
  · intro u _
    apply hcov_of_abs
    have hcard_eq : (Finset.univ.filter fun q : Fin n × Fin n =>
        dp q = u ∧ q.1 ∈ E1 ∧ q.2 ∈ E2 ∧ dm q ∈ E3).card =
        (Finset.univ.filter fun q : ZMod n × ZMod n =>
          pi n 3 q = u ∧ ∀ j : Fin 4, j ≠ 3 → pi n j q ∈ E j).card := by
      refine Finset.card_bij (fun q _ => eProd q) ?_ ?_ ?_
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hqu, hq1, hq2, hq3⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqu, fun j hj => ?_⟩
        fin_cases j
        · exact (hmem_E1 q.1).mp hq1
        · exact (hmem_E2 q.2).mp hq2
        · exact hq3
        · exact absurd rfl hj
      · intro q1 _ q2 _ hEq; exact eProd.injective hEq
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hq3, hqrest⟩
        refine ⟨eProd.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩,
          Equiv.apply_symm_apply eProd q⟩
        · change e (e.symm q.2) + e (e.symm q.1) = u
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hq3
        · change e.symm q.1 ∈ E1; rw [hmem_E1, Equiv.apply_symm_apply]; exact hqrest 0 (by decide)
        · change e.symm q.2 ∈ E2; rw [hmem_E2, Equiv.apply_symm_apply]; exact hqrest 1 (by decide)
        · change e (e.symm q.2) - e (e.symm q.1) ∈ E 2
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hqrest 2 (by decide)
    rw [hcard_eq]; exact hEin 3 u
  · intro S1 S2 S3 S4 hS1 hS2 hS3 hS4 hS12 hS13 hS14 hS1k
    let S : Fin 4 → Finset (ZMod n) := fun i =>
      match i with
      | ⟨0, _⟩ => S1.map e.toEmbedding
      | ⟨1, _⟩ => S2.map e.toEmbedding
      | ⟨2, _⟩ => S3
      | ⟨3, _⟩ => S4
    have hSE : ∀ i : Fin 4, S i ⊆ E i := by
      intro i; fin_cases i
      · intro z hz
        rcases Finset.mem_map.mp hz with ⟨x, hx, rfl⟩
        exact (hmem_E1 x).mp (hS1 hx)
      · intro z hz
        rcases Finset.mem_map.mp hz with ⟨x, hx, rfl⟩
        exact (hmem_E2 x).mp (hS2 hx)
      · exact hS3
      · exact hS4
    have hScard : ∀ i : Fin 4, (S i).card = (S 0).card := by
      intro i; fin_cases i
      · rfl
      · simp [S, hS12]
      · simp [S, hS13]
      · simp [S, hS14]
    have hS0k : (S 0).card ≤ 3 * k := by simp [S, hS1k]
    have hEcard0 : ∀ i : Fin 4, (E i).card = (E 0).card := fun i => by rw [hEcard i, hEcard 0]
    have hdegE : ∀ i : Fin 4, ∀ v ∈ E i,
        |((Finset.univ.filter fun q : ZMod n × ZMod n =>
            pi n i q = v ∧ ∀ j : Fin 4, pi n j q ∈ E j).card : ℝ) - dbar| ≤ δE := by
      intro i v hv
      have hfilt : (Finset.univ.filter fun q : ZMod n × ZMod n =>
            pi n i q = v ∧ ∀ j : Fin 4, pi n j q ∈ E j) =
          (Finset.univ.filter fun q : ZMod n × ZMod n =>
            pi n i q = v ∧ ∀ j : Fin 4, j ≠ i → pi n j q ∈ E j) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hqi, hall⟩; exact ⟨hqi, fun j _ => hall j⟩
        · rintro ⟨hqi, hrest⟩; refine ⟨hqi, fun j => ?_⟩
          by_cases hji : j = i
          · subst hji; rw [hqi]; exact hv
          · exact hrest j hji
      rw [hfilt]; exact hEin i v
    have hcodegE : ∀ i j : Fin 4, (hij : i ≠ j) → ∀ u ∈ E i, ∀ u' ∈ E i, u ≠ u' →
        |((Finset.univ.filter fun x : ZMod n =>
            x ∈ E j ∧
            (∀ r : Fin 4, pi n r ((pairEquiv hodd i j hij).symm (u, x)) ∈ E r) ∧
            (∀ r : Fin 4, pi n r ((pairEquiv hodd i j hij).symm (u', x)) ∈ E r)).card : ℝ) - μ_c| ≤ cdev := by
      intro i j hij u hu u' hu' huu'
      have hfilt : (Finset.univ.filter fun x : ZMod n =>
            x ∈ E j ∧
            (∀ r : Fin 4, pi n r ((pairEquiv hodd i j hij).symm (u, x)) ∈ E r) ∧
            (∀ r : Fin 4, pi n r ((pairEquiv hodd i j hij).symm (u', x)) ∈ E r)) =
          (Finset.univ.filter fun x : ZMod n =>
            x ∈ E j ∧ ∀ r ∈ (Finset.univ.erase i).erase j,
              pi n r ((pairEquiv hodd i j hij).symm (u, x)) ∈ E r ∧
              pi n r ((pairEquiv hodd i j hij).symm (u', x)) ∈ E r) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨hxj, h1, h2⟩; exact ⟨hxj, fun r _ => ⟨h1 r, h2 r⟩⟩
        · rintro ⟨hxj, hR⟩
          refine ⟨hxj, fun r => ?_, fun r => ?_⟩
          · by_cases hri : r = i
            · subst hri; rw [pi_pairEquiv_symm_fst]; exact hu
            · by_cases hrj : r = j
              · subst hrj; rw [pi_pairEquiv_symm_snd]; exact hxj
              · exact (hR r ⟨hrj, hri, trivial⟩).1
          · by_cases hri : r = i
            · subst hri; rw [pi_pairEquiv_symm_fst]; exact hu'
            · by_cases hrj : r = j
              · subst hrj; rw [pi_pairEquiv_symm_snd]; exact hxj
              · exact (hR r ⟨hrj, hri, trivial⟩).2
      rw [hfilt]; exact hEcodeg i j hij u u' huu'
    rcases hhy_all (S 0).card hS0k with ⟨hmX_pos, hhy_small⟩
    have hmX_pos' : 0 < (E 0).card - (S 0).card := by rwa [hEcard 0]
    have hcoerc' : 3 * Real.sqrt ((dbar + δE) + ((E 0).card : ℝ) * cdev) + 18 * (k : ℝ) +
        4 * (2 * δE + 9 * (k : ℝ)) ≤ (dbar - δE - 9 * (k : ℝ)) / 2 := by
      rwa [hEcard 0]
    have hhy' : (2 * δE + 9 * (k : ℝ)) / (dbar - δE - 9 * (k : ℝ)) +
        (6 / ((dbar - δE - 9 * (k : ℝ)) * Real.sqrt (dbar - δE - 9 * (k : ℝ)))) *
          Real.sqrt (3 * (4 * ((E 0).card : ℝ) * δE ^ 2 +
            4 * ((E 0).card : ℝ) *
              (δE + 9 * (k : ℝ) * (dbar + δE) / ((((E 0).card - (S 0).card : ℕ) : ℝ))) ^ 2 +
            324 * (k : ℝ) ^ 2 * (dbar + δE))) ≤
        (dbar - δE - 9 * (k : ℝ)) / (8 * (dbar + δE)) := by
      rwa [hEcard 0]
    rcases frac_matching_of_quasirandom hodd E S hSE hEcard0 hScard hS0k
      (by positivity) (by positivity) (by positivity)
      hdegE hcodegE hmX_pos' hdmin_pos hcoerc' hhy' hwmax with ⟨wZ, hwZ_b, hwZ_supp, hwZ_marg⟩
    refine ⟨fun q => wZ (eProd q), fun q => hwZ_b (eProd q), ?_, ?_, ?_, ?_, ?_⟩
    · intro q hnot
      apply hwZ_supp (eProd q)
      intro hall; apply hnot
      have h0 := Finset.mem_sdiff.mp (hall 0)
      have h1 := Finset.mem_sdiff.mp (hall 1)
      have h2 := hall 2
      have h3 := hall 3
      refine ⟨Finset.mem_sdiff.mpr ⟨(hmem_E1 q.1).mpr h0.1, fun h => h0.2 (Finset.mem_map.mpr ⟨q.1, h, rfl⟩)⟩,
        Finset.mem_sdiff.mpr ⟨(hmem_E2 q.2).mpr h1.1, fun h => h1.2 (Finset.mem_map.mpr ⟨q.2, h, rfl⟩)⟩,
        h2, h3⟩
    · intro r hr
      rcases Finset.mem_sdiff.mp hr with ⟨hrE, hrS⟩
      have hrX : e r ∈ E 0 \ S 0 := Finset.mem_sdiff.mpr ⟨(hmem_E1 r).mp hrE, fun h => by
        rcases Finset.mem_map.mp h with ⟨x, hx, hxe⟩
        exact hrS (e.injective hxe ▸ hx)⟩
      rw [← hwZ_marg 0 (e r) hrX]
      refine Finset.sum_nbij (fun c => (e r, e c)) ?_ ?_ ?_ ?_
      · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro c1 _ c2 _ hEq; exact e.injective (congrArg Prod.snd hEq)
      · intro q hq
        exact ⟨e.symm q.2, Finset.mem_univ _,
          Prod.ext (Finset.mem_filter.mp hq).2.symm (Equiv.apply_symm_apply e q.2)⟩
      · intro _ _; rfl
    · intro c hc
      rcases Finset.mem_sdiff.mp hc with ⟨hcE, hcS⟩
      have hcX : e c ∈ E 1 \ S 1 := Finset.mem_sdiff.mpr ⟨(hmem_E2 c).mp hcE, fun h => by
        rcases Finset.mem_map.mp h with ⟨x, hx, hxe⟩
        exact hcS (e.injective hxe ▸ hx)⟩
      rw [← hwZ_marg 1 (e c) hcX]
      refine Finset.sum_nbij (fun r => (e r, e c)) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro r1 _ r2 _ hEq; exact e.injective (congrArg Prod.fst hEq)
      · intro q hq
        exact ⟨e.symm q.1, Finset.mem_univ _,
          Prod.ext (Equiv.apply_symm_apply e q.1) (Finset.mem_filter.mp hq).2.symm⟩
      · intro _ _; rfl
    · intro m hm
      rw [← hwZ_marg 2 m hm]
      refine Finset.sum_nbij eProd ?_ ?_ ?_ ?_
      · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
      · intro q1 _ q2 _ hEq; exact eProd.injective hEq
      · intro q hq
        refine ⟨eProd.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.apply_symm_apply eProd q⟩
        change e (e.symm q.2) - e (e.symm q.1) = m
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hq).2
      · intro _ _; rfl
    · intro u hu
      rw [← hwZ_marg 3 u hu]
      refine Finset.sum_nbij eProd ?_ ?_ ?_ ?_
      · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
      · intro q1 _ q2 _ hEq; exact eProd.injective hEq
      · intro q hq
        refine ⟨eProd.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.apply_symm_apply eProd q⟩
        change e (e.symm q.2) + e (e.symm q.1) = u
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hq).2
      · intro _ _; rfl
end

section
-- Credit: @bigdegenenergy

/-
Proof of `RoundWeights`:
Weighted Pippenger-Spencer nibble in the 4-partite linear toroidal hypergraph.

We subsample each edge `p` independently with probability `w(p) * Δ` (`Δ = n / L^7`)
using the finite-product Bernstein inequality, obtaining a 4-uniform linear subhypergraph
of maximum degree `≤ Δ + Δ^(3/4)` and size `≥ |XR| * (Δ - Δ^(3/4))`, and then apply
Theorem 1.2 of Ehard-Glock-Joos (`Pseudorandom.theorem_1_2`) to extract a matching of
size `≥ |XR| - n / L^200`.

The `Pseudorandom` sections below incorporate the indicated modules of Pippenger-Spencer
in Lean, copyright 2026 Juan Pablo Traverso Gianini, Apache-2.0
(https://github.com/jtraverso/pippenger-spencer), as ported to this pinned Mathlib.
-/

namespace WeightedNibble

/- PseudorandomLib.Defs -/
section FlattenedPS00
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Hypergraphs, matchings and weights

Basic vocabulary for the formalization of Ehard–Glock–Joos, *Pseudorandom hypergraph
matchings* (arXiv:1907.09946).

A hypergraph on a finite vertex type `V` is a finite set `H : Finset (Finset V)` of edges.
It is `r`-uniform if every edge has exactly `r` vertices. A weight function is a function
`ω : Finset V → ℝ`; only its values on the edges of `H` matter.
-/

namespace Pseudorandom

open Finset

variable {V : Type*} [DecidableEq V]

/-- `H` is `r`-uniform: every edge has exactly `r` vertices. -/
def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

/-- The degree `deg_H(v)`: the number of edges containing `v`. -/
def degree (H : Finset (Finset V)) (v : V) : ℕ := (H.filter (fun e => v ∈ e)).card

/-- The codegree `deg_H(uv)`: the number of edges containing both `u` and `v`. -/
def codegree (H : Finset (Finset V)) (u v : V) : ℕ :=
  (H.filter (fun e => u ∈ e ∧ v ∈ e)).card

/-- A matching: a set of pairwise disjoint edges. -/
def IsMatching (M : Finset (Finset V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

/-- The weight `ω(X) = ∑_{e ∈ X} ω(e)` of a set of edges. -/
def weight (ω : Finset V → ℝ) (X : Finset (Finset V)) : ℝ := ∑ e ∈ X, ω e

end Pseudorandom

end FlattenedPS00
/- PseudorandomLib.FiniteProb -/
section FlattenedPS03
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Finite product probability spaces

A product probability space over a finite index type `ι` with a finite coordinate type `α`
is given by a family `P : ι → α → ℝ` of probability mass functions (`IsPMF P`). An outcome is
a function `ω : ι → α`, with weight `pw P ω = ∏ i, P i (ω i)`. Expectations `pE` and
probabilities `pProb` are explicit finite sums, so nothing measure-theoretic is needed.
-/

namespace Pseudorandom

open Finset

section Basic

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- `P` is a family of probability mass functions on `α`, one for each coordinate. -/
def IsPMF (P : ι → α → ℝ) : Prop := (∀ i a, 0 ≤ P i a) ∧ ∀ i, ∑ a, P i a = 1

/-- The product weight of an outcome. -/
def pw (P : ι → α → ℝ) (ω : ι → α) : ℝ := ∏ i, P i (ω i)

/-- Expectation in the product space. -/
def pE (P : ι → α → ℝ) (f : (ι → α) → ℝ) : ℝ := ∑ ω, pw P ω * f ω

open Classical in
/-- Probability of an event in the product space. -/
noncomputable def pProb (P : ι → α → ℝ) (S : (ι → α) → Prop) : ℝ :=
  pE P (fun ω => if S ω then 1 else 0)

variable {P : ι → α → ℝ}

omit [DecidableEq ι] in
theorem pw_nonneg (hP : IsPMF P) (ω : ι → α) : 0 ≤ pw P ω :=
  prod_nonneg fun i _ => hP.1 i (ω i)

theorem sum_pw (hP : IsPMF P) : ∑ ω, pw P ω = 1 := by
  unfold pw
  rw [← Fintype.prod_sum (fun i a => P i a)]
  simp [hP.2]

theorem pE_const (hP : IsPMF P) (c : ℝ) : pE P (fun _ => c) = c := by
  unfold pE
  rw [← sum_mul, sum_pw hP, one_mul]

theorem pE_add (f g : (ι → α) → ℝ) : pE P (fun ω => f ω + g ω) = pE P f + pE P g := by
  unfold pE
  rw [← sum_add_distrib]
  congr 1; funext ω; ring

theorem pE_sub (f g : (ι → α) → ℝ) : pE P (fun ω => f ω - g ω) = pE P f - pE P g := by
  unfold pE
  rw [← sum_sub_distrib]
  congr 1; funext ω; ring

theorem pE_const_mul (c : ℝ) (f : (ι → α) → ℝ) : pE P (fun ω => c * f ω) = c * pE P f := by
  unfold pE
  rw [mul_sum]
  congr 1; funext ω; ring

theorem pE_neg (f : (ι → α) → ℝ) : pE P (fun ω => -f ω) = -pE P f := by
  have := pE_const_mul (P := P) (-1) f
  simpa using this

theorem pE_sum {κ : Type*} (s : Finset κ) (f : κ → (ι → α) → ℝ) :
    pE P (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, pE P (f k) := by
  unfold pE
  simp_rw [mul_sum]
  rw [sum_comm]

theorem pE_mono (hP : IsPMF P) {f g : (ι → α) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    pE P f ≤ pE P g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (pw_nonneg hP ω)

/-- Monotonicity only needs the inequality on outcomes of positive weight. -/
theorem pE_mono_supp (hP : IsPMF P) {f g : (ι → α) → ℝ} (h : ∀ ω, 0 < pw P ω → f ω ≤ g ω) :
    pE P f ≤ pE P g := by
  refine sum_le_sum fun ω _ => ?_
  rcases (pw_nonneg hP ω).lt_or_eq with hpos | hzero
  · exact mul_le_mul_of_nonneg_left (h ω hpos) hpos.le
  · rw [← hzero]; simp

theorem pE_nonneg (hP : IsPMF P) {f : (ι → α) → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ pE P f := by
  have := pE_mono hP (f := fun _ => (0 : ℝ)) h
  rwa [pE_const hP] at this

/-- Expectation of a product of functions of distinct coordinates (independence). -/
theorem pE_prod (g : ι → α → ℝ) :
    pE P (fun ω => ∏ i, g i (ω i)) = ∏ i, ∑ a, P i a * g i a := by
  unfold pE pw
  rw [Fintype.prod_sum (fun i a => P i a * g i a)]
  congr 1; funext ω
  rw [prod_mul_distrib]

/-- Expectation of a function of a single coordinate. -/
theorem pE_coord (hP : IsPMF P) (i : ι) (g : α → ℝ) :
    pE P (fun ω => g (ω i)) = ∑ a, P i a * g a := by
  have h := pE_prod (P := P) (fun j a => if j = i then g a else 1)
  have hl : (fun ω : ι → α => ∏ j, (if j = i then g (ω j) else 1)) = fun ω => g (ω i) := by
    funext ω
    rw [prod_ite_eq' univ i (fun j => g (ω j))]
    simp
  simp only [hl] at h
  rw [h, prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, hP.2 j]
  · simp

theorem pProb_nonneg (hP : IsPMF P) (S : (ι → α) → Prop) : 0 ≤ pProb P S := by
  classical
  unfold pProb
  exact pE_nonneg hP fun ω => by split_ifs <;> norm_num

theorem pProb_le_one (hP : IsPMF P) (S : (ι → α) → Prop) : pProb P S ≤ 1 := by
  classical
  unfold pProb
  calc _ ≤ pE P (fun _ => (1 : ℝ)) := pE_mono hP fun ω => by split_ifs <;> norm_num
    _ = 1 := pE_const hP 1

theorem pProb_mono (hP : IsPMF P) {S T : (ι → α) → Prop} (h : ∀ ω, S ω → T ω) :
    pProb P S ≤ pProb P T := by
  classical
  unfold pProb
  refine pE_mono hP fun ω => ?_
  by_cases hs : S ω
  · simp [hs, h ω hs]
  · simp only [hs, if_false]; split_ifs <;> norm_num

/-- Union bound. -/
theorem pProb_exists_le {κ : Type*} (hP : IsPMF P) (s : Finset κ) (S : κ → (ι → α) → Prop) :
    pProb P (fun ω => ∃ k ∈ s, S k ω) ≤ ∑ k ∈ s, pProb P (S k) := by
  classical
  unfold pProb
  rw [← pE_sum]
  refine pE_mono hP fun ω => ?_
  split_ifs with h
  · obtain ⟨k, hk, hS⟩ := h
    calc (1 : ℝ) = if S k ω then 1 else 0 := by simp [hS]
      _ ≤ ∑ k ∈ s, if S k ω then (1 : ℝ) else 0 :=
          single_le_sum (f := fun k => if S k ω then (1 : ℝ) else 0)
            (fun k _ => by show (0:ℝ) ≤ if S k ω then 1 else 0; split_ifs <;> norm_num) hk
  · exact sum_nonneg fun k _ => by split_ifs <;> norm_num

theorem pProb_or_le (hP : IsPMF P) (S T : (ι → α) → Prop) :
    pProb P (fun ω => S ω ∨ T ω) ≤ pProb P S + pProb P T := by
  classical
  unfold pProb
  rw [← pE_add]
  refine pE_mono hP fun ω => ?_
  by_cases hs : S ω <;> by_cases ht : T ω <;> simp [hs, ht]

theorem pProb_not (hP : IsPMF P) (S : (ι → α) → Prop) :
    pProb P (fun ω => ¬ S ω) = 1 - pProb P S := by
  classical
  unfold pProb
  have h := pE_sub (P := P) (fun _ => (1 : ℝ)) (fun ω => if S ω then 1 else 0)
  rw [pE_const hP] at h
  rw [← h]
  congr 1; funext ω
  by_cases hs : S ω <;> simp [hs]

/-- If an event has probability `< 1`, some outcome of positive weight avoids it. -/
theorem exists_of_pProb_lt_one (hP : IsPMF P) {S : (ι → α) → Prop} (h : pProb P S < 1) :
    ∃ ω, 0 < pw P ω ∧ ¬ S ω := by
  classical
  by_contra hcon
  push_neg at hcon
  have : pProb P S = 1 := by
    unfold pProb pE
    have : ∑ ω, pw P ω * (if S ω then (1 : ℝ) else 0) = ∑ ω, pw P ω := by
      refine sum_congr rfl fun ω _ => ?_
      rcases (pw_nonneg hP ω).lt_or_eq with hpos | hzero
      · simp [hcon ω hpos]
      · rw [← hzero]; simp
    rw [this, sum_pw hP]
  linarith

/-- Probability of the event that a function is at least `t` is at most `E f / t`
(Markov's inequality, for nonnegative `f`). -/
theorem pProb_ge_le_markov (hP : IsPMF P) {f : (ι → α) → ℝ} (hf : ∀ ω, 0 ≤ f ω) {t : ℝ}
    (ht : 0 < t) : pProb P (fun ω => t ≤ f ω) ≤ pE P f / t := by
  classical
  rw [le_div_iff₀ ht]
  unfold pProb
  rw [mul_comm, ← pE_const_mul]
  refine pE_mono hP fun ω => ?_
  split_ifs with h
  · linarith
  · linarith [hf ω]

/-- A probability is the expectation of any indicator function of the event. -/
theorem pProb_eq_pE (S : (ι → α) → Prop) (g : (ι → α) → ℝ) (h1 : ∀ ω, S ω → g ω = 1)
    (h0 : ∀ ω, ¬ S ω → g ω = 0) : pProb P S = pE P g := by
  classical
  unfold pProb
  congr 1; funext ω
  by_cases hs : S ω
  · rw [if_pos hs, h1 ω hs]
  · rw [if_neg hs, h0 ω hs]

/-- Probability of a cylinder event: prescribed values on a finite set of coordinates. -/
theorem pProb_cylinder (hP : IsPMF P) (S : Finset ι) (x : ι → α) :
    pProb P (fun ω => ∀ i ∈ S, ω i = x i) = ∏ i ∈ S, P i (x i) := by
  classical
  rw [pProb_eq_pE _ (fun ω => ∏ i, (if i ∈ S then (if ω i = x i then (1 : ℝ) else 0) else 1))]
  · rw [pE_prod (fun i a => if i ∈ S then (if a = x i then (1 : ℝ) else 0) else 1)]
    have : ∀ i, ∑ a, P i a * (if i ∈ S then (if a = x i then (1 : ℝ) else 0) else 1) =
        if i ∈ S then P i (x i) else 1 := by
      intro i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, hP.2 i]
    simp_rw [this]
    rw [prod_ite_mem univ S, univ_inter]
  · intro ω h
    refine prod_eq_one fun i _ => ?_
    split_ifs with h1 h2 <;> simp_all
  · intro ω h
    push_neg at h
    obtain ⟨i, hi, hne⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [hi, hne])

/-- Probability of the complement of a cylinder event. -/
theorem pProb_not_cylinder (hP : IsPMF P) (S : Finset ι) (x : ι → α) :
    pProb P (fun ω => ¬ ∀ i ∈ S, ω i = x i) = 1 - ∏ i ∈ S, P i (x i) := by
  rw [pProb_not hP, pProb_cylinder hP]

theorem pProb_congr {S T : (ι → α) → Prop} (h : ∀ ω, S ω ↔ T ω) : pProb P S = pProb P T := by
  have : S = T := funext fun ω => propext (h ω)
  rw [this]

end Basic

/- ## Transport along an equivalence of index types -/

section Transport

variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α]

theorem pE_equiv (e : ι ≃ κ) (P : ι → α → ℝ) (f : (ι → α) → ℝ) :
    pE P f = pE (fun j => P (e.symm j)) (fun ω' => f (ω' ∘ e)) := by
  unfold pE pw
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl α)) _ _ fun ω => ?_
  have h1 : (Equiv.arrowCongr e (Equiv.refl α) ω) ∘ e = ω := by
    funext i; simp [Equiv.arrowCongr_apply]
  dsimp only
  rw [h1]
  congr 1
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Equiv.arrowCongr_apply]

theorem pProb_equiv (e : ι ≃ κ) (P : ι → α → ℝ) (S : (ι → α) → Prop) :
    pProb P S = pProb (fun j => P (e.symm j)) (fun ω' => S (ω' ∘ e)) := by
  classical
  unfold pProb
  rw [pE_equiv e]

end Transport

end Pseudorandom

end FlattenedPS03

/- PseudorandomLib.Bernstein -/
section FlattenedPS04
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # A Bernstein-type bounded-differences inequality on finite product spaces

Let `f` be a function of independent coordinates. Suppose that changing coordinate `i`
changes `f` by at most `c i ≤ L`, and that coordinate `i` only matters through a set `R i`
of `rare` values: changing coordinate `i` between two values outside `R i` does not change
`f`. If `R i` has probability at most `q i`, then with `V = ∑ i, q i * c i ^ 2`

  `P(f - E f ≥ t) ≤ exp(-t² / (2 (V + L t)))`.

Taking `R i = univ`, `q i = 1` gives a McDiarmid-type inequality; taking two-point
coordinates gives a Chernoff-type inequality. Everything is proved from scratch: the
one-coordinate exponential bound comes from the exponential series, and it is iterated along
the coordinates (an exposure martingale written as a recursion).
-/

namespace Pseudorandom

open Finset

open Nat in
/-- `e^x ≤ 1 + x + x²/(2(1-r))` whenever `|x| ≤ r < 1`. -/
theorem exp_le_one_add_add_sq_div (x r : ℝ) (hx : |x| ≤ r) (hr : r < 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / (2 * (1 - r)) := by
  have hE : HasSum (fun n : ℕ => x ^ n / (n ! : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  set a := |x| with ha
  have ha0 : 0 ≤ a := abs_nonneg x
  have ha1 : a < 1 := lt_of_le_of_lt hx hr
  have hG : HasSum (fun n : ℕ => a ^ n) (1 - a)⁻¹ := hasSum_geometric_of_lt_one ha0 ha1
  have hG2 : HasSum (fun n : ℕ => a ^ (n + 2) / 2) (a ^ 2 * (1 - a)⁻¹ / 2) := by
    have := (hG.mul_left (a ^ 2)).div_const 2
    simpa [pow_add, mul_comm] using this
  have hE2 : HasSum (fun n : ℕ => x ^ (n + 2) / ((n + 2) ! : ℝ))
      (Real.exp x - ∑ i ∈ Finset.range 2, x ^ i / (i ! : ℝ)) :=
    (hasSum_nat_add_iff' 2).mpr hE
  have hle := hasSum_le (fun n => ?_) hE2 hG2
  · simp [Finset.sum_range_succ] at hle
    have h1 : a ^ 2 = x ^ 2 := by rw [ha, sq_abs]
    have h2 : a ^ 2 * (1 - a)⁻¹ / 2 ≤ x ^ 2 / (2 * (1 - r)) := by
      rw [h1, div_le_div_iff₀ (by norm_num) (by linarith), ← div_eq_mul_inv]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg x]
    linarith
  · have hf : (2 : ℝ) ≤ ((n + 2) ! : ℝ) := by
      have : 2 ≤ (n + 2) ! := by
        calc 2 = (2 : ℕ) ! := rfl
          _ ≤ (n + 2) ! := Nat.factorial_le (by omega)
      exact_mod_cast this
    have hxa : x ^ (n + 2) ≤ a ^ (n + 2) := by
      rw [ha, ← abs_pow]; exact le_abs_self _
    calc x ^ (n + 2) / ((n + 2) ! : ℝ) ≤ a ^ (n + 2) / ((n + 2) ! : ℝ) := by
          gcongr
      _ ≤ a ^ (n + 2) / 2 := by
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hf

/-- One-coordinate exponential bound. -/
theorem coord_exp_bound {α : Type*} [Fintype α] (p : α → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (M : α → ℝ) (c L lam q : ℝ) (R : Finset α)
    (hgap : ∀ a b, |M a - M b| ≤ c) (hR : ∀ a b, a ∉ R → b ∉ R → M a = M b)
    (hq : ∑ a ∈ R, p a ≤ q) (hcL : c ≤ L) (hlam : 0 ≤ lam) (hlamL : lam * L < 1) :
    ∑ a, p a * Real.exp (lam * (M a - ∑ b, p b * M b)) ≤
      Real.exp (lam ^ 2 * (q * c ^ 2) / (2 * (1 - lam * L))) := by
  classical
  set m := ∑ b, p b * M b with hm
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hgap (Classical.arbitrary _) (Classical.arbitrary _))
  have hY : ∀ a, |M a - m| ≤ c := by
    intro a
    have : M a - m = ∑ b, p b * (M a - M b) := by
      rw [hm]; simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul, hp1, one_mul]
    rw [this]
    calc |∑ b, p b * (M a - M b)| ≤ ∑ b, |p b * (M a - M b)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, p b * c := sum_le_sum fun b _ => by
          rw [abs_mul, abs_of_nonneg (hp0 b)]
          exact mul_le_mul_of_nonneg_left (hgap a b) (hp0 b)
      _ = c := by rw [← sum_mul, hp1, one_mul]
  have hK : 0 < 1 - lam * L := by linarith
  -- variance bound
  have hvar : ∑ a, p a * (M a - m) ^ 2 ≤ q * c ^ 2 := by
    have hdecomp : ∀ x : ℝ, ∑ a, p a * (M a - x) ^ 2 =
        ∑ a, p a * (M a - m) ^ 2 + (m - x) ^ 2 := by
      intro x
      have h0 : ∑ a, p a * (M a - m) = 0 := by
        simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul, hp1, one_mul, hm]; ring
      have : ∀ a, p a * (M a - x) ^ 2 =
          p a * (M a - m) ^ 2 + 2 * (m - x) * (p a * (M a - m)) + (m - x) ^ 2 * p a := by
        intro a; ring
      simp_rw [this]
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h0, ← mul_sum, hp1]; ring
    by_cases hex : ∃ b0, b0 ∉ R
    · obtain ⟨b0, hb0⟩ := hex
      have := hdecomp (M b0)
      calc ∑ a, p a * (M a - m) ^ 2 ≤ ∑ a, p a * (M a - M b0) ^ 2 := by
            rw [this]; nlinarith [sq_nonneg (m - M b0)]
        _ ≤ ∑ a, if a ∈ R then p a * c ^ 2 else 0 := by
            refine sum_le_sum fun a _ => ?_
            split_ifs with ha
            · apply mul_le_mul_of_nonneg_left _ (hp0 a)
              have := hgap a b0
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
            · rw [hR a b0 ha hb0]; simp
        _ = (∑ a ∈ R, p a) * c ^ 2 := by
            rw [← sum_filter, sum_mul]; simp
        _ ≤ q * c ^ 2 := mul_le_mul_of_nonneg_right hq (sq_nonneg c)
    · push_neg at hex
      have hR1 : ∑ a ∈ R, p a = 1 := by
        rw [← hp1]; congr 1; ext a; simp [hex a]
      calc ∑ a, p a * (M a - m) ^ 2 ≤ ∑ a, p a * c ^ 2 := sum_le_sum fun a _ => by
            apply mul_le_mul_of_nonneg_left _ (hp0 a)
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY a) 2
        _ = c ^ 2 := by rw [← sum_mul, hp1, one_mul]
        _ ≤ q * c ^ 2 := by
            have : 1 ≤ q := hR1 ▸ hq
            nlinarith [sq_nonneg c]
  have hpt : ∀ a, Real.exp (lam * (M a - m)) ≤
      1 + lam * (M a - m) + (lam * (M a - m)) ^ 2 / (2 * (1 - lam * L)) := by
    intro a
    apply exp_le_one_add_add_sq_div _ _ _ hlamL
    rw [abs_mul, abs_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left ((hY a).trans hcL) hlam
  calc ∑ a, p a * Real.exp (lam * (M a - m))
      ≤ ∑ a, p a * (1 + lam * (M a - m) + (lam * (M a - m)) ^ 2 / (2 * (1 - lam * L))) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hp0 a)
    _ = 1 + lam * ∑ a, p a * (M a - m) +
          lam ^ 2 / (2 * (1 - lam * L)) * ∑ a, p a * (M a - m) ^ 2 := by
        have : ∀ a, p a * (1 + lam * (M a - m) + (lam * (M a - m)) ^ 2 / (2 * (1 - lam * L)))
            = p a + lam * (p a * (M a - m)) +
              lam ^ 2 / (2 * (1 - lam * L)) * (p a * (M a - m) ^ 2) := by
          intro a; ring
        simp_rw [this]
        rw [sum_add_distrib, sum_add_distrib, hp1, ← mul_sum, ← mul_sum]
    _ = 1 + lam ^ 2 / (2 * (1 - lam * L)) * ∑ a, p a * (M a - m) ^ 2 := by
        have h0 : ∑ a, p a * (M a - m) = 0 := by
          simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul, hp1, one_mul, hm]; ring
        rw [h0]; ring
    _ ≤ 1 + lam ^ 2 / (2 * (1 - lam * L)) * (q * c ^ 2) := by
        gcongr
    _ ≤ Real.exp (lam ^ 2 * (q * c ^ 2) / (2 * (1 - lam * L))) := by
        have := Real.add_one_le_exp (lam ^ 2 * (q * c ^ 2) / (2 * (1 - lam * L)))
        rw [div_mul_eq_mul_div] at *
        linarith

section Coord

variable {α : Type*}

/-- Bounded differences on coordinate `i`. -/
def CoordGap {ι : Type*} [DecidableEq ι] (f : (ι → α) → ℝ) (c : ι → ℝ) : Prop :=
  ∀ i ω a b, |f (Function.update ω i a) - f (Function.update ω i b)| ≤ c i

/-- Coordinate `i` only matters through the values in `R i`. -/
def CoordRare {ι : Type*} [DecidableEq ι] (f : (ι → α) → ℝ) (R : ι → Finset α) : Prop :=
  ∀ i ω a b, a ∉ R i → b ∉ R i → f (Function.update ω i a) = f (Function.update ω i b)

theorem CoordGap.tail {n : ℕ} {f : (Fin (n + 1) → α) → ℝ} {c : Fin (n + 1) → ℝ}
    (h : CoordGap f c) (b : α) :
    CoordGap (fun ω => f (Fin.cons b ω)) (fun i => c i.succ) := by
  intro i ω a a'
  have := h i.succ (Fin.cons b ω) a a'
  simpa [← Fin.cons_update] using this

theorem CoordRare.tail {n : ℕ} {f : (Fin (n + 1) → α) → ℝ} {R : Fin (n + 1) → Finset α}
    (h : CoordRare f R) (b : α) :
    CoordRare (fun ω => f (Fin.cons b ω)) (fun i => R i.succ) := by
  intro i ω a a' ha ha'
  have := h i.succ (Fin.cons b ω) a a' ha ha'
  simpa [← Fin.cons_update] using this

theorem CoordGap.neg {ι : Type*} [DecidableEq ι] {f : (ι → α) → ℝ} {c : ι → ℝ}
    (h : CoordGap f c) : CoordGap (fun ω => -f ω) c := by
  intro i ω a b
  have := h i ω a b
  rw [← abs_neg]; convert this using 2; ring

theorem CoordRare.neg {ι : Type*} [DecidableEq ι] {f : (ι → α) → ℝ} {R : ι → Finset α}
    (h : CoordRare f R) : CoordRare (fun ω => -f ω) R := by
  intro i ω a b ha hb
  simp [h i ω a b ha hb]

end Coord

/- ## The recursive (exposure) form of the product expectation -/

section Rec

variable {α : Type*} [Fintype α]

/-- The product expectation computed coordinate by coordinate. -/
def rmean : {n : ℕ} → (Fin n → α → ℝ) → ((Fin n → α) → ℝ) → ℝ
  | 0, _, f => f Fin.elim0
  | _ + 1, P, f => ∑ a, P 0 a * rmean (fun i => P i.succ) (fun ω => f (Fin.cons a ω))

theorem rmean_eq_pE : ∀ {n : ℕ} (P : Fin n → α → ℝ) (f : (Fin n → α) → ℝ),
    rmean P f = pE P f
  | 0, P, f => by
    simp only [rmean, pE, pw, univ_eq_empty, prod_empty, one_mul]
    rw [Fintype.sum_unique]
    congr 1
  | n + 1, P, f => by
    simp only [rmean]
    simp_rw [rmean_eq_pE]
    unfold pE
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => α) (fun x => pw P (Fin.cons x.1 x.2) *
      f (Fin.cons x.1 x.2)) _ (fun x => rfl)]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    simp only [pw, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

theorem IsPMF.tail {n : ℕ} {P : Fin (n + 1) → α → ℝ} (hP : IsPMF P) :
    IsPMF (fun i : Fin n => P i.succ) :=
  ⟨fun _ a => hP.1 _ a, fun _ => hP.2 _⟩

/-- Exponential moment bound for the centered function. -/
theorem rmean_mgf_le : ∀ {n : ℕ} (P : Fin n → α → ℝ) (_hP : IsPMF P)
    (f : (Fin n → α) → ℝ) (c q : Fin n → ℝ) (R : Fin n → Finset α) (L lam : ℝ)
    (_hcL : ∀ i, c i ≤ L) (_hf : CoordGap f c) (_hfR : CoordRare f R)
    (_hq : ∀ i, ∑ a ∈ R i, P i a ≤ q i) (_hlam : 0 ≤ lam) (_hlamL : lam * L < 1),
    rmean P (fun ω => Real.exp (lam * (f ω - rmean P f))) ≤
      Real.exp (lam ^ 2 * (∑ i, q i * c i ^ 2) / (2 * (1 - lam * L)))
  | 0, P, _, f, c, q, R, L, lam, _, _, _, _, _, _ => by
    simp [rmean]
  | n + 1, P, hP, f, c, q, R, L, lam, hcL, hf, hfR, hq, hlam, hlamL => by
    set P' : Fin n → α → ℝ := fun i => P i.succ
    set M : α → ℝ := fun b => rmean P' (fun ω => f (Fin.cons b ω)) with hM
    have hmean : rmean P f = ∑ a, P 0 a * M a := rfl
    set K := 2 * (1 - lam * L)
    set V' := ∑ i : Fin n, q i.succ * (c i.succ) ^ 2
    have hstep : ∀ b, rmean P' (fun ω => Real.exp (lam * (f (Fin.cons b ω) -
        rmean P f))) ≤ Real.exp (lam * (M b - rmean P f)) *
          Real.exp (lam ^ 2 * V' / K) := by
      intro b
      have hsplit : (fun ω => Real.exp (lam * (f (Fin.cons b ω) - rmean P f))) =
          fun ω => Real.exp (lam * (M b - rmean P f)) *
            Real.exp (lam * (f (Fin.cons b ω) - M b)) := by
        funext ω
        rw [← Real.exp_add]
        ring_nf
      rw [hsplit, rmean_eq_pE, pE_const_mul, ← rmean_eq_pE]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact rmean_mgf_le P' hP.tail _ (fun i => c i.succ) (fun i => q i.succ)
        (fun i => R i.succ) L lam (fun i => hcL i.succ) (hf.tail b) (hfR.tail b)
        (fun i => hq i.succ) hlam hlamL
    have hgap : ∀ a b, |M a - M b| ≤ c 0 := by
      intro a b
      simp only [hM]
      rw [rmean_eq_pE, rmean_eq_pE, ← pE_sub]
      have hb : ∀ ω, |f (Fin.cons a ω) - f (Fin.cons b ω)| ≤ c 0 := by
        intro ω
        have := hf 0 (Fin.cons a ω) a b
        simpa [Fin.update_cons_zero] using this
      rw [abs_le]
      constructor
      · have := pE_mono hP.tail (f := fun _ => -c 0)
          (g := fun ω => f (Fin.cons a ω) - f (Fin.cons b ω))
          (fun ω => (abs_le.mp (hb ω)).1)
        rwa [pE_const hP.tail] at this
      · have := pE_mono hP.tail (g := fun _ => c 0)
          (f := fun ω => f (Fin.cons a ω) - f (Fin.cons b ω))
          (fun ω => (abs_le.mp (hb ω)).2)
        rwa [pE_const hP.tail] at this
    have hRM : ∀ a b, a ∉ R 0 → b ∉ R 0 → M a = M b := by
      intro a b ha hb
      simp only [hM]
      congr 1; funext ω
      have := hfR 0 (Fin.cons a ω) a b ha hb
      simpa [Fin.update_cons_zero] using this
    calc rmean P (fun ω => Real.exp (lam * (f ω - rmean P f)))
        = ∑ a, P 0 a * rmean P' (fun ω => Real.exp (lam *
            (f (Fin.cons a ω) - rmean P f))) := rfl
      _ ≤ ∑ a, P 0 a * (Real.exp (lam * (M a - rmean P f)) *
            Real.exp (lam ^ 2 * V' / K)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hstep a) (hP.1 0 a)
      _ = (∑ a, P 0 a * Real.exp (lam * (M a - ∑ b, P 0 b * M b))) *
            Real.exp (lam ^ 2 * V' / K) := by
          rw [sum_mul, hmean]; congr 1; funext a; ring
      _ ≤ Real.exp (lam ^ 2 * (q 0 * c 0 ^ 2) / K) * Real.exp (lam ^ 2 * V' / K) := by
          gcongr
          exact coord_exp_bound (P 0) (hP.1 0) (hP.2 0) M (c 0) L lam (q 0) (R 0) hgap hRM
            (hq 0) (hcL 0) hlam hlamL
      _ = _ := by
          rw [← Real.exp_add, Fin.sum_univ_succ]
          congr 1
          simp only [K, V']
          ring

end Rec

/- ## The tail bounds -/

section Tail

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

theorem pE_tail_le_of_lam_fin {n : ℕ} (P : Fin n → α → ℝ) (hP : IsPMF P)
    (f : (Fin n → α) → ℝ) (c q : Fin n → ℝ) (R : Fin n → Finset α) (L lam t : ℝ)
    (hcL : ∀ i, c i ≤ L) (hf : CoordGap f c) (hfR : CoordRare f R)
    (hq : ∀ i, ∑ a ∈ R i, P i a ≤ q i) (hlam : 0 ≤ lam) (hlamL : lam * L < 1) :
    pProb P (fun ω => t ≤ f ω - pE P f) ≤
      Real.exp (-(lam * t) + lam ^ 2 * (∑ i, q i * c i ^ 2) / (2 * (1 - lam * L))) := by
  classical
  have hind : ∀ ω, (if t ≤ f ω - pE P f then (1 : ℝ) else 0) ≤
      Real.exp (-(lam * t)) * Real.exp (lam * (f ω - pE P f)) := by
    intro ω
    rw [← Real.exp_add]
    split_ifs with h
    · apply Real.one_le_exp
      nlinarith
    · exact (Real.exp_pos _).le
  unfold pProb
  calc _ ≤ pE P (fun ω => Real.exp (-(lam * t)) *
        Real.exp (lam * (f ω - pE P f))) := pE_mono hP hind
    _ = Real.exp (-(lam * t)) * pE P (fun ω => Real.exp (lam * (f ω - pE P f))) :=
        pE_const_mul _ _
    _ ≤ Real.exp (-(lam * t)) *
          Real.exp (lam ^ 2 * (∑ i, q i * c i ^ 2) / (2 * (1 - lam * L))) := by
        gcongr
        have := rmean_mgf_le P hP f c q R L lam hcL hf hfR hq hlam hlamL
        simp only [rmean_eq_pE] at this
        exact this
    _ = _ := (Real.exp_add _ _).symm

theorem pE_upper_tail_fin {n : ℕ} (P : Fin n → α → ℝ) (hP : IsPMF P)
    (f : (Fin n → α) → ℝ) (c q : Fin n → ℝ) (R : Fin n → Finset α) (L : ℝ) (hL : 0 < L)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ L) (hf : CoordGap f c) (hfR : CoordRare f R)
    (hq : ∀ i, ∑ a ∈ R i, P i a ≤ q i) (t : ℝ) (ht : 0 < t) :
    pProb P (fun ω => t ≤ f ω - pE P f) ≤
      Real.exp (-(t ^ 2 / (2 * ((∑ i, q i * c i ^ 2) + L * t)))) := by
  set V := ∑ i, q i * c i ^ 2 with hVdef
  have hq0 : ∀ i, 0 ≤ q i := fun i => (sum_nonneg fun a _ => hP.1 i a).trans (hq i)
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg (hq0 i) (sq_nonneg _)
  have hcL : ∀ i, c i ≤ L := fun i => (hc i).2
  rcases hV0.lt_or_eq with hV | hV
  · have hD : 0 < V + L * t := by positivity
    set lam := t / (V + L * t)
    have hlam : 0 ≤ lam := by positivity
    have hlamL : lam * L < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hD]; nlinarith
    refine (pE_tail_le_of_lam_fin P hP f c q R L lam t hcL hf hfR hq hlam hlamL).trans
      (le_of_eq (congrArg Real.exp ?_))
    have h1 : 1 - lam * L = V / (V + L * t) := by
      simp only [lam]; field_simp; ring
    rw [h1]
    simp only [lam]
    field_simp
    ring
  · have hlamL : 1 / (2 * L) * L < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
    refine (pE_tail_le_of_lam_fin P hP f c q R L (1 / (2 * L)) t hcL hf hfR hq
      (by positivity) hlamL).trans (le_of_eq (congrArg Real.exp ?_))
    rw [← hVdef, ← hV]
    field_simp
    ring

/-- **Bernstein-type bounded differences, upper tail**, on a product space over any
finite index type. -/
theorem pE_upper_tail (P : ι → α → ℝ) (hP : IsPMF P)
    (f : (ι → α) → ℝ) (c q : ι → ℝ) (R : ι → Finset α) (L : ℝ) (hL : 0 < L)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ L) (hf : CoordGap f c) (hfR : CoordRare f R)
    (hq : ∀ i, ∑ a ∈ R i, P i a ≤ q i) (t : ℝ) (ht : 0 < t) :
    pProb P (fun ω => t ≤ f ω - pE P f) ≤
      Real.exp (-(t ^ 2 / (2 * ((∑ i, q i * c i ^ 2) + L * t)))) := by
  set e := Fintype.equivFin ι
  rw [pProb_equiv e, pE_equiv e]
  have hP' : IsPMF (fun j => P (e.symm j)) := ⟨fun j a => hP.1 _ a, fun j => hP.2 _⟩
  have hV : ∑ i, q i * c i ^ 2 = ∑ j, q (e.symm j) * c (e.symm j) ^ 2 :=
    (Fintype.sum_equiv e.symm _ _ (fun j => rfl)).symm
  rw [hV]
  apply pE_upper_tail_fin _ hP' (fun ω' => f (ω' ∘ e)) (fun j => c (e.symm j))
    (fun j => q (e.symm j)) (fun j => R (e.symm j)) L hL (fun j => hc _) _ _
    (fun j => hq _) t ht
  · intro j ω' a b
    have := hf (e.symm j) (ω' ∘ e) a b
    simpa [Function.update_comp_equiv] using this
  · intro j ω' a b ha hb
    have := hfR (e.symm j) (ω' ∘ e) a b ha hb
    simpa [Function.update_comp_equiv] using this

/-- **Bernstein-type bounded differences, lower tail.** -/
theorem pE_lower_tail (P : ι → α → ℝ) (hP : IsPMF P)
    (f : (ι → α) → ℝ) (c q : ι → ℝ) (R : ι → Finset α) (L : ℝ) (hL : 0 < L)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ L) (hf : CoordGap f c) (hfR : CoordRare f R)
    (hq : ∀ i, ∑ a ∈ R i, P i a ≤ q i) (t : ℝ) (ht : 0 < t) :
    pProb P (fun ω => t ≤ pE P f - f ω) ≤
      Real.exp (-(t ^ 2 / (2 * ((∑ i, q i * c i ^ 2) + L * t)))) := by
  have h := pE_upper_tail P hP (fun ω => -f ω) c q R L hL hc hf.neg hfR.neg hq t ht
  rw [pE_neg] at h
  convert h using 3
  constructor <;> intro h' <;> linarith

end Tail

end Pseudorandom

end FlattenedPS04

/- PseudorandomLib.Counting -/
section FlattenedPS05
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Counting lemmas for hypergraphs

* `meet A T`: the edges of `A` meeting a vertex set `T`;
* `|meet A T| ≤ ∑_{u ∈ T} deg u` and the Bonferroni lower bound
  `∑_{u ∈ T} deg u ≤ |meet A T| + ∑_{u ≠ w ∈ T} codeg(u, w)`;
* `∑_{w ≠ v} codeg(v, w) = (r - 1) deg v` for `r`-uniform hypergraphs;
* an elementary bound for the difference of two filtered cardinalities.
-/

namespace Pseudorandom

open Finset

variable {V : Type*} [DecidableEq V]

/-- The edges of `A` meeting the vertex set `T`. -/
def meet (A : Finset (Finset V)) (T : Finset V) : Finset (Finset V) :=
  A.filter (fun f => ¬ Disjoint f T)

theorem mem_meet {A : Finset (Finset V)} {T : Finset V} {f : Finset V} :
    f ∈ meet A T ↔ f ∈ A ∧ ∃ u ∈ T, u ∈ f := by
  unfold meet
  rw [mem_filter, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨h1, u, h2, h3⟩; exact ⟨h1, u, h3, h2⟩
  · rintro ⟨h1, u, h2, h3⟩; exact ⟨h1, u, h3, h2⟩

theorem degree_eq_sum (A : Finset (Finset V)) (u : V) :
    degree A u = ∑ f ∈ A, if u ∈ f then 1 else 0 := by
  unfold degree; rw [card_filter]

theorem codegree_eq_sum (A : Finset (Finset V)) (u w : V) :
    codegree A u w = ∑ f ∈ A, if u ∈ f ∧ w ∈ f then 1 else 0 := by
  unfold codegree; rw [card_filter]

theorem sum_degree_eq (A : Finset (Finset V)) (T : Finset V) :
    ∑ u ∈ T, degree A u = ∑ f ∈ A, (T.filter (· ∈ f)).card := by
  simp_rw [degree_eq_sum, card_filter]
  rw [sum_comm]

theorem card_meet_eq (A : Finset (Finset V)) (T : Finset V) :
    (meet A T).card = ∑ f ∈ A, if 0 < (T.filter (· ∈ f)).card then 1 else 0 := by
  unfold meet
  rw [card_filter]
  refine sum_congr rfl fun f _ => ?_
  congr 1
  apply propext
  rw [Finset.not_disjoint_iff, card_pos, filter_nonempty_iff]
  constructor
  · rintro ⟨u, h1, h2⟩; exact ⟨u, h2, h1⟩
  · rintro ⟨u, h1, h2⟩; exact ⟨u, h2, h1⟩

/-- `|meet A T| ≤ ∑_{u ∈ T} deg u`. -/
theorem card_meet_le (A : Finset (Finset V)) (T : Finset V) :
    (meet A T).card ≤ ∑ u ∈ T, degree A u := by
  rw [card_meet_eq, sum_degree_eq]
  refine sum_le_sum fun f _ => ?_
  split_ifs with h
  · exact h
  · exact Nat.zero_le _

theorem sum_codegree_eq (A : Finset (Finset V)) (T : Finset V) :
    ∑ u ∈ T, ∑ w ∈ T.erase u, codegree A u w =
      ∑ f ∈ A, (T.filter (· ∈ f)).card * ((T.filter (· ∈ f)).card - 1) := by
  simp_rw [codegree_eq_sum]
  have h1 : ∀ u ∈ T, ∑ w ∈ T.erase u, ∑ f ∈ A, (if u ∈ f ∧ w ∈ f then 1 else 0) =
      ∑ f ∈ A, ∑ w ∈ T.erase u, (if u ∈ f ∧ w ∈ f then 1 else 0) := fun u _ => sum_comm
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun f _ => ?_
  set S := T.filter (· ∈ f)
  have h2 : ∀ u ∈ T, ∑ w ∈ T.erase u, (if u ∈ f ∧ w ∈ f then 1 else 0) =
      if u ∈ S then (S.erase u).card else 0 := by
    intro u hu
    by_cases huf : u ∈ f
    · have : u ∈ S := mem_filter.mpr ⟨hu, huf⟩
      rw [if_pos this]
      simp only [huf, true_and]
      rw [← card_filter]
      congr 1
      ext w
      simp [S, mem_filter, mem_erase]
      tauto
    · have : u ∉ S := fun h => huf (mem_filter.mp h).2
      rw [if_neg this]
      simp [huf]
  rw [sum_congr rfl h2, ← sum_filter]
  have h3 : T.filter (· ∈ S) = S := by
    ext u; simp only [mem_filter, S]; tauto
  rw [h3]
  have h4 : ∀ u ∈ S, (S.erase u).card = S.card - 1 := fun u hu => card_erase_of_mem hu
  rw [sum_congr rfl h4, sum_const, smul_eq_mul]

/-- Bonferroni: `∑_{u ∈ T} deg u ≤ |meet A T| + ∑_{u ∈ T} ∑_{w ∈ T, w ≠ u} codeg(u, w)`. -/
theorem sum_degree_le (A : Finset (Finset V)) (T : Finset V) :
    ∑ u ∈ T, degree A u ≤ (meet A T).card + ∑ u ∈ T, ∑ w ∈ T.erase u, codegree A u w := by
  rw [sum_codegree_eq, card_meet_eq, sum_degree_eq, ← sum_add_distrib]
  refine sum_le_sum fun f _ => ?_
  set k := (T.filter (· ∈ f)).card
  split_ifs with h
  · rcases k with _ | k
    · omega
    · simp only [Nat.add_sub_cancel]
      nlinarith
  · omega

/-- Two filters of the same finset that agree outside `B` differ in size by at most `|B|`. -/
theorem abs_card_filter_sub_le {β : Type*} [DecidableEq β] (s : Finset β) (p q : β → Prop)
    [DecidablePred p] [DecidablePred q] (B : Finset β)
    (hB : ∀ x ∈ s, x ∉ B → (p x ↔ q x)) :
    |((s.filter p).card : ℝ) - (s.filter q).card| ≤ B.card := by
  have hp := card_filter_add_card_filter_not (s := s.filter p) (fun x => x ∈ B)
  have hq := card_filter_add_card_filter_not (s := s.filter q) (fun x => x ∈ B)
  have heq : (s.filter p).filter (fun x => ¬ x ∈ B) = (s.filter q).filter (fun x => ¬ x ∈ B) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, (hB x h1 h3).mp h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, (hB x h1 h3).mpr h2⟩, h3⟩
  have hpB : ((s.filter p).filter (fun x => x ∈ B)).card ≤ B.card :=
    card_le_card fun x hx => (mem_filter.mp hx).2
  have hqB : ((s.filter q).filter (fun x => x ∈ B)).card ≤ B.card :=
    card_le_card fun x hx => (mem_filter.mp hx).2
  rw [heq] at hp
  rw [abs_le]
  constructor
  · have : ((s.filter q).card : ℝ) ≤ (s.filter p).card + B.card := by
      have : (s.filter q).card ≤ (s.filter p).card + B.card := by omega
      exact_mod_cast this
    linarith
  · have : ((s.filter p).card : ℝ) ≤ (s.filter q).card + B.card := by
      have : (s.filter p).card ≤ (s.filter q).card + B.card := by omega
      exact_mod_cast this
    linarith

theorem codegree_le_degree (A : Finset (Finset V)) (u w : V) : codegree A u w ≤ degree A u :=
  card_le_card fun f hf => by
    simp only [mem_filter] at hf ⊢; exact ⟨hf.1, hf.2.1⟩

theorem degree_mono {A B : Finset (Finset V)} (h : A ⊆ B) (v : V) : degree A v ≤ degree B v :=
  card_le_card (filter_subset_filter _ h)

theorem codegree_mono {A B : Finset (Finset V)} (h : A ⊆ B) (u w : V) :
    codegree A u w ≤ codegree B u w :=
  card_le_card (filter_subset_filter _ h)

/-- In an `r`-uniform hypergraph, `∑_{w ≠ v} codeg(v, w) = (r - 1) deg v`. -/
theorem sum_codegree_erase [Fintype V] (A : Finset (Finset V)) (r : ℕ) (hA : IsUniform A r)
    (v : V) : ∑ w ∈ univ.erase v, codegree A v w = (r - 1) * degree A v := by
  simp_rw [codegree_eq_sum]
  rw [sum_comm, degree_eq_sum, mul_sum]
  refine sum_congr rfl fun f hf => ?_
  by_cases hv : v ∈ f
  · simp only [hv, true_and, if_true, mul_one]
    rw [← card_filter]
    have : (univ.erase v).filter (· ∈ f) = f.erase v := by
      ext w; simp [mem_erase]
    rw [this, card_erase_of_mem hv, hA f hf]
  · simp [hv]

end Pseudorandom

end FlattenedPS05

/- PseudorandomLib.NibbleRound -/
section FlattenedPS06
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # One round of the (wasteful) Rödl nibble

The state is a set `A` of alive edges. In one round every alive edge `e` is *selected*
independently with probability `1 - e^{-a}`, and every vertex `v` gets an extra independent
*killing coin* with probability `1 - e^{-a (D - deg_A v)}` (this equalises the survival
probabilities of the vertices). A vertex *dies* if it lies in a selected edge or its killing
coin comes up. An edge is *accepted* if it is selected and no other selected alive edge meets
it. The accepted edges form a matching, and the new alive edges are the alive edges all of
whose vertices survive.

All coins are coordinates of one finite product space indexed by `Finset V ⊕ V`.
-/

namespace Pseudorandom.Nibble

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Coin indices: one coin per (potential) edge and one per vertex. -/
abbrev Coin (V : Type*) := Finset V ⊕ V

/-- The probability that a coin comes up `true`. -/
noncomputable def qTrue (A : Finset (Finset V)) (a D : ℝ) : Coin V → ℝ
  | Sum.inl e => if e ∈ A then 1 - Real.exp (-a) else 0
  | Sum.inr v => 1 - Real.exp (-(a * max 0 (D - degree A v)))

/-- The coin distributions of one round. -/
noncomputable def roundP (A : Finset (Finset V)) (a D : ℝ) : Coin V → Bool → ℝ :=
  fun i b => if b then qTrue A a D i else 1 - qTrue A a D i

omit [Fintype V] in
theorem qTrue_mem (A : Finset (Finset V)) {a : ℝ} (ha : 0 ≤ a) (D : ℝ) (i : Coin V) :
    0 ≤ qTrue A a D i ∧ qTrue A a D i ≤ 1 := by
  cases i with
  | inl e =>
    simp only [qTrue]
    split_ifs
    · constructor
      · have : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      · linarith [Real.exp_pos (-a)]
    · norm_num
  | inr v =>
    simp only [qTrue]
    constructor
    · have : Real.exp (-(a * max 0 (D - degree A v))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [le_max_left 0 (D - degree A v)])
      linarith
    · linarith [Real.exp_pos (-(a * max 0 (D - degree A v)))]

omit [Fintype V] in
theorem roundP_isPMF (A : Finset (Finset V)) {a : ℝ} (ha : 0 ≤ a) (D : ℝ) :
    IsPMF (roundP A a D) := by
  refine ⟨fun i b => ?_, fun i => ?_⟩
  · have := qTrue_mem A ha D i
    cases b <;> simp [roundP] <;> linarith
  · simp [roundP]

/- ## The deterministic part of a round -/

/-- A vertex dies if it lies in a selected alive edge or its killing coin comes up. -/
def Dead (A : Finset (Finset V)) (ω : Coin V → Bool) (v : V) : Prop :=
  (∃ f ∈ A, v ∈ f ∧ ω (Sum.inl f) = true) ∨ ω (Sum.inr v) = true

instance (A : Finset (Finset V)) (ω : Coin V → Bool) : DecidablePred (Dead A ω) :=
  fun v => inferInstanceAs (Decidable ((∃ f ∈ A, v ∈ f ∧ ω (Sum.inl f) = true) ∨
    ω (Sum.inr v) = true))

/-- The new alive edges: alive edges all of whose vertices survive. -/
def alive (A : Finset (Finset V)) (ω : Coin V → Bool) : Finset (Finset V) :=
  A.filter (fun e => ∀ v ∈ e, ¬ Dead A ω v)

/-- The accepted edges: selected alive edges meeting no other selected alive edge. -/
def acc (A : Finset (Finset V)) (ω : Coin V → Bool) : Finset (Finset V) :=
  A.filter (fun e => ω (Sum.inl e) = true ∧
    ∀ f ∈ A, f ≠ e → ¬ Disjoint f e → ω (Sum.inl f) = false)

/-- The number of alive edges at `v` whose other vertices survive. -/
def degP (A : Finset (Finset V)) (ω : Coin V → Bool) (v : V) : ℕ :=
  (A.filter (fun e => v ∈ e ∧ ∀ u ∈ e, u ≠ v → ¬ Dead A ω u)).card

theorem alive_subset (A : Finset (Finset V)) (ω : Coin V → Bool) : alive A ω ⊆ A :=
  filter_subset _ _

theorem acc_subset (A : Finset (Finset V)) (ω : Coin V → Bool) : acc A ω ⊆ A :=
  filter_subset _ _

theorem acc_isMatching (A : Finset (Finset V)) (ω : Coin V → Bool) :
    IsMatching (acc A ω) := by
  intro e he f hf hef
  simp only [acc, mem_filter] at he hf
  by_contra hd
  have := he.2.2 f hf.1 (Ne.symm hef) (fun h => hd h.symm)
  rw [hf.2.1] at this
  exact Bool.noConfusion this

theorem disjoint_alive_acc (A : Finset (Finset V)) (ω : Coin V → Bool) :
    ∀ f ∈ alive A ω, ∀ g ∈ acc A ω, Disjoint f g := by
  intro f hf g hg
  simp only [alive, acc, mem_filter] at hf hg
  rw [Finset.disjoint_left]
  intro v hvf hvg
  exact hf.2 v hvf (Or.inl ⟨g, hg.1, hvg, hg.2.1⟩)

theorem degree_alive_le_degP (A : Finset (Finset V)) (ω : Coin V → Bool) (v : V) :
    degree (alive A ω) v ≤ degP A ω v := by
  unfold degree degP alive
  apply card_le_card
  intro e he
  simp only [mem_filter] at he ⊢
  exact ⟨he.1.1, he.2, fun u hu _ => he.1.2 u hu⟩

/- ## Exact probabilities -/

section Prob

variable (A : Finset (Finset V)) {a : ℝ} (D : ℝ)

omit [Fintype V] in
theorem roundP_inl_true {f : Finset V} (hf : f ∈ A) :
    roundP A a D (Sum.inl f) true = 1 - Real.exp (-a) := by
  simp [roundP, qTrue, hf]

omit [Fintype V] in
theorem roundP_inl_false {f : Finset V} (hf : f ∈ A) :
    roundP A a D (Sum.inl f) false = Real.exp (-a) := by
  simp [roundP, qTrue, hf]

omit [Fintype V] in
theorem roundP_inr_false (v : V) :
    roundP A a D (Sum.inr v) false = Real.exp (-(a * max 0 (D - degree A v))) := by
  simp [roundP, qTrue]

omit [Fintype V] in
theorem notDead_iff (T : Finset V) (ω : Coin V → Bool) :
    (∀ u ∈ T, ¬ Dead A ω u) ↔ ∀ i ∈ (meet A T).disjSum T, ω i = (fun _ => false) i := by
  constructor
  · intro h i hi
    cases i with
    | inl f =>
      rw [inl_mem_disjSum, mem_meet] at hi
      obtain ⟨hfA, u, huT, huf⟩ := hi
      by_contra hc
      exact h u huT (Or.inl ⟨f, hfA, huf, by simpa using hc⟩)
    | inr u =>
      rw [inr_mem_disjSum] at hi
      by_contra hc
      exact h u hi (Or.inr (by simpa using hc))
  · intro h u huT hd
    rcases hd with ⟨f, hfA, huf, hω⟩ | hω
    · have := h (Sum.inl f) (inl_mem_disjSum.mpr (mem_meet.mpr ⟨hfA, u, huT, huf⟩))
      rw [hω] at this; exact Bool.noConfusion this
    · have := h (Sum.inr u) (inr_mem_disjSum.mpr huT)
      rw [hω] at this; exact Bool.noConfusion this

/-- The exact probability that every vertex of `T` survives. -/
theorem prob_notDead (ha : 0 ≤ a) (T : Finset V) :
    pProb (roundP A a D) (fun ω => ∀ u ∈ T, ¬ Dead A ω u) =
      Real.exp (-a) ^ (meet A T).card *
        ∏ u ∈ T, Real.exp (-(a * max 0 (D - degree A u))) := by
  rw [pProb_congr (notDead_iff A T), pProb_cylinder (roundP_isPMF A ha D), prod_disjSum]
  congr 1
  · rw [prod_congr rfl (fun f hf => roundP_inl_false A D (mem_meet.mp hf).1), prod_const]
  · exact prod_congr rfl (fun u _ => roundP_inr_false A D u)

/-- The survival probability as a single exponential. -/
theorem prob_notDead_eq_exp (ha : 0 ≤ a) (T : Finset V) (hdeg : ∀ u ∈ T, (degree A u : ℝ) ≤ D) :
    pProb (roundP A a D) (fun ω => ∀ u ∈ T, ¬ Dead A ω u) =
      Real.exp (-(a * ((meet A T).card + ∑ u ∈ T, (D - degree A u)))) := by
  rw [prob_notDead A D ha, ← Real.exp_nat_mul, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  have : ∀ u ∈ T, max 0 (D - degree A u) = D - degree A u := fun u hu =>
    max_eq_right (by linarith [hdeg u hu])
  rw [sum_congr rfl (fun u hu => by rw [this u hu])]
  rw [mul_add, mul_sum, sum_neg_distrib]
  ring

/-- Lower bound for the survival probability: `≥ e^{-a |T| D}`. -/
theorem prob_notDead_ge (ha : 0 ≤ a) (T : Finset V) (hdeg : ∀ u ∈ T, (degree A u : ℝ) ≤ D) :
    Real.exp (-(a * (T.card * D))) ≤ pProb (roundP A a D) (fun ω => ∀ u ∈ T, ¬ Dead A ω u) := by
  rw [prob_notDead_eq_exp A D ha T hdeg]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_left _ ha
  have h1 : ((meet A T).card : ℝ) ≤ ∑ u ∈ T, (degree A u : ℝ) := by
    exact_mod_cast card_meet_le A T
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

/-- Upper bound for the survival probability, using codegrees: `≤ e^{-a (|T| D - |T|² K)}`. -/
theorem prob_notDead_le (ha : 0 ≤ a) (T : Finset V) (hdeg : ∀ u ∈ T, (degree A u : ℝ) ≤ D)
    (K : ℝ) (hK : 0 ≤ K) (hcod : ∀ u ∈ T, ∀ w ∈ T, u ≠ w → (codegree A u w : ℝ) ≤ K) :
    pProb (roundP A a D) (fun ω => ∀ u ∈ T, ¬ Dead A ω u) ≤
      Real.exp (-(a * (T.card * D - T.card ^ 2 * K))) := by
  rw [prob_notDead_eq_exp A D ha T hdeg]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_left _ ha
  have h1 : (∑ u ∈ T, (degree A u : ℝ)) ≤ (meet A T).card +
      ∑ u ∈ T, ∑ w ∈ T.erase u, (codegree A u w : ℝ) := by
    exact_mod_cast sum_degree_le A T
  have h2 : ∑ u ∈ T, ∑ w ∈ T.erase u, (codegree A u w : ℝ) ≤ T.card ^ 2 * K := by
    calc ∑ u ∈ T, ∑ w ∈ T.erase u, (codegree A u w : ℝ)
        ≤ ∑ u ∈ T, ∑ w ∈ T.erase u, K := sum_le_sum fun u hu => sum_le_sum fun w hw =>
          hcod u hu w (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm
      _ = T.card * ((T.card - 1 : ℕ) : ℝ) * K := by
          rw [sum_congr rfl (fun u hu => by rw [sum_const, card_erase_of_mem hu]), sum_const]
          simp only [nsmul_eq_mul]; ring
      _ ≤ T.card ^ 2 * K := by
          have : ((T.card - 1 : ℕ) : ℝ) ≤ T.card := by exact_mod_cast Nat.sub_le _ _
          rw [sq]; gcongr
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

theorem alive_iff (ω : Coin V → Bool) {e : Finset V} (he : e ∈ A) :
    e ∈ alive A ω ↔ ∀ u ∈ e, ¬ Dead A ω u := by
  simp [alive, he]

/-- Lower bound on the probability that an alive edge stays alive. -/
theorem prob_alive_ge (ha : 0 ≤ a) {e : Finset V} (he : e ∈ A) (r : ℕ) (her : e.card = r)
    (hdeg : ∀ u ∈ e, (degree A u : ℝ) ≤ D) :
    Real.exp (-(a * (r * D))) ≤ pProb (roundP A a D) (fun ω => e ∈ alive A ω) := by
  rw [pProb_congr (fun ω => alive_iff A ω he), ← her]
  exact prob_notDead_ge A D ha e hdeg

theorem acc_iff (ω : Coin V → Bool) {e : Finset V} (he : e ∈ A) (hne : e.Nonempty) :
    e ∈ acc A ω ↔ ∀ i ∈ (meet A e).disjSum (∅ : Finset V),
      ω i = (fun j => decide (j = Sum.inl e)) i := by
  have hem : e ∈ meet A e := mem_meet.mpr ⟨he, hne.choose, hne.choose_spec, hne.choose_spec⟩
  simp only [acc, mem_filter, he, true_and]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    cases i with
    | inl f =>
      rw [inl_mem_disjSum] at hi
      by_cases hfe : f = e
      · subst hfe; simpa using h1
      · have hfA := (mem_meet.mp hi).1
        have hnd : ¬ Disjoint f e := by
          obtain ⟨_, u, hu1, hu2⟩ := mem_meet.mp hi
          rw [Finset.not_disjoint_iff]; exact ⟨u, hu2, hu1⟩
        simp [h2 f hfA hfe hnd, hfe]
    | inr u => simp at hi
  · intro h
    refine ⟨by simpa using h (Sum.inl e) (inl_mem_disjSum.mpr hem), fun f hfA hfe hnd => ?_⟩
    have hfm : f ∈ meet A e := by
      obtain ⟨u, hu1, hu2⟩ := Finset.not_disjoint_iff.mp hnd
      exact mem_meet.mpr ⟨hfA, u, hu2, hu1⟩
    simpa [hfe] using h (Sum.inl f) (inl_mem_disjSum.mpr hfm)

/-- The exact acceptance probability. -/
theorem prob_acc (ha : 0 ≤ a) {e : Finset V} (he : e ∈ A) (hne : e.Nonempty) :
    pProb (roundP A a D) (fun ω => e ∈ acc A ω) =
      (1 - Real.exp (-a)) * Real.exp (-a) ^ ((meet A e).card - 1) := by
  have hem : e ∈ meet A e := mem_meet.mpr ⟨he, hne.choose, hne.choose_spec, hne.choose_spec⟩
  rw [pProb_congr (fun ω => acc_iff A ω he hne), pProb_cylinder (roundP_isPMF A ha D),
    prod_disjSum]
  simp only [prod_empty, mul_one]
  rw [← mul_prod_erase _ _ hem]
  simp only [decide_true]
  rw [roundP_inl_true A D he]
  congr 1
  rw [prod_congr rfl (g := fun _ => Real.exp (-a)) (fun f hf => by
      have h1 : decide (Sum.inl f = (Sum.inl e : Coin V)) = false := by
        simpa using ne_of_mem_erase hf
      rw [h1]; exact roundP_inl_false A D (mem_meet.mp (mem_of_mem_erase hf)).1),
    prod_const, card_erase_of_mem hem]

/-- Lower bound on the acceptance probability: `≥ (1 - e^{-a}) e^{-a r D}`. -/
theorem prob_acc_ge (ha : 0 ≤ a) {e : Finset V} (he : e ∈ A) (hne : e.Nonempty) (r : ℕ)
    (her : e.card = r) (hdeg : ∀ u ∈ e, (degree A u : ℝ) ≤ D) :
    (1 - Real.exp (-a)) * Real.exp (-(a * (r * D))) ≤
      pProb (roundP A a D) (fun ω => e ∈ acc A ω) := by
  rw [prob_acc A D ha he hne]
  apply mul_le_mul_of_nonneg_left _ (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)])
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h1 : (((meet A e).card - 1 : ℕ) : ℝ) ≤ r * D := by
    have h2 : (((meet A e).card - 1 : ℕ) : ℝ) ≤ (meet A e).card := by
      exact_mod_cast Nat.sub_le _ _
    have h3 : ((meet A e).card : ℝ) ≤ ∑ u ∈ e, (degree A u : ℝ) := by
      exact_mod_cast card_meet_le A e
    have h4 : ∑ u ∈ e, (degree A u : ℝ) ≤ ∑ u ∈ e, D := sum_le_sum hdeg
    rw [sum_const, her, nsmul_eq_mul] at h4
    linarith
  nlinarith

end Prob

end Pseudorandom.Nibble

end FlattenedPS06

/- PseudorandomLib.NibbleDegree -/
section FlattenedPS07
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Degrees after one nibble round

`degP A ω v` counts the alive edges at `v` whose other vertices survive the round; it
dominates the new degree of `v`. We compute its expectation, bound it using codegrees, and
prove a Bernstein-type upper tail for it.
-/

namespace Pseudorandom.Nibble

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

section Expectation

variable (A : Finset (Finset V)) {a : ℝ} (D : ℝ)

theorem degP_eq_sum (ω : Coin V → Bool) (v : V) :
    (degP A ω v : ℝ) = ∑ e ∈ A.filter (v ∈ ·),
      (if ∀ u ∈ e.erase v, ¬ Dead A ω u then (1 : ℝ) else 0) := by
  unfold degP
  have : A.filter (fun e => v ∈ e ∧ ∀ u ∈ e, u ≠ v → ¬ Dead A ω u) =
      (A.filter (v ∈ ·)).filter (fun e => ∀ u ∈ e.erase v, ¬ Dead A ω u) := by
    rw [filter_filter]
    congr 1
    ext e
    simp only [mem_erase]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun u ⟨hu1, hu2⟩ => h2 u hu2 hu1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu1 hu2 => h2 u ⟨hu2, hu1⟩⟩
  rw [this, card_filter]
  push_cast
  rfl

theorem pE_degP (v : V) :
    pE (roundP A a D) (fun ω => (degP A ω v : ℝ)) =
      ∑ e ∈ A.filter (v ∈ ·), pProb (roundP A a D) (fun ω => ∀ u ∈ e.erase v, ¬ Dead A ω u) := by
  simp_rw [degP_eq_sum]
  rw [pE_sum]
  refine sum_congr rfl fun e _ => ?_
  exact (pProb_eq_pE _ _ (fun ω h => if_pos h) (fun ω h => if_neg h)).symm

/-- `E[degP v] ≤ D e^{-a((r-1) D - (r-1)² K)}`. -/
theorem pE_degP_le (ha : 0 ≤ a) (r : ℕ) (huni : IsUniform A r)
    (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (K : ℝ) (hK : 0 ≤ K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (v : V) :
    pE (roundP A a D) (fun ω => (degP A ω v : ℝ)) ≤
      D * Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) := by
  rw [pE_degP]
  have hterm : ∀ e ∈ A.filter (v ∈ ·),
      pProb (roundP A a D) (fun ω => ∀ u ∈ e.erase v, ¬ Dead A ω u) ≤
        Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) := by
    intro e he
    rw [mem_filter] at he
    have hc : (e.erase v).card = r - 1 := by rw [card_erase_of_mem he.2, huni e he.1]
    have := prob_notDead_le A D ha (e.erase v) (fun u _ => hdeg u) K hK
      (fun u _ w _ huw => hcod u w huw)
    rwa [hc] at this
  calc _ ≤ ∑ e ∈ A.filter (v ∈ ·),
        Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) :=
        sum_le_sum hterm
    _ = (degree A v : ℝ) *
        Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) := by
        rw [sum_const, nsmul_eq_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (hdeg v) (Real.exp_pos _).le

end Expectation

/- ## Bounded differences for `degP` -/

section Gap

omit [Fintype V] in
theorem dead_update_inl (A : Finset (Finset V)) (ω : Coin V → Bool) (g : Finset V) (b : Bool)
    (u : V) (h : g ∉ A ∨ u ∉ g) :
    Dead A (Function.update ω (Sum.inl g) b) u ↔ Dead A ω u := by
  unfold Dead
  have h2 : Function.update ω (Sum.inl g) b (Sum.inr u) = ω (Sum.inr u) :=
    Function.update_of_ne (by simp) _ _
  rw [h2]
  constructor
  · rintro (⟨f, hf, huf, hω⟩ | h3)
    · have hfg : f ≠ g := by rintro rfl; rcases h with h | h <;> contradiction
      rw [Function.update_of_ne (by simpa using hfg)] at hω
      exact Or.inl ⟨f, hf, huf, hω⟩
    · exact Or.inr h3
  · rintro (⟨f, hf, huf, hω⟩ | h3)
    · have hfg : f ≠ g := by rintro rfl; rcases h with h | h <;> contradiction
      refine Or.inl ⟨f, hf, huf, ?_⟩
      rw [Function.update_of_ne (by simpa using hfg)]; exact hω
    · exact Or.inr h3

omit [Fintype V] in
theorem dead_update_inr (A : Finset (Finset V)) (ω : Coin V → Bool) (w : V) (b : Bool)
    (u : V) (h : u ≠ w) :
    Dead A (Function.update ω (Sum.inr w) b) u ↔ Dead A ω u := by
  unfold Dead
  have h2 : Function.update ω (Sum.inr w) b (Sum.inr u) = ω (Sum.inr u) :=
    Function.update_of_ne (by simpa using h) _ _
  have h3 : ∀ f : Finset V, Function.update ω (Sum.inr w) b (Sum.inl f) = ω (Sum.inl f) :=
    fun f => Function.update_of_ne (by simp) _ _
  simp only [h2, h3]

omit [Fintype V] [DecidableEq V] in
theorem degP_pred_congr (A : Finset (Finset V)) (ω₁ ω₂ : Coin V → Bool) (v : V) (e : Finset V)
    (h : v ∈ e → ∀ u ∈ e, u ≠ v → (Dead A ω₁ u ↔ Dead A ω₂ u)) :
    (v ∈ e ∧ ∀ u ∈ e, u ≠ v → ¬ Dead A ω₁ u) ↔ (v ∈ e ∧ ∀ u ∈ e, u ≠ v → ¬ Dead A ω₂ u) := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu huv hd => h2 u hu huv ((h h1 u hu huv).mpr hd)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu huv hd => h2 u hu huv ((h h1 u hu huv).mp hd)⟩

/-- The sensitivity of `degP v` to each coin. -/
noncomputable def cDeg (A : Finset (Finset V)) (v : V) : Coin V → ℝ
  | Sum.inl g => if g ∈ A then
      ((A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) else 0
  | Sum.inr w => if w = v then 0 else (codegree A v w : ℝ)

theorem degP_coordGap (A : Finset (Finset V)) (v : V) :
    CoordGap (fun ω => (degP A ω v : ℝ)) (cDeg A v) := by
  intro i ω b b'
  unfold degP
  cases i with
  | inl g =>
    by_cases hg : g ∈ A
    · simp only [cDeg, hg, if_true]
      apply abs_card_filter_sub_le
      intro e heA heB
      apply degP_pred_congr
      intro hve u hu huv
      have hug : u ∉ g := fun hug => heB (mem_filter.mpr ⟨heA, hve, u, hu, huv, hug⟩)
      rw [dead_update_inl A ω g b u (Or.inr hug), dead_update_inl A ω g b' u (Or.inr hug)]
    · simp only [cDeg, hg, if_false]
      have := abs_card_filter_sub_le A _ _ (∅ : Finset (Finset V))
        (fun e _ _ => degP_pred_congr A (Function.update ω (Sum.inl g) b)
          (Function.update ω (Sum.inl g) b') v e (fun _ u _ _ => by
            rw [dead_update_inl A ω g b u (Or.inl hg), dead_update_inl A ω g b' u (Or.inl hg)]))
      simpa using this
  | inr w =>
    by_cases hw : w = v
    · subst hw
      simp only [cDeg, if_true]
      have := abs_card_filter_sub_le A _ _ (∅ : Finset (Finset V))
        (fun e _ _ => degP_pred_congr A (Function.update ω (Sum.inr w) b)
          (Function.update ω (Sum.inr w) b') w e (fun _ u _ huv => by
            rw [dead_update_inr A ω w b u huv, dead_update_inr A ω w b' u huv]))
      simpa using this
    · simp only [cDeg, hw, if_false]
      unfold codegree
      apply abs_card_filter_sub_le
      intro e heA heB
      apply degP_pred_congr
      intro hve u hu huv
      have huw : u ≠ w := by
        rintro rfl
        exact heB (mem_filter.mpr ⟨heA, hve, hu⟩)
      rw [dead_update_inr A ω w b u huw, dead_update_inr A ω w b' u huw]

end Gap

/- ## The upper tail of `degP` -/

section Tail

variable (A : Finset (Finset V)) {a : ℝ} (D : ℝ)

omit [Fintype V] in
theorem cDeg_nonneg (v : V) (i : Coin V) : 0 ≤ cDeg A v i := by
  cases i <;> simp only [cDeg] <;> split_ifs <;> positivity

omit [Fintype V] in
theorem cDeg_le (r : ℕ) (huni : IsUniform A r) (hr : 1 ≤ r) (K : ℝ) (hK : 0 ≤ K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (v : V) (i : Coin V) :
    cDeg A v i ≤ r * K := by
  cases i with
  | inl g =>
    simp only [cDeg]
    split_ifs with hg
    · have hsub : A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g) ⊆
          (g.erase v).biUnion (fun u => A.filter (fun e => v ∈ e ∧ u ∈ e)) := by
        intro e he
        simp only [mem_filter] at he
        obtain ⟨heA, hve, u, hue, huv, hug⟩ := he
        exact mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨huv, hug⟩, mem_filter.mpr ⟨heA, hve, hue⟩⟩
      have h1 := (card_le_card hsub).trans card_biUnion_le
      have h2 : ((A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) ≤
          ∑ u ∈ g.erase v, (codegree A v u : ℝ) := by
        unfold codegree; exact_mod_cast h1
      have h3 : ∑ u ∈ g.erase v, (codegree A v u : ℝ) ≤ ∑ u ∈ g.erase v, K :=
        sum_le_sum fun u hu => hcod v u (ne_of_mem_erase hu).symm
      have h4 : ((g.erase v).card : ℝ) ≤ r := by
        have := card_erase_le (s := g) (a := v)
        rw [huni g hg] at this
        exact_mod_cast this
      rw [sum_const, nsmul_eq_mul] at h3
      nlinarith
    · have : (0 : ℝ) ≤ r := by positivity
      positivity
  | inr w =>
    simp only [cDeg]
    split_ifs with hw
    · positivity
    · have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have := hcod v w (Ne.symm hw)
      nlinarith

omit [Fintype V] in
theorem sum_card_filter_meet_le (r : ℕ) (huni : IsUniform A r)
    (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (v : V) :
    ∑ g ∈ A, ((A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) ≤ r * D * D := by
  have hswap : ∑ g ∈ A, ((A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) =
      ∑ e ∈ A, ((A.filter (fun g => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) := by
    simp_rw [card_filter]
    push_cast
    exact sum_comm
  rw [hswap]
  have hterm : ∀ e ∈ A, ((A.filter (fun g => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) ≤
      if v ∈ e then r * D else 0 := by
    intro e he
    split_ifs with hve
    · have hsub : A.filter (fun g => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g) ⊆ meet A (e.erase v) := by
        intro g hg
        simp only [mem_filter] at hg
        obtain ⟨hgA, _, u, hue, huv, hug⟩ := hg
        exact mem_meet.mpr ⟨hgA, u, mem_erase.mpr ⟨huv, hue⟩, hug⟩
      have h1 : ((A.filter (fun g => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) ≤
          ∑ u ∈ e.erase v, (degree A u : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_meet_le A _)
      have h2 : ∑ u ∈ e.erase v, (degree A u : ℝ) ≤ ∑ u ∈ e.erase v, D :=
        sum_le_sum fun u _ => hdeg u
      have h3 : ((e.erase v).card : ℝ) ≤ r := by
        have := card_erase_le (s := e) (a := v)
        rw [huni e he] at this
        exact_mod_cast this
      have hD : 0 ≤ D := (Nat.cast_nonneg _).trans (hdeg v)
      rw [sum_const, nsmul_eq_mul] at h2
      nlinarith
    · have : A.filter (fun g => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g) = ∅ := by
        ext g; simp [hve]
      simp [this]
  calc _ ≤ ∑ e ∈ A, (if v ∈ e then r * D else 0) := sum_le_sum hterm
    _ = (degree A v : ℝ) * (r * D) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
    _ ≤ D * (r * D) := by
        have hD : 0 ≤ D := (Nat.cast_nonneg _).trans (hdeg v)
        exact mul_le_mul_of_nonneg_right (hdeg v) (by positivity)
    _ = r * D * D := by ring

theorem sum_q_cDeg_sq_le (ha : 0 ≤ a) (hD : 0 ≤ D) (r : ℕ) (huni : IsUniform A r) (hr : 1 ≤ r)
    (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (K : ℝ) (hK : 0 ≤ K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (v : V) :
    ∑ i, qTrue A a D i * cDeg A v i ^ 2 ≤ 2 * a * r ^ 2 * K * D ^ 2 := by
  have hcle := cDeg_le A r huni hr K hK hcod v
  have hc0 := cDeg_nonneg A v
  rw [Fintype.sum_sum_type]
  -- edge coins
  have h1 : ∑ g : Finset V, qTrue A a D (Sum.inl g) * cDeg A v (Sum.inl g) ^ 2 ≤
      a * (r * K) * (r * D * D) := by
    have hpt : ∀ g : Finset V, qTrue A a D (Sum.inl g) * cDeg A v (Sum.inl g) ^ 2 ≤
        a * (r * K) * cDeg A v (Sum.inl g) := by
      intro g
      have hq : qTrue A a D (Sum.inl g) ≤ a ∨ cDeg A v (Sum.inl g) = 0 := by
        by_cases hg : g ∈ A
        · left; simp only [qTrue, hg, if_true]; linarith [Real.one_sub_le_exp_neg a]
        · right; simp [cDeg, hg]
      have hq0 := (qTrue_mem A ha D (Sum.inl g)).1
      rcases hq with hq | hq
      · have := hcle (Sum.inl g)
        have := hc0 (Sum.inl g)
        calc _ = qTrue A a D (Sum.inl g) * cDeg A v (Sum.inl g) * cDeg A v (Sum.inl g) := by
              ring
          _ ≤ a * cDeg A v (Sum.inl g) * (r * K) := by gcongr
          _ = _ := by ring
      · rw [hq]; simp
    have hsum : ∑ g : Finset V, cDeg A v (Sum.inl g) ≤ r * D * D := by
      have : ∑ g : Finset V, cDeg A v (Sum.inl g) =
          ∑ g ∈ A, ((A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) := by
        simp only [cDeg]
        rw [← sum_filter]
        simp
      rw [this]
      exact sum_card_filter_meet_le A D r huni hdeg v
    calc _ ≤ ∑ g : Finset V, a * (r * K) * cDeg A v (Sum.inl g) := sum_le_sum fun g _ => hpt g
      _ = a * (r * K) * ∑ g : Finset V, cDeg A v (Sum.inl g) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  -- vertex coins
  have h2 : ∑ w : V, qTrue A a D (Sum.inr w) * cDeg A v (Sum.inr w) ^ 2 ≤
      (a * D) * (r * K) * (r * D) := by
    have hpt : ∀ w : V, qTrue A a D (Sum.inr w) * cDeg A v (Sum.inr w) ^ 2 ≤
        (a * D) * (r * K) * cDeg A v (Sum.inr w) := by
      intro w
      have hq : qTrue A a D (Sum.inr w) ≤ a * D := by
        simp only [qTrue]
        have h3 := Real.one_sub_le_exp_neg (a * max 0 (D - degree A w))
        have h4 : max 0 (D - degree A w) ≤ D := max_le hD (by linarith [Nat.cast_nonneg (α := ℝ) (degree A w)])
        have h5 : a * max 0 (D - degree A w) ≤ a * D := mul_le_mul_of_nonneg_left h4 ha
        linarith
      have hq0 := (qTrue_mem A ha D (Sum.inr w)).1
      have := hcle (Sum.inr w)
      have := hc0 (Sum.inr w)
      calc _ = qTrue A a D (Sum.inr w) * cDeg A v (Sum.inr w) * cDeg A v (Sum.inr w) := by ring
        _ ≤ (a * D) * cDeg A v (Sum.inr w) * (r * K) := by gcongr
        _ = _ := by ring
    have hsum : ∑ w : V, cDeg A v (Sum.inr w) ≤ r * D := by
      have : ∑ w : V, cDeg A v (Sum.inr w) = ∑ w ∈ univ.erase v, (codegree A v w : ℝ) := by
        rw [← add_sum_erase _ _ (mem_univ v)]
        simp only [cDeg, if_true, zero_add]
        refine sum_congr rfl fun w hw => ?_
        rw [if_neg (ne_of_mem_erase hw)]
      rw [this]
      have h3 := sum_codegree_erase A r huni v
      have h4 : ∑ w ∈ univ.erase v, (codegree A v w : ℝ) = ((r - 1 : ℕ) : ℝ) * degree A v := by
        exact_mod_cast h3
      rw [h4]
      have h5 : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
      have := hdeg v
      have : (0 : ℝ) ≤ degree A v := Nat.cast_nonneg _
      nlinarith
    calc _ ≤ ∑ w : V, (a * D) * (r * K) * cDeg A v (Sum.inr w) := sum_le_sum fun w _ => hpt w
      _ = (a * D) * (r * K) * ∑ w : V, cDeg A v (Sum.inr w) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  calc _ ≤ a * (r * K) * (r * D * D) + (a * D) * (r * K) * (r * D) := add_le_add h1 h2
    _ = 2 * a * r ^ 2 * K * D ^ 2 := by ring

/-- **Upper tail of `degP`**:
`P(degP v ≥ E[degP v] + λ) ≤ exp(-λ² / (2 (2 a r² K D² + r K λ)))`. -/
theorem degP_tail (ha : 0 ≤ a) (hD : 0 ≤ D) (r : ℕ) (hr : 1 ≤ r) (huni : IsUniform A r)
    (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (K : ℝ) (hK : 0 < K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (v : V) (lam : ℝ) (hlam : 0 < lam) :
    pProb (roundP A a D) (fun ω => lam ≤ (degP A ω v : ℝ) -
        pE (roundP A a D) (fun ω => (degP A ω v : ℝ))) ≤
      Real.exp (-(lam ^ 2 / (2 * (2 * a * r ^ 2 * K * D ^ 2 + r * K * lam)))) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have h := pE_upper_tail (roundP A a D) (roundP_isPMF A ha D) (fun ω => (degP A ω v : ℝ))
    (cDeg A v) (qTrue A a D) (fun _ => {true}) (r * K) (by positivity)
    (fun i => ⟨cDeg_nonneg A v i, cDeg_le A r huni hr K hK.le hcod v i⟩) (degP_coordGap A v)
    (by
      intro i ω b b' hb hb'
      simp only [mem_singleton] at hb hb'
      rw [Bool.eq_false_iff.mpr hb, Bool.eq_false_iff.mpr hb'])
    (fun i => by simp [roundP]) lam hlam
  refine h.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have hV := sum_q_cDeg_sq_le A D ha hD r huni hr hdeg K hK.le hcod v
  have hV0 : 0 ≤ ∑ i, qTrue A a D i * cDeg A v i ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (qTrue_mem A ha D i).1 (sq_nonneg _)
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  nlinarith

end Tail

end Pseudorandom.Nibble

end FlattenedPS07

/- PseudorandomLib.NibbleIterate -/
section FlattenedPS08
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Iterating the nibble

We first summarise one round on a *good* state (all degrees at most `D`): an alive edge is
accepted with probability at least `(1 - e^{-a}) e^{-a r D}`, and it stays alive while all new
degrees stay below `D'` with probability at least `e^{-a r D} - β`.

Then we run the rounds one after the other. The state of the process is a pair `(A, M)` of
alive edges and the matching built so far, and the law of the state after `t` rounds is a
probability mass function `proc H a D t` on the finite type of states. If a state is not good,
the process simply stops there.
-/

namespace Pseudorandom.Nibble

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/- ## One round on a good state -/

section Round

variable (A : Finset (Finset V)) {a D : ℝ}

/-- Union bound for the new degrees. -/
theorem round_bad_le (ha : 0 ≤ a) (hD : 0 ≤ D) (r : ℕ) (hr : 1 ≤ r) (huni : IsUniform A r)
    (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (K : ℝ) (hK : 0 < K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (lam D' : ℝ) (hlam : 0 < lam)
    (hD' : D * Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) + lam ≤ D')
    (U : Finset V) (hU : ∀ e ∈ A, e ⊆ U) :
    pProb (roundP A a D) (fun ω => ∃ v, D' < degree (alive A ω) v) ≤
      U.card * Real.exp (-(lam ^ 2 / (2 * (2 * a * r ^ 2 * K * D ^ 2 + r * K * lam)))) := by
  have hP := roundP_isPMF A ha D
  have hsub : ∀ ω, (∃ v, D' < degree (alive A ω) v) →
      ∃ v ∈ U, lam ≤ (degP A ω v : ℝ) - pE (roundP A a D) (fun ω => (degP A ω v : ℝ)) := by
    rintro ω ⟨v, hv⟩
    have hEle := pE_degP_le A D ha r huni hdeg K hK.le hcod v
    have h1 : (degree (alive A ω) v : ℝ) ≤ degP A ω v := by
      exact_mod_cast degree_alive_le_degP A ω v
    have hD'pos : 0 < D' := by
      have : 0 ≤ D * Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) :=
        mul_nonneg hD (Real.exp_pos _).le
      linarith
    have hvU : v ∈ U := by
      have hpos : 0 < degree (alive A ω) v := by
        have : (0 : ℝ) < degree (alive A ω) v := lt_trans hD'pos hv
        exact_mod_cast this
      unfold degree at hpos
      obtain ⟨e, he⟩ := card_pos.mp hpos
      rw [mem_filter] at he
      exact hU e (alive_subset A ω he.1) he.2
    exact ⟨v, hvU, by linarith⟩
  calc _ ≤ pProb (roundP A a D) (fun ω => ∃ v ∈ U,
        lam ≤ (degP A ω v : ℝ) - pE (roundP A a D) (fun ω => (degP A ω v : ℝ))) :=
        pProb_mono hP hsub
    _ ≤ ∑ v ∈ U, pProb (roundP A a D) (fun ω =>
        lam ≤ (degP A ω v : ℝ) - pE (roundP A a D) (fun ω => (degP A ω v : ℝ))) :=
        pProb_exists_le hP U _
    _ ≤ ∑ v ∈ U, Real.exp (-(lam ^ 2 / (2 * (2 * a * r ^ 2 * K * D ^ 2 + r * K * lam)))) :=
        sum_le_sum fun v _ => degP_tail A D ha hD r hr huni hdeg K hK hcod v lam hlam
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- An alive edge stays alive and the state stays good with probability `≥ e^{-a r D} - β`. -/
theorem round_alive_good_ge (ha : 0 ≤ a) (hD : 0 ≤ D) (r : ℕ) (hr : 1 ≤ r)
    (huni : IsUniform A r) (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (K : ℝ) (hK : 0 < K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (lam D' : ℝ) (hlam : 0 < lam)
    (hD' : D * Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) + lam ≤ D')
    (U : Finset V) (hU : ∀ e ∈ A, e ⊆ U) {e : Finset V} (he : e ∈ A) :
    Real.exp (-(a * (r * D))) -
        U.card * Real.exp (-(lam ^ 2 / (2 * (2 * a * r ^ 2 * K * D ^ 2 + r * K * lam)))) ≤
      pProb (roundP A a D) (fun ω => e ∈ alive A ω ∧ ∀ v, (degree (alive A ω) v : ℝ) ≤ D') := by
  have hP := roundP_isPMF A ha D
  have h1 := prob_alive_ge A D ha he r (huni e he) (fun u _ => hdeg u)
  have h2 := round_bad_le A ha hD r hr huni hdeg K hK hcod lam D' hlam hD' U hU
  have h3 : pProb (roundP A a D) (fun ω => e ∈ alive A ω) ≤
      pProb (roundP A a D) (fun ω => e ∈ alive A ω ∧ ∀ v, (degree (alive A ω) v : ℝ) ≤ D') +
      pProb (roundP A a D) (fun ω => ∃ v, D' < degree (alive A ω) v) := by
    refine (pProb_mono hP (T := fun ω => (e ∈ alive A ω ∧ ∀ v, (degree (alive A ω) v : ℝ) ≤ D') ∨
      ∃ v, D' < degree (alive A ω) v) ?_).trans (pProb_or_le hP _ _)
    intro ω h
    by_cases hg : ∀ v, (degree (alive A ω) v : ℝ) ≤ D'
    · exact Or.inl ⟨h, hg⟩
    · push_neg at hg; exact Or.inr hg
  linarith

end Round

/- ## The process -/

/-- States: alive edges and the matching built so far. -/
abbrev State (V : Type*) := Finset (Finset V) × Finset (Finset V)

/-- A state is good if all degrees are at most `D`. -/
def Good (D : ℝ) (A : Finset (Finset V)) : Prop := ∀ v, (degree A v : ℝ) ≤ D

/-- The state after a round with coins `ω`. -/
def next (S : State V) (ω : Coin V → Bool) : State V := (alive S.1 ω, S.2 ∪ acc S.1 ω)

/-- The invariant of the process. -/
def Inv (H : Finset (Finset V)) (S : State V) : Prop :=
  S.1 ⊆ H ∧ S.2 ⊆ H ∧ IsMatching S.2 ∧ ∀ f ∈ S.1, ∀ g ∈ S.2, Disjoint f g

open Classical in
/-- One step of the process, as a transformation of probability mass functions on states. -/
noncomputable def step (a D : ℝ) (μ : State V → ℝ) : State V → ℝ := fun S' =>
  ∑ S, μ S * (if Good D S.1 then
    pE (roundP S.1 a D) (fun ω => if next S ω = S' then 1 else 0)
    else if S = S' then 1 else 0)

open Classical in
/-- The law of the state after `t` rounds. -/
noncomputable def proc (H : Finset (Finset V)) (a D : ℕ → ℝ) : ℕ → State V → ℝ
  | 0 => fun S => if S = (H, ∅) then 1 else 0
  | t + 1 => step (a t) (D t) (proc H a D t)

open Classical in
theorem step_sum (a D : ℝ) (μ : State V → ℝ) (g : State V → ℝ) :
    ∑ S', step a D μ S' * g S' =
      ∑ S, μ S * (if Good D S.1 then pE (roundP S.1 a D) (fun ω => g (next S ω)) else g S) := by
  unfold step
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp_rw [mul_assoc]
  rw [← mul_sum]
  congr 1
  split_ifs with hg
  · have : ∀ S', pE (roundP S.1 a D) (fun ω => if next S ω = S' then (1 : ℝ) else 0) * g S' =
        pE (roundP S.1 a D) (fun ω => (if next S ω = S' then (1 : ℝ) else 0) * g S') := by
      intro S'
      rw [mul_comm, ← pE_const_mul]
      congr 1; funext ω; ring
    simp_rw [this]
    rw [← pE_sum]
    congr 1; funext ω
    simp
  · simp

theorem step_nonneg (a D : ℝ) (ha : 0 ≤ a) {μ : State V → ℝ} (hμ : ∀ S, 0 ≤ μ S) (S' : State V) :
    0 ≤ step a D μ S' := by
  classical
  unfold step
  refine sum_nonneg fun S _ => mul_nonneg (hμ S) ?_
  split_ifs
  · exact pE_nonneg (roundP_isPMF S.1 ha D) fun ω => by split_ifs <;> norm_num
  · norm_num
  · norm_num

theorem inv_next {H : Finset (Finset V)} {S : State V} (hS : Inv H S) (ω : Coin V → Bool) :
    Inv H (next S ω) := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  refine ⟨(alive_subset _ ω).trans h1, union_subset h2 ((acc_subset _ ω).trans h1), ?_, ?_⟩
  · intro e he f hf hef
    simp only [next] at he hf
    rw [mem_union] at he hf
    rcases he with he | he <;> rcases hf with hf | hf
    · exact h3 e he f hf hef
    · exact (h4 f (acc_subset _ ω hf) e he).symm
    · exact h4 e (acc_subset _ ω he) f hf
    · exact acc_isMatching _ ω e he f hf hef
  · intro f hf g hg
    simp only [next] at hf hg
    rw [mem_union] at hg
    rcases hg with hg | hg
    · exact h4 f (alive_subset _ ω hf) g hg
    · exact disjoint_alive_acc _ ω f hf g hg

/- ## Properties of the process -/

/-- The hypotheses under which the process is analysed. -/
structure Params (H : Finset (Finset V)) (r : ℕ) (K : ℝ) (U : Finset V) (a D lam : ℕ → ℝ) :
    Prop where
  hr : 1 ≤ r
  huni : IsUniform H r
  hK : 0 < K
  hcod : ∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ K
  hU : ∀ e ∈ H, e ⊆ U
  ha : ∀ t, 0 ≤ a t
  hD : ∀ t, 0 ≤ D t
  hlam : ∀ t, 0 < lam t
  hstep : ∀ t, D t * Real.exp (-(a t * (((r - 1 : ℕ) : ℝ) * D t - ((r - 1 : ℕ) : ℝ) ^ 2 * K)))
    + lam t ≤ D (t + 1)
  hdeg0 : ∀ v, (degree H v : ℝ) ≤ D 0

/-- The failure probability of a round. -/
noncomputable def beta (r : ℕ) (K : ℝ) (U : Finset V) (a D lam : ℕ → ℝ) (t : ℕ) : ℝ :=
  U.card * Real.exp (-(lam t ^ 2 / (2 * (2 * a t * r ^ 2 * K * D t ^ 2 + r * K * lam t))))

/-- Lower bound for the probability that a fixed edge is alive (and the state good). -/
noncomputable def Lseq (r : ℕ) (K : ℝ) (U : Finset V) (a D lam : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => Lseq r K U a D lam t * Real.exp (-(a t * (r * D t))) - beta r K U a D lam t

variable {H : Finset (Finset V)} {r : ℕ} {K : ℝ} {U : Finset V} {a D lam : ℕ → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem beta_nonneg (t : ℕ) : 0 ≤ beta r K U a D lam t := by
  unfold beta; positivity

theorem proc_nonneg (P : Params H r K U a D lam) : ∀ t S, 0 ≤ proc H a D t S
  | 0, S => by simp only [proc]; split_ifs <;> norm_num
  | t + 1, S => step_nonneg _ _ (P.ha t) (proc_nonneg P t) S

theorem proc_sum (P : Params H r K U a D lam) : ∀ t, ∑ S, proc H a D t S = 1
  | 0 => by simp [proc]
  | t + 1 => by
    classical
    have h := step_sum (a t) (D t) (proc H a D t) (fun _ => 1)
    simp only [mul_one] at h
    simp only [proc]
    rw [h]
    calc _ = ∑ S, proc H a D t S := by
          refine sum_congr rfl fun S _ => ?_
          split_ifs
          · rw [pE_const (roundP_isPMF _ (P.ha t) _), mul_one]
          · rw [mul_one]
      _ = 1 := proc_sum P t

theorem proc_inv (P : Params H r K U a D lam) : ∀ t S, proc H a D t S ≠ 0 → Inv H S
  | 0, S => by
    intro h
    simp only [proc] at h
    split_ifs at h with hS
    · subst hS
      refine ⟨subset_refl _, empty_subset _, ?_, ?_⟩
      · intro e he; simp at he
      · intro f _ g hg; simp at hg
    · exact absurd rfl h
  | t + 1, S' => by
    classical
    intro h
    by_contra hinv
    apply h
    simp only [proc, step]
    refine sum_eq_zero fun S _ => ?_
    by_cases hμ : proc H a D t S = 0
    · rw [hμ, zero_mul]
    · have hS := proc_inv P t S hμ
      split_ifs with hg hSS
      · have : (fun ω => if next S ω = S' then (1 : ℝ) else 0) = fun _ => 0 := by
          funext ω
          rw [if_neg]
          intro heq
          exact hinv (heq ▸ inv_next hS ω)
        rw [this, pE_const (roundP_isPMF _ (P.ha t) _), mul_zero]
      · exact absurd (hSS ▸ hS) hinv
      · rw [mul_zero]

omit [Fintype V] in
theorem Params.uni_of_sub (P : Params H r K U a D lam) {A : Finset (Finset V)} (h : A ⊆ H) :
    IsUniform A r := fun e he => P.huni e (h he)

omit [Fintype V] in
theorem Params.cod_of_sub (P : Params H r K U a D lam) {A : Finset (Finset V)} (h : A ⊆ H) :
    ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K := fun u w huw =>
  le_trans (by exact_mod_cast codegree_mono h u w) (P.hcod u w huw)

open Classical in
/-- The probability that a fixed edge is alive in a good state after `t` rounds. -/
theorem alive_ge (P : Params H r K U a D lam) {e : Finset V} (he : e ∈ H) : ∀ t,
    Lseq r K U a D lam t ≤
      ∑ S, proc H a D t S * (if e ∈ S.1 ∧ Good (D t) S.1 then 1 else 0)
  | 0 => by
    simp only [proc, Lseq]
    rw [sum_eq_single (H, ∅)]
    · simp only [if_true, one_mul]
      rw [if_pos ⟨he, P.hdeg0⟩]
    · intro S _ hS; rw [if_neg hS, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  | t + 1 => by
    have ih := alive_ge P he t
    simp only [proc]
    rw [step_sum]
    have hper : ∀ S, proc H a D t S *
        (if e ∈ S.1 ∧ Good (D t) S.1 then 1 else 0) * Real.exp (-(a t * (r * D t))) -
          proc H a D t S * beta r K U a D lam t ≤
        proc H a D t S * (if Good (D t) S.1 then pE (roundP S.1 (a t) (D t))
          (fun ω => if e ∈ (next S ω).1 ∧ Good (D (t + 1)) (next S ω).1 then 1 else 0)
          else if e ∈ S.1 ∧ Good (D (t + 1)) S.1 then 1 else 0) := by
      intro S
      have hμ0 := proc_nonneg P t S
      have hb := beta_nonneg (r := r) (K := K) (U := U) (a := a) (D := D) (lam := lam) t
      by_cases hμ : proc H a D t S = 0
      · simp [hμ]
      have hS := proc_inv P t S hμ
      rw [mul_assoc, ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ hμ0
      by_cases hg : Good (D t) S.1
      · rw [if_pos hg]
        by_cases heS : e ∈ S.1
        · rw [if_pos ⟨heS, hg⟩, one_mul]
          have hround := round_alive_good_ge S.1 (P.ha t) (P.hD t) r P.hr (P.uni_of_sub hS.1)
            hg K P.hK (P.cod_of_sub hS.1) (lam t) (D (t + 1)) (P.hlam t) (P.hstep t) U
            (fun f hf => P.hU f (hS.1 hf)) heS
          rw [← pProb_eq_pE _ _ (fun ω h => if_pos h) (fun ω h => if_neg h)]
          exact hround
        · rw [if_neg (fun h => heS h.1), zero_mul, zero_sub]
          have := pE_nonneg (roundP_isPMF S.1 (P.ha t) (D t))
            (f := fun ω => if e ∈ (next S ω).1 ∧ Good (D (t + 1)) (next S ω).1 then (1 : ℝ) else 0)
            (fun ω => by dsimp (config := { failIfUnchanged := false }) only; split_ifs <;> norm_num)
          linarith
      · rw [if_neg hg, if_neg (show ¬(e ∈ S.1 ∧ Good (D t) S.1) from fun h => hg h.2), zero_mul,
          zero_sub]
        have : (0 : ℝ) ≤ if e ∈ S.1 ∧ Good (D (t + 1)) S.1 then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
    calc Lseq r K U a D lam (t + 1)
        = Lseq r K U a D lam t * Real.exp (-(a t * (r * D t))) - beta r K U a D lam t := rfl
      _ ≤ (∑ S, proc H a D t S * (if e ∈ S.1 ∧ Good (D t) S.1 then 1 else 0)) *
            Real.exp (-(a t * (r * D t))) - beta r K U a D lam t := by
          gcongr
      _ = ∑ S, (proc H a D t S * (if e ∈ S.1 ∧ Good (D t) S.1 then 1 else 0) *
            Real.exp (-(a t * (r * D t))) - proc H a D t S * beta r K U a D lam t) := by
          rw [sum_sub_distrib, ← sum_mul, ← sum_mul, proc_sum P t, one_mul]
      _ ≤ _ := sum_le_sum fun S _ => hper S

open Classical in
/-- The probability that a fixed edge is in the matching after `T` rounds. -/
theorem inM_ge (P : Params H r K U a D lam) {e : Finset V} (he : e ∈ H) : ∀ T,
    ∑ t ∈ range T, Lseq r K U a D lam t * ((1 - Real.exp (-a t)) * Real.exp (-(a t * (r * D t))))
      ≤ ∑ S, proc H a D T S * (if e ∈ S.2 then 1 else 0)
  | 0 => by
    simp only [range_zero, sum_empty, proc]
    exact sum_nonneg fun S _ => by split_ifs <;> norm_num
  | T + 1 => by
    have ih := inM_ge P he T
    have hal := alive_ge P he T
    have hne : e.Nonempty := by
      rw [← card_pos, P.huni e he]; exact P.hr
    set acc0 := (1 - Real.exp (-a T)) * Real.exp (-(a T * (r * D T))) with hacc0
    have hacc_nonneg : 0 ≤ acc0 := by
      have : Real.exp (-a T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [P.ha T])
      have : 0 ≤ 1 - Real.exp (-a T) := by linarith
      positivity
    simp only [proc]
    rw [step_sum, sum_range_succ]
    have hper : ∀ S, proc H a D T S * (if e ∈ S.2 then 1 else 0) +
        proc H a D T S * (if e ∈ S.1 ∧ Good (D T) S.1 then 1 else 0) * acc0 ≤
        proc H a D T S * (if Good (D T) S.1 then pE (roundP S.1 (a T) (D T))
          (fun ω => if e ∈ (next S ω).2 then 1 else 0)
          else if e ∈ S.2 then 1 else 0) := by
      intro S
      have hμ0 := proc_nonneg P T S
      by_cases hμ : proc H a D T S = 0
      · simp [hμ]
      have hS := proc_inv P T S hμ
      rw [mul_assoc, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ hμ0
      by_cases hg : Good (D T) S.1
      · rw [if_pos hg]
        by_cases heM : e ∈ S.2
        · have heA : e ∉ S.1 := by
            intro heA
            have := hS.2.2.2 e heA e heM
            rw [disjoint_self_iff_empty] at this
            exact hne.ne_empty this
          rw [if_pos heM, if_neg (fun h => heA h.1), zero_mul, add_zero]
          have : (fun ω => if e ∈ (next S ω).2 then (1 : ℝ) else 0) = fun _ => 1 := by
            funext ω; rw [if_pos]; simp [next, heM]
          rw [this, pE_const (roundP_isPMF _ (P.ha T) _)]
        · rw [if_neg heM, zero_add]
          have heq : (fun ω => if e ∈ (next S ω).2 then (1 : ℝ) else 0) =
              fun ω => if e ∈ acc S.1 ω then 1 else 0 := by
            funext ω
            simp [next, heM]
          rw [heq, ← pProb_eq_pE _ _ (fun ω h => if_pos h) (fun ω h => if_neg h)]
          by_cases heA : e ∈ S.1
          · rw [if_pos ⟨heA, hg⟩, one_mul]
            exact prob_acc_ge S.1 (D T) (P.ha T) heA hne r (P.huni e he) (fun u _ => hg u)
          · rw [if_neg (fun h => heA h.1), zero_mul]
            exact pProb_nonneg (roundP_isPMF _ (P.ha T) _) _
      · rw [if_neg hg, if_neg (show ¬(e ∈ S.1 ∧ Good (D T) S.1) from fun h => hg h.2), zero_mul,
          add_zero]
    calc _ ≤ (∑ S, proc H a D T S * (if e ∈ S.2 then 1 else 0)) +
          (∑ S, proc H a D T S * (if e ∈ S.1 ∧ Good (D T) S.1 then 1 else 0)) * acc0 := by
          gcongr
      _ = ∑ S, (proc H a D T S * (if e ∈ S.2 then 1 else 0) +
          proc H a D T S * (if e ∈ S.1 ∧ Good (D T) S.1 then 1 else 0) * acc0) := by
          rw [sum_add_distrib, sum_mul]
      _ ≤ _ := sum_le_sum fun S _ => hper S

/- ## The output: a random matching -/

/-- The law of the matching after `T` rounds. -/
noncomputable def outM (H : Finset (Finset V)) (a D : ℕ → ℝ) (T : ℕ) :
    Finset (Finset V) → ℝ :=
  fun M => ∑ A : Finset (Finset V), proc H a D T (A, M)

theorem outM_nonneg (P : Params H r K U a D lam) (T : ℕ) (M : Finset (Finset V)) :
    0 ≤ outM H a D T M :=
  sum_nonneg fun _ _ => proc_nonneg P T _

theorem outM_sum (P : Params H r K U a D lam) (T : ℕ) : ∑ M, outM H a D T M = 1 := by
  unfold outM
  rw [sum_comm, ← proc_sum P T, ← Fintype.sum_prod_type']

theorem outM_support (P : Params H r K U a D lam) (T : ℕ) (M : Finset (Finset V))
    (h : outM H a D T M ≠ 0) : IsMatching M ∧ M ⊆ H := by
  unfold outM at h
  obtain ⟨_, _, hA⟩ := exists_ne_zero_of_sum_ne_zero h
  have := proc_inv P T _ hA
  exact ⟨this.2.2.1, this.2.1⟩

open Classical in
theorem outM_marginal (P : Params H r K U a D lam) (T : ℕ) {e : Finset V} (he : e ∈ H) :
    ∑ t ∈ range T, Lseq r K U a D lam t * ((1 - Real.exp (-a t)) * Real.exp (-(a t * (r * D t))))
      ≤ ∑ M, outM H a D T M * (if e ∈ M then 1 else 0) := by
  refine (inM_ge P he T).trans (le_of_eq ?_)
  unfold outM
  simp_rw [sum_mul]
  rw [sum_comm, ← Fintype.sum_prod_type']

end Pseudorandom.Nibble

end FlattenedPS08

/- PseudorandomLib.Asymptotics -/
section FlattenedPS09
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Elementary asymptotic facts used to choose `Δ₀`

All statements are of the form eventually (as `D → ∞`) some explicit inequality holds.
-/

namespace Pseudorandom

open Filter Asymptotics

/-- `C ≤ D^c` eventually, for `c > 0`. -/
theorem eventually_const_le_rpow {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ D : ℝ in atTop, C ≤ D ^ c :=
  (tendsto_rpow_atTop hc).eventually_ge_atTop C

/-- `C log D ≤ D^c` eventually, for `c > 0`. -/
theorem eventually_mul_log_le_rpow {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ D : ℝ in atTop, C * Real.log D ≤ D ^ c := by
  have h := (isLittleO_log_rpow_atTop hc).bound (c := 1 / (|C| + 1)) (by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with D hD hD1
  have hlog : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hpow : 0 ≤ D ^ c := Real.rpow_nonneg (by linarith) c
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg hpow] at hD
  calc C * Real.log D ≤ |C| * Real.log D :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hlog
    _ ≤ |C| * (1 / (|C| + 1) * D ^ c) := mul_le_mul_of_nonneg_left hD (abs_nonneg C)
    _ = (|C| / (|C| + 1)) * D ^ c := by ring
    _ ≤ 1 * D ^ c := by
        apply mul_le_mul_of_nonneg_right _ hpow
        rw [div_le_one (by positivity)]; linarith
    _ = D ^ c := one_mul _

/-- `D^σ ≤ c D^γ` eventually, for `σ < γ` and `c > 0`. -/
theorem eventually_rpow_le_mul_rpow {σ γ c : ℝ} (hσγ : σ < γ) (hc : 0 < c) :
    ∀ᶠ D : ℝ in atTop, D ^ σ ≤ c * D ^ γ := by
  filter_upwards [eventually_const_le_rpow (sub_pos.mpr hσγ) (1 / c),
    eventually_gt_atTop (0 : ℝ)] with D hD hD0
  have h1 : D ^ γ = D ^ σ * D ^ (γ - σ) := by
    rw [← Real.rpow_add hD0]; ring_nf
  rw [h1]
  have h2 : 0 < D ^ σ := Real.rpow_pos_of_pos hD0 σ
  calc D ^ σ = c * (D ^ σ * (1 / c)) := by field_simp
    _ ≤ c * (D ^ σ * D ^ (γ - σ)) := by gcongr

end Pseudorandom

end FlattenedPS09

/- PseudorandomLib.NibbleMarginal -/
section FlattenedPS10
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # The nibble produces a random matching with almost uniform marginals

**Theorem (nibble marginals).** Let `r ≥ 2` and `ρ > 0`, `κ, σ ≥ 0` with
`(2r + 4) ρ + κ + σ < 1`. For all large `D`, every `r`-uniform hypergraph `H` with maximum
degree `≤ D`, codegrees `≤ D^κ` and at most `exp(D^σ)` edges carries a probability
distribution on its matchings in which every edge is used with probability at least
`(1 - D^{-ρ}) / D`.

The proof runs the nibble of `NibbleIterate.lean` with `θ = D^{-2ρ}`, `η = θ²`,
`⌈2ρ log D / θ⌉` rounds and degree bounds `D_t = D (e^{-(r-1)θ} (1 + 2η))^t`.
-/

namespace Pseudorandom.Nibble

open Finset Filter

/- ## The numerical conditions on `D` -/

/-- The numerical conditions on `D` used by the nibble. -/
structure NibbleFacts (r : ℕ) (ρ κ σ D : ℝ) : Prop where
  h1 : 1 ≤ D
  h2 : 4 * r ≤ D ^ (2 * ρ)
  h4 : 4 * r ^ 2 * Real.exp r ≤ D ^ (1 - κ - 2 * r * ρ)
  h5 : Real.exp r ≤ D ^ (1 - 2 * (r - 1) * ρ)
  h6 : Real.log r + (3 + 2 * ρ) * Real.log D + D ^ σ ≤
    D ^ (1 - (2 * r + 4) * ρ - κ) / (24 * r ^ 2 * Real.exp r)
  h7 : r + 5 ≤ D ^ ρ
  h8 : 2 * ρ * Real.log D * D ^ (2 * ρ) + 1 ≤ D

theorem eventually_nibbleFacts (r : ℕ) (hr : 1 ≤ r) {ρ κ σ : ℝ} (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    (hσ : 0 ≤ σ) (hsum : (2 * r + 4) * ρ + κ + σ < 1) :
    ∀ᶠ D : ℝ in atTop, NibbleFacts r ρ κ σ D := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set C := 24 * (r : ℝ) ^ 2 * Real.exp r with hC
  have hCpos : 0 < C := by positivity
  set γ := 1 - (2 * r + 4) * ρ - κ with hγ
  have hγσ : σ < γ := by rw [hγ]; linarith
  have hγ0 : 0 < γ := by linarith
  have e4 : 0 < 1 - κ - 2 * r * ρ := by nlinarith
  have e5 : 0 < 1 - 2 * (r - 1) * ρ := by nlinarith
  have e8 : 0 < 1 - 2 * ρ := by nlinarith
  have hA := eventually_const_le_rpow (c := γ) hγ0 (4 * C * Real.log r)
  have hB := eventually_mul_log_le_rpow (c := γ) hγ0 (4 * C * (3 + 2 * ρ))
  have hS := eventually_rpow_le_mul_rpow (σ := σ) (γ := γ) (c := 1 / (2 * C)) hγσ (by positivity)
  have hL := eventually_mul_log_le_rpow (c := 1 - 2 * ρ) e8 (4 * ρ)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_const_le_rpow (by positivity : (0 : ℝ) < 2 * ρ) (4 * r),
    eventually_const_le_rpow e4 (4 * r ^ 2 * Real.exp r),
    eventually_const_le_rpow e5 (Real.exp r),
    eventually_const_le_rpow hρ (r + 5), hA, hB, hS, hL] with D hD2 h2 h4 h5 h7 hA hB hS hL
  have hD0 : 0 < D := by linarith
  refine ⟨by linarith, h2, h4, h5, ?_, h7, ?_⟩
  · have hlog : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
    have h1 : Real.log r ≤ D ^ γ / (4 * C) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2' : (3 + 2 * ρ) * Real.log D ≤ D ^ γ / (4 * C) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h3 : D ^ σ ≤ D ^ γ / (2 * C) := by
      rw [div_eq_mul_inv, mul_comm]; simpa [one_div] using hS
    have : D ^ γ / (4 * C) + D ^ γ / (4 * C) + D ^ γ / (2 * C) = D ^ γ / C := by
      field_simp; ring
    linarith
  · have hpow : D ^ (1 - 2 * ρ) * D ^ (2 * ρ) = D := by
      rw [← Real.rpow_add hD0]; simp
    have hpos : 0 < D ^ (2 * ρ) := Real.rpow_pos_of_pos hD0 _
    have : 4 * ρ * Real.log D * D ^ (2 * ρ) ≤ D := by
      calc 4 * ρ * Real.log D * D ^ (2 * ρ) ≤ D ^ (1 - 2 * ρ) * D ^ (2 * ρ) :=
            mul_le_mul_of_nonneg_right hL hpos.le
        _ = D := hpow
    have hlog : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
    nlinarith

/- ## Elementary inequalities -/

theorem exp_le_one_add_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    Real.exp y ≤ 1 + 2 * y := by
  have h := exp_le_one_add_add_sq_div y (1 / 2) (by rw [abs_of_nonneg hy0]; exact hy1)
    (by norm_num)
  have : y ^ 2 / (2 * (1 - 1 / 2)) = y ^ 2 := by ring
  rw [this] at h
  nlinarith

theorem one_sub_exp_neg_le {a : ℝ} : 1 - Real.exp (-a) ≤ a := by
  linarith [Real.one_sub_le_exp_neg a]

theorem one_sub_exp_neg_ge {a : ℝ} (ha : 0 ≤ a) : a - a ^ 2 / 2 ≤ 1 - Real.exp (-a) := by
  have h1 := Real.quadratic_le_exp_of_nonneg ha
  have hpos : 0 < 1 + a + a ^ 2 / 2 := by positivity
  have h2 : Real.exp (-a) ≤ 1 / (1 + a + a ^ 2 / 2) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos h1
  have h3 : 1 / (1 + a + a ^ 2 / 2) ≤ 1 - a + a ^ 2 / 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg (a ^ 2)]
  linarith

/-- `q^t - t β ≤ Lseq t` when every round has survival factor `q` and failure `≤ β`. -/
theorem Lseq_ge {V : Type*} [DecidableEq V] {r : ℕ} {K : ℝ} {U : Finset V} {a D lam : ℕ → ℝ}
    (q bb : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hbb : 0 ≤ bb)
    (hq : ∀ t, Real.exp (-(a t * (r * D t))) = q) (hb : ∀ t, beta r K U a D lam t ≤ bb) :
    ∀ t : ℕ, q ^ t - t * bb ≤ Lseq r K U a D lam t
  | 0 => by simp [Lseq]
  | t + 1 => by
    have ih := Lseq_ge q bb hq0 hq1 hbb hq hb t
    simp only [Lseq, hq t]
    have h1 : (q ^ t - t * bb) * q ≤ Lseq r K U a D lam t * q :=
      mul_le_mul_of_nonneg_right ih hq0
    have h2 : t * bb * q ≤ t * bb := by
      have : (0 : ℝ) ≤ t * bb := by positivity
      nlinarith
    have h3 := hb t
    have h4 : (q ^ t - t * bb) * q = q ^ (t + 1) - t * bb * q := by ring
    push_cast
    linarith

/-- The final numerical estimate for the marginals. -/
theorem marginal_sum_bound (T : ℕ) (r θ q y bb D : ℝ) (as L : ℕ → ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 8) (hD : 1 ≤ D) (hTD : (T : ℝ) ≤ D) (hbb : 0 ≤ bb)
    (hDbb : D ^ 3 * bb ≤ θ) (hy1 : y < 1) (h1y : 1 - y ≤ θ * (1 + 2 * θ))
    (hyT : y ^ T ≤ θ) (hr0 : 0 ≤ r) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hqr : 1 - r * θ ≤ q) (has0 : ∀ t, 0 ≤ as t) (has1 : ∀ t, as t ≤ θ)
    (hmain : ∀ t < T, q ^ (t + 1) * as t = θ * q * y ^ t / D)
    (hL : ∀ t, q ^ t - t * bb ≤ L t) :
    1 - (r + 5) * θ ≤ D * ∑ t ∈ range T, L t * ((1 - Real.exp (-as t)) * q) := by
  have hD0 : 0 < D := by linarith
  have hterm : ∀ t ∈ range T, θ * q * y ^ t / D * (1 - θ / 2) - t * bb * θ ≤
      L t * ((1 - Real.exp (-as t)) * q) := by
    intro t ht
    have htT := mem_range.mp ht
    have ha0 := has0 t
    have ha1 := has1 t
    have hF0 : 0 ≤ (1 - Real.exp (-as t)) * q := by
      have : Real.exp (-as t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact mul_nonneg (by linarith) hq0
    have hFle : (1 - Real.exp (-as t)) * q ≤ as t * q :=
      mul_le_mul_of_nonneg_right one_sub_exp_neg_le hq0
    have hFge : (as t - as t ^ 2 / 2) * q ≤ (1 - Real.exp (-as t)) * q :=
      mul_le_mul_of_nonneg_right (one_sub_exp_neg_ge ha0) hq0
    have hqt0 : 0 ≤ q ^ t := pow_nonneg hq0 t
    have h1 : (q ^ t - t * bb) * ((1 - Real.exp (-as t)) * q) ≤
        L t * ((1 - Real.exp (-as t)) * q) := mul_le_mul_of_nonneg_right (hL t) hF0
    have h2 : q ^ t * ((as t - as t ^ 2 / 2) * q) ≤ q ^ t * ((1 - Real.exp (-as t)) * q) :=
      mul_le_mul_of_nonneg_left hFge hqt0
    have htb : (0 : ℝ) ≤ t * bb := by positivity
    have h3 : t * bb * ((1 - Real.exp (-as t)) * q) ≤ t * bb * θ := by
      apply mul_le_mul_of_nonneg_left _ htb
      calc _ ≤ as t * q := hFle
        _ ≤ θ * 1 := mul_le_mul ha1 hq1 hq0 hθ0.le
        _ = θ := mul_one θ
    have h4 : q ^ t * ((as t - as t ^ 2 / 2) * q) =
        q ^ (t + 1) * as t * (1 - as t / 2) := by ring
    have h5 : θ * q * y ^ t / D * (1 - θ / 2) ≤ q ^ (t + 1) * as t * (1 - as t / 2) := by
      rw [← hmain t htT]
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul] at hsum
  have hs1 : ∑ i ∈ range T, θ * q * y ^ i / D = θ * q / D * ∑ i ∈ range T, y ^ i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [hs1] at hsum
  have hgeom : ∑ t ∈ range T, y ^ t = (1 - y ^ T) / (1 - y) := by
    rw [geom_sum_eq hy1.ne, div_eq_div_iff (by linarith) (by linarith)]; ring
  have hgeom2 : (1 - θ) / (1 + 2 * θ) ≤ θ * ∑ t ∈ range T, y ^ t := by
    rw [hgeom, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by linarith)]
    have : 0 ≤ 1 - θ := by linarith
    nlinarith
  have hcnt : ∑ t ∈ range T, (t : ℝ) ≤ D ^ 2 := by
    calc ∑ t ∈ range T, (t : ℝ) ≤ ∑ t ∈ range T, (T : ℝ) :=
          sum_le_sum fun t ht => by exact_mod_cast (mem_range.mp ht).le
      _ = (T : ℝ) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ D ^ 2 := by gcongr
  have hA : 1 - 7 / 2 * θ ≤ (1 - θ / 2) * ((1 - θ) / (1 + 2 * θ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg θ, mul_pos hθ0 hθ0, mul_pos (mul_pos hθ0 hθ0) hθ0]
  have hstep1 : D * (θ * q / D * (∑ t ∈ range T, y ^ t) * (1 - θ / 2)) =
      q * (1 - θ / 2) * (θ * ∑ t ∈ range T, y ^ t) := by
    field_simp
  have hstep2 : D * ((∑ t ∈ range T, (t : ℝ)) * bb * θ) ≤ θ ^ 2 := by
    have : D * ((∑ t ∈ range T, (t : ℝ)) * bb * θ) ≤ D * (D ^ 2 * bb * θ) := by
      gcongr
    calc _ ≤ D * (D ^ 2 * bb * θ) := this
      _ = (D ^ 3 * bb) * θ := by ring
      _ ≤ θ * θ := by gcongr
      _ = θ ^ 2 := by ring
  have hmul := mul_le_mul_of_nonneg_left hsum hD0.le
  rw [mul_sub, hstep1] at hmul
  have hB : q * (1 - θ / 2) * ((1 - θ) / (1 + 2 * θ)) ≤
      q * (1 - θ / 2) * (θ * ∑ t ∈ range T, y ^ t) :=
    mul_le_mul_of_nonneg_left hgeom2 (by nlinarith)
  have hC : (1 - r * θ) * (1 - 7 / 2 * θ) ≤ q * ((1 - θ / 2) * ((1 - θ) / (1 + 2 * θ))) := by
    apply mul_le_mul hqr hA (by linarith) hq0
  rw [← sum_mul] at hmul
  have hθθ : θ ^ 2 ≤ θ / 8 := by nlinarith
  have hrθθ : 0 ≤ r * θ ^ 2 := by positivity
  nlinarith

/- ## The main statement -/

set_option maxHeartbeats 4000000 in
/-- **Nibble marginals.** -/
theorem nibble_marginal (r : ℕ) (hr : 2 ≤ r) {ρ κ σ : ℝ} (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    (hσ : 0 ≤ σ) (hsum : (2 * r + 4) * ρ + κ + σ < 1) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ (V : Type) [Fintype V] [DecidableEq V]
      (H : Finset (Finset V)), IsUniform H r → (∀ v, (degree H v : ℝ) ≤ D) →
      (∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ D ^ κ) → (H.card : ℝ) ≤ Real.exp (D ^ σ) →
      ∃ μ : Finset (Finset V) → ℝ, (∀ M, 0 ≤ μ M) ∧ ∑ M, μ M = 1 ∧
        (∀ M, μ M ≠ 0 → IsMatching M ∧ M ⊆ H) ∧
        ∀ e ∈ H, (1 - D ^ (-ρ)) / D ≤ ∑ M, μ M * (if e ∈ M then 1 else 0) := by
  obtain ⟨D₀, hD₀⟩ := Filter.eventually_atTop.mp
    (eventually_nibbleFacts r (by omega) hρ hκ hσ hsum)
  refine ⟨D₀, fun D hD V _ _ H huni hdeg hcod hcard => ?_⟩
  have F := hD₀ D hD
  have hD1 : 1 ≤ D := F.h1
  have hD0 : 0 < D := by linarith
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  -- the parameters
  set θ : ℝ := D ^ (-(2 * ρ)) with hθdef
  have hθpos : 0 < θ := Real.rpow_pos_of_pos hD0 _
  have hθinv : θ * D ^ (2 * ρ) = 1 := by
    rw [hθdef, ← Real.rpow_add hD0]; simp
  have hθsmall : θ ≤ 1 / (4 * r) := by
    have h := F.h2
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hθ1 : θ ≤ 1 / 8 := by
    have : 1 / (4 * (r : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  set η : ℝ := θ ^ 2 with hηdef
  set K : ℝ := D ^ κ with hKdef
  have hKpos : 0 < K := Real.rpow_pos_of_pos hD0 _
  set c : ℝ := Real.exp (-(((r - 1 : ℕ) : ℝ) * θ)) with hcdef
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr (by rw [hr1]; nlinarith)
  have hc34 : 3 / 4 ≤ c := by
    have h0 := Real.add_one_le_exp (-(((r - 1 : ℕ) : ℝ) * θ))
    rw [hr1] at h0
    rw [hcdef, hr1]
    have : (r - 1 : ℝ) * θ ≤ 1 / 4 := by
      have : (r : ℝ) * θ ≤ 1 / 4 := by
        rw [le_div_iff₀ (by positivity)] at hθsmall
        nlinarith
      nlinarith
    linarith
  set x : ℝ := c * (1 + 2 * η) with hxdef
  have hx0 : 0 < x := by positivity
  have hcx : c ≤ x := by nlinarith [sq_nonneg θ]
  have hx1 : x ≤ 1 := by
    have h1 : 1 + 2 * η ≤ Real.exp (((r - 1 : ℕ) : ℝ) * θ) := by
      have := Real.add_one_le_exp (((r - 1 : ℕ) : ℝ) * θ)
      rw [hr1] at this ⊢
      have : 2 * η ≤ (r - 1) * θ := by
        rw [hηdef]; nlinarith
      linarith
    calc x = c * (1 + 2 * η) := rfl
      _ ≤ c * Real.exp (((r - 1 : ℕ) : ℝ) * θ) := mul_le_mul_of_nonneg_left h1 hc0.le
      _ = 1 := by rw [hcdef, ← Real.exp_add]; simp
  set T : ℕ := ⌈2 * ρ * Real.log D / θ⌉₊ with hTdef
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hθT1 : 2 * ρ * Real.log D ≤ θ * T := by
    have := Nat.le_ceil (2 * ρ * Real.log D / θ)
    rw [← hTdef, div_le_iff₀ hθpos] at this
    linarith
  have hθT2 : θ * T ≤ 2 * ρ * Real.log D + θ := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * ρ * Real.log D / θ by positivity)
    rw [← hTdef] at this
    have h2 : θ * T ≤ θ * (2 * ρ * Real.log D / θ + 1) :=
      mul_le_mul_of_nonneg_left this.le hθpos.le
    rw [mul_add, mul_div_cancel₀ _ hθpos.ne', mul_one] at h2
    exact h2
  have hTD : (T : ℝ) ≤ D := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * ρ * Real.log D / θ by positivity)
    rw [← hTdef] at this
    have h8 := F.h8
    have : 2 * ρ * Real.log D / θ = 2 * ρ * Real.log D * D ^ (2 * ρ) := by
      rw [div_eq_iff hθpos.ne']
      linear_combination (2 * ρ * Real.log D) * hθinv.symm
    linarith
  -- degree bounds
  obtain ⟨Ds, hDs_eq⟩ : ∃ Ds : ℕ → ℝ, ∀ t, Ds t = D * x ^ (min t T) := ⟨_, fun t => rfl⟩
  obtain ⟨as, has_eq⟩ : ∃ as : ℕ → ℝ, ∀ t, as t = θ / Ds t := ⟨_, fun t => rfl⟩
  obtain ⟨ls, hls_eq⟩ : ∃ ls : ℕ → ℝ, ∀ t, ls t = η * Ds t * c := ⟨_, fun t => rfl⟩
  set Dmin : ℝ := D ^ (1 - 2 * (r - 1) * ρ) / Real.exp r with hDmin
  have hDmin1 : 1 ≤ Dmin := by
    rw [hDmin, le_div_iff₀ (Real.exp_pos _), one_mul]; exact F.h5
  have hDT : Dmin ≤ D * c ^ T := by
    have hcT : c ^ T = Real.exp (-((r - 1 : ℝ) * θ * T)) := by
      rw [hcdef, ← Real.exp_nat_mul, hr1]; ring_nf
    have h2 : Dmin = D * Real.exp (-((r - 1 : ℝ) * (2 * ρ * Real.log D)) - r) := by
      rw [hDmin, Real.rpow_def_of_pos hD0, ← Real.exp_sub,
        show Real.log D * (1 - 2 * (r - 1) * ρ) - r =
          Real.log D + (-((r - 1 : ℝ) * (2 * ρ * Real.log D)) - r) by ring,
        Real.exp_add, Real.exp_log hD0]
    have hr0 : (0 : ℝ) ≤ r - 1 := by linarith
    have h1 : -((r - 1 : ℝ) * (2 * ρ * Real.log D)) - r ≤ -((r - 1 : ℝ) * θ * T) := by
      have := mul_le_mul_of_nonneg_left hθT2 hr0
      nlinarith
    rw [hcT, h2]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hD0.le
  have hDs : ∀ t, Dmin ≤ Ds t := by
    intro t
    rw [hDs_eq]
    refine hDT.trans (mul_le_mul_of_nonneg_left ?_ hD0.le)
    exact (pow_le_pow_left₀ hc0.le hcx T).trans
      (pow_le_pow_of_le_one hx0.le hx1 (min_le_right _ _))
  have hDs1 : ∀ t, 1 ≤ Ds t := fun t => hDmin1.trans (hDs t)
  have hDspos : ∀ t, 0 < Ds t := fun t => lt_of_lt_of_le one_pos (hDs1 t)
  -- two identities between the parameters
  have hθDmin : 4 * (r : ℝ) ^ 2 * K ≤ θ * Dmin := by
    have h4 := F.h4
    have e1 : θ * Dmin = D ^ (1 - 2 * r * ρ) / Real.exp r := by
      rw [hDmin, hθdef, mul_div_assoc', ← Real.rpow_add hD0]; congr 2; ring
    have e2 : D ^ (1 - κ - 2 * r * ρ) * K = D ^ (1 - 2 * r * ρ) := by
      rw [hKdef, ← Real.rpow_add hD0]; congr 1; ring
    rw [e1, le_div_iff₀ (Real.exp_pos _)]
    calc 4 * (r : ℝ) ^ 2 * K * Real.exp r = (4 * r ^ 2 * Real.exp r) * K := by ring
      _ ≤ D ^ (1 - κ - 2 * r * ρ) * K := mul_le_mul_of_nonneg_right h4 hKpos.le
      _ = _ := e2
  set γ : ℝ := 1 - (2 * r + 4) * ρ - κ with hγ
  have hθ3 : θ ^ 3 * Dmin = D ^ γ * K / Real.exp r := by
    rw [hDmin, hθdef, hKdef, hγ, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le, mul_div_assoc',
      ← Real.rpow_add hD0, ← Real.rpow_add hD0]
    congr 2; push_cast; ring
  -- the degree recursion
  have hxs : ∀ t, Ds t * x ≤ Ds (t + 1) := by
    intro t
    rw [hDs_eq, hDs_eq, mul_assoc, ← pow_succ]
    apply mul_le_mul_of_nonneg_left _ hD0.le
    apply pow_le_pow_of_le_one hx0.le hx1
    omega
  have hη1 : η ≤ θ := by
    rw [hηdef]; exact pow_le_of_le_one hθpos.le (by linarith) two_ne_zero
  have hstep : ∀ t, Ds t * Real.exp (-(as t * (((r - 1 : ℕ) : ℝ) * Ds t -
      ((r - 1 : ℕ) : ℝ) ^ 2 * K))) + ls t ≤ Ds (t + 1) := by
    intro t
    have hp := hDspos t
    set y := θ * (((r - 1 : ℕ) : ℝ)) ^ 2 * K / Ds t with hydef
    have hy0 : 0 ≤ y := by positivity
    have hyη : y ≤ η / 2 := by
      rw [hydef, div_le_iff₀ hp, hηdef]
      have hr1' : (((r - 1 : ℕ) : ℝ)) ^ 2 ≤ r ^ 2 := by rw [hr1]; nlinarith
      have h1 : θ * (((r - 1 : ℕ) : ℝ)) ^ 2 * K ≤ θ * (r ^ 2 * K) := by
        rw [mul_assoc]; gcongr
      have h2 : θ * (r ^ 2 * K) ≤ θ * (θ * Dmin / 4) := by
        gcongr; linarith
      have h3 : θ * (θ * Dmin / 4) ≤ θ ^ 2 / 2 * Ds t := by
        have := hDs t
        have : θ * θ * Dmin ≤ θ * θ * Ds t := by gcongr
        nlinarith
      linarith
    have hey : Real.exp y ≤ 1 + η := by
      have := exp_le_one_add_two_mul hy0 (by linarith); linarith
    have heq : Real.exp (-(as t * (((r - 1 : ℕ) : ℝ) * Ds t - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) =
        c * Real.exp y := by
      rw [hcdef, ← Real.exp_add, has_eq, hydef]; congr 1; field_simp; ring
    rw [heq, hls_eq]
    calc Ds t * (c * Real.exp y) + η * Ds t * c ≤ Ds t * (c * (1 + η)) + η * Ds t * c := by
          gcongr
      _ = Ds t * x := by rw [hxdef]; ring
      _ ≤ _ := hxs t
  set U : Finset V := H.biUnion id with hUdef
  have P : Params H r K U as Ds ls :=
    { hr := by omega
      huni := huni
      hK := hKpos
      hcod := hcod
      hU := fun e he => subset_biUnion_of_mem id he
      ha := fun t => by rw [has_eq]; exact div_nonneg hθpos.le (hDspos t).le
      hD := fun t => (hDspos t).le
      hlam := fun t => by rw [hls_eq]; have := hDspos t; positivity
      hstep := hstep
      hdeg0 := fun v => by rw [hDs_eq]; simpa using hdeg v }
  -- the survival factor and the failure probabilities
  set q : ℝ := Real.exp (-(r * θ)) with hqdef
  have hq : ∀ t, Real.exp (-(as t * (r * Ds t))) = q := by
    intro t
    rw [hqdef, has_eq]; congr 2; field_simp [(hDspos t).ne']
  set E : ℝ := D ^ γ / (24 * r ^ 2 * Real.exp r) with hEdef
  set bb : ℝ := r * Real.exp (D ^ σ) * Real.exp (-E) with hbbdef
  have hbb0 : 0 ≤ bb := by positivity
  have hUcard : (U.card : ℝ) ≤ r * Real.exp (D ^ σ) := by
    have h1 : U.card ≤ ∑ e ∈ H, (id e).card := card_biUnion_le
    have h2 : ∑ e ∈ H, (id e).card = H.card * r := by
      exact sum_const_nat (fun e he => huni e he)
    have h3 : (U.card : ℝ) ≤ H.card * r := by exact_mod_cast h2 ▸ h1
    nlinarith
  have hb : ∀ t, beta r K U as Ds ls t ≤ bb := by
    intro t
    have hp := hDspos t
    unfold beta
    rw [hbbdef]
    apply mul_le_mul hUcard _ (Real.exp_pos _).le (by positivity)
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have hden : 0 < 2 * (2 * as t * r ^ 2 * K * Ds t ^ 2 + r * K * ls t) := by
      have := P.hlam t; have := P.ha t; positivity
    rw [le_div_iff₀ hden]
    have hZ : 6 * E * r ^ 2 * K = D ^ γ * K / Real.exp r / 4 := by
      rw [hEdef]; field_simp; ring
    have hden2 : 2 * (2 * as t * r ^ 2 * K * Ds t ^ 2 + r * K * ls t) ≤
        6 * θ * r ^ 2 * K * Ds t := by
      rw [has_eq, hls_eq]
      have hrr : (r : ℝ) ≤ r ^ 2 := by nlinarith
      have h1 : r * K * (η * Ds t * c) ≤ r ^ 2 * K * (θ * Ds t * 1) := by
        gcongr
      have h2 : 2 * (θ / Ds t) * r ^ 2 * K * Ds t ^ 2 = 2 * θ * r ^ 2 * K * Ds t := by
        field_simp
      nlinarith
    have hZle : D ^ γ * K / Real.exp r * (9 / 16) ≤ θ ^ 3 * Ds t * c ^ 2 := by
      rw [← hθ3]
      have : θ ^ 3 * Dmin ≤ θ ^ 3 * Ds t := by gcongr; exact hDs t
      have hc2 : 9 / 16 ≤ c ^ 2 := by nlinarith
      have : 0 ≤ θ ^ 3 * Dmin := by positivity
      nlinarith
    have hE0 : 0 ≤ E := by positivity
    calc E * (2 * (2 * as t * r ^ 2 * K * Ds t ^ 2 + r * K * ls t))
        ≤ E * (6 * θ * r ^ 2 * K * Ds t) := mul_le_mul_of_nonneg_left hden2 hE0
      _ = θ * Ds t * (6 * E * r ^ 2 * K) := by ring
      _ ≤ θ * Ds t * (θ ^ 3 * Ds t * c ^ 2) := by
          rw [hZ]; gcongr
          have hZ0 : 0 ≤ D ^ γ * K / Real.exp r := by positivity
          linarith
      _ = ls t ^ 2 := by rw [hls_eq, hηdef]; ring
  have hDbb : D ^ 3 * bb ≤ θ := by
    have h6 := F.h6
    have hrpos : (0 : ℝ) < r := by linarith
    have e1 : D ^ 3 * bb = Real.exp (3 * Real.log D + Real.log r + D ^ σ - E) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hrpos,
        show 3 * Real.log D = ((3 : ℕ) : ℝ) * Real.log D by norm_num, Real.exp_nat_mul,
        Real.exp_log hD0, hbbdef, Real.exp_neg]
      field_simp
    have e2 : θ = Real.exp (-(2 * ρ) * Real.log D) := by
      rw [hθdef, Real.rpow_def_of_pos hD0, mul_comm]
    rw [e1, e2, Real.exp_le_exp]
    have : E = D ^ (1 - (2 * r + 4) * ρ - κ) / (24 * r ^ 2 * Real.exp r) := by rw [hEdef, hγ]
    linarith
  -- the auxiliary ratio y
  have hqc : q = c * Real.exp (-θ) := by
    rw [hqdef, hcdef, ← Real.exp_add, hr1]; congr 1; ring
  set y : ℝ := q / x with hydef
  have hy_eq : y = Real.exp (-θ) / (1 + 2 * η) := by
    rw [hydef, hqc, hxdef]; field_simp
  have hyle : y ≤ Real.exp (-θ) := by
    rw [hy_eq]; exact div_le_self (Real.exp_pos _).le (by nlinarith)
  have hy0 : 0 ≤ y := by rw [hy_eq]; positivity
  have hy1 : y < 1 := hyle.trans_lt (Real.exp_lt_one_iff.mpr (by linarith))
  have h1y : 1 - y ≤ θ * (1 + 2 * θ) := by
    have he := Real.add_one_le_exp (-θ)
    have hpos : 0 < 1 + 2 * η := by positivity
    have : (1 - θ - 2 * θ ^ 2) * (1 + 2 * η) ≤ Real.exp (-θ) := by
      rw [hηdef]; nlinarith [pow_pos hθpos 3, pow_pos hθpos 4]
    have : 1 - θ * (1 + 2 * θ) ≤ y := by
      rw [hy_eq, le_div_iff₀ hpos]; linarith
    linarith
  have hyT : y ^ T ≤ θ := by
    calc y ^ T ≤ Real.exp (-θ) ^ T := pow_le_pow_left₀ hy0 hyle T
      _ = Real.exp (-(θ * T)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(2 * ρ) * Real.log D) := Real.exp_le_exp.mpr (by nlinarith)
      _ = θ := by rw [hθdef, Real.rpow_def_of_pos hD0, mul_comm]
  have hrθ : (r : ℝ) * θ ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hθsmall; nlinarith
  have hqr : 1 - r * θ ≤ q := by
    have := Real.add_one_le_exp (-(r * θ)); rw [hqdef]; linarith
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have has1 : ∀ t, as t ≤ θ := fun t => by rw [has_eq]; exact div_le_self hθpos.le (hDs1 t)
  have hmain : ∀ t < T, q ^ (t + 1) * as t = θ * q * y ^ t / D := by
    intro t ht
    rw [has_eq, hDs_eq, min_eq_left ht.le, hydef, div_pow]
    field_simp
    ring
  have hL := Lseq_ge (r := r) (K := K) (U := U) (a := as) (D := Ds) (lam := ls) q bb
    (Real.exp_pos _).le hq1 hbb0 hq hb
  have hfinal := marginal_sum_bound T r θ q y bb D as (Lseq r K U as Ds ls) hθpos hθ1 hD1 hTD
    hbb0 hDbb hy1 h1y hyT (by linarith) (Real.exp_pos _).le hq1 hqr P.ha has1 hmain hL
  have hrho : ((r : ℝ) + 5) * θ ≤ D ^ (-ρ) := by
    have e1 : θ = D ^ (-ρ) * D ^ (-ρ) := by rw [hθdef, ← Real.rpow_add hD0]; congr 1; ring
    have e2 : D ^ (-ρ) * D ^ ρ = 1 := by rw [← Real.rpow_add hD0]; simp
    have hpos : 0 < D ^ (-ρ) := Real.rpow_pos_of_pos hD0 _
    rw [e1]
    calc (r + 5) * (D ^ (-ρ) * D ^ (-ρ)) = D ^ (-ρ) * ((r + 5) * D ^ (-ρ)) := by ring
      _ ≤ D ^ (-ρ) * (D ^ ρ * D ^ (-ρ)) := by gcongr; exact F.h7
      _ = D ^ (-ρ) := by rw [mul_comm (D ^ ρ), e2, mul_one]
  refine ⟨outM H as Ds T, outM_nonneg P T, outM_sum P T,
    fun M hM => outM_support P T M hM, fun e he => ?_⟩
  have hm := outM_marginal P T he
  simp_rw [hq] at hm
  rw [div_le_iff₀ hD0]
  have := mul_le_mul_of_nonneg_left hm hD0.le
  rw [mul_comm]
  linarith

end Pseudorandom.Nibble

end FlattenedPS10

/- PseudorandomLib.Cylinder -/
section FlattenedPS11
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Concentration of weighted counts of monochromatic sets

Colour every coordinate `v ∈ ι` independently and uniformly with one of `m` colours. For a
family of sets `B s ⊆ ι` with weights `w s ≥ 0`, consider the weighted number of sets that are
entirely coloured with the fixed colour `a`:

  `cyl S w B a ω = ∑_{s ∈ S} w s · [ω ≡ a on B s]`.

Its expectation is `∑ w s m^{-|B s|}`, and it is concentrated by the Bernstein-type
bounded-differences inequality of `Bernstein.lean`: coordinate `v` changes it by at most
`c v = ∑_{s : v ∈ B s} w s`, and only if one of the two colours is `a`.
-/

namespace Pseudorandom

open Finset

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι]

/-- The uniform distribution on `m` colours at every coordinate. -/
noncomputable def unif (ι : Type*) (m : ℕ) : ι → Fin m → ℝ := fun _ _ => 1 / m

omit [Fintype ι] [DecidableEq ι] in
theorem unif_isPMF (m : ℕ) (hm : 0 < m) : IsPMF (unif ι m) := by
  refine ⟨fun _ _ => by unfold unif; positivity, fun _ => ?_⟩
  simp only [unif, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

open Classical in
/-- The weighted count of sets coloured entirely with colour `a`. -/
noncomputable def cyl {m : ℕ} (S : Finset σ) (w : σ → ℝ) (B : σ → Finset ι) (a : Fin m)
    (ω : ι → Fin m) : ℝ :=
  ∑ s ∈ S, w s * (if ∀ v ∈ B s, ω v = a then 1 else 0)

/-- The influence of a coordinate. -/
noncomputable def cylGap (S : Finset σ) (w : σ → ℝ) (B : σ → Finset ι) (v : ι) : ℝ :=
  ∑ s ∈ S.filter (fun s => v ∈ B s), w s

theorem cyl_pE {m : ℕ} (hm : 0 < m) (S : Finset σ) (w : σ → ℝ) (B : σ → Finset ι)
    (a : Fin m) : pE (unif ι m) (cyl S w B a) = ∑ s ∈ S, w s * (1 / m) ^ (B s).card := by
  classical
  unfold cyl
  rw [pE_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [pE_const_mul]
  congr 1
  have h := pProb_cylinder (unif_isPMF (ι := ι) m hm) (B s) (fun _ => a)
  simp only [unif, prod_const] at h
  rw [← h]; unfold pProb; congr 1; funext ω; split_ifs <;> rfl

theorem cyl_gap {m : ℕ} (S : Finset σ) (w : σ → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (B : σ → Finset ι) (a : Fin m) : CoordGap (cyl S w B a) (cylGap S w B) := by
  classical
  intro v ω b b'
  unfold cyl cylGap
  rw [← sum_sub_distrib, sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw s hs)]
  by_cases hv : v ∈ B s
  · rw [if_pos hv]
    have : |(if ∀ u ∈ B s, Function.update ω v b u = a then (1 : ℝ) else 0) -
        (if ∀ u ∈ B s, Function.update ω v b' u = a then 1 else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    exact mul_le_of_le_one_right (hw s hs) this
  · rw [if_neg hv]
    have : (∀ u ∈ B s, Function.update ω v b u = a) ↔
        (∀ u ∈ B s, Function.update ω v b' u = a) := by
      constructor <;> intro h u hu <;> have := h u hu <;>
        rwa [Function.update_of_ne (show u ≠ v from fun h => hv (h ▸ hu))] at this ⊢
    simp [this]

theorem cyl_rare {m : ℕ} (S : Finset σ) (w : σ → ℝ) (B : σ → Finset ι) (a : Fin m) :
    CoordRare (cyl S w B a) (fun _ => {a}) := by
  classical
  intro v ω b b' hb hb'
  rw [mem_singleton] at hb hb'
  unfold cyl
  refine sum_congr rfl fun s _ => ?_
  congr 1
  by_cases hv : v ∈ B s
  · have h1 : ¬ ∀ u ∈ B s, Function.update ω v b u = a := fun h => hb (by simpa using h v hv)
    have h2 : ¬ ∀ u ∈ B s, Function.update ω v b' u = a := fun h => hb' (by simpa using h v hv)
    rw [if_neg h1, if_neg h2]
  · have : (∀ u ∈ B s, Function.update ω v b u = a) ↔
        (∀ u ∈ B s, Function.update ω v b' u = a) := by
      constructor <;> intro h u hu <;> have := h u hu <;>
        rwa [Function.update_of_ne (show u ≠ v from fun h => hv (h ▸ hu))] at this ⊢
    simp [this]

theorem sum_cylGap (S : Finset σ) (w : σ → ℝ) (B : σ → Finset ι) :
    ∑ v, cylGap S w B v = ∑ s ∈ S, w s * (B s).card := by
  classical
  unfold cylGap
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  simp

omit [Fintype ι] in
theorem cylGap_nonneg (S : Finset σ) (w : σ → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (B : σ → Finset ι) (v : ι) : 0 ≤ cylGap S w B v :=
  sum_nonneg fun s hs => hw s (mem_filter.mp hs).1

/-- Variance proxy for `cyl`. -/
theorem cyl_var_le {m : ℕ} (S : Finset σ) (w : σ → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (B : σ → Finset ι) (L Wt : ℝ) (hL : ∀ v, cylGap S w B v ≤ L)
    (hWt : ∑ s ∈ S, w s * (B s).card ≤ Wt) (hL0 : 0 ≤ L) :
    ∑ v, (1 / (m : ℝ)) * cylGap S w B v ^ 2 ≤ L * Wt / m := by
  have h1 : ∀ v, (1 / (m : ℝ)) * cylGap S w B v ^ 2 ≤ (L / m) * cylGap S w B v := by
    intro v
    have h0 := cylGap_nonneg S w hw B v
    have : cylGap S w B v ^ 2 ≤ L * cylGap S w B v := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hL v) h0
    rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right this (Nat.cast_nonneg m)
  calc _ ≤ ∑ v, (L / m) * cylGap S w B v := sum_le_sum fun v _ => h1 v
    _ = (L / m) * ∑ s ∈ S, w s * (B s).card := by rw [← mul_sum, sum_cylGap]
    _ ≤ (L / m) * Wt := mul_le_mul_of_nonneg_left hWt (by positivity)
    _ = L * Wt / m := by ring

/-- **Upper tail** for weighted monochromatic counts. -/
theorem cyl_upper {m : ℕ} (hm : 0 < m) (S : Finset σ) (w : σ → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (B : σ → Finset ι) (a : Fin m) (L Wt : ℝ) (hL0 : 0 < L) (hL : ∀ v, cylGap S w B v ≤ L)
    (hWt : ∑ s ∈ S, w s * (B s).card ≤ Wt) (t : ℝ) (ht : 0 < t) :
    pProb (unif ι m) (fun ω => t ≤ cyl S w B a ω - pE (unif ι m) (cyl S w B a)) ≤
      Real.exp (-(t ^ 2 / (2 * (L * Wt / m + L * t)))) := by
  have h := pE_upper_tail (unif ι m) (unif_isPMF m hm) (cyl S w B a) (cylGap S w B)
    (fun _ => 1 / (m : ℝ)) (fun _ => {a}) L hL0 (fun v => ⟨cylGap_nonneg S w hw B v, hL v⟩)
    (cyl_gap S w hw B a) (cyl_rare S w B a) (fun v => by simp [unif]) t ht
  refine h.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have hv := cyl_var_le (m := m) S w hw B L Wt hL hWt hL0.le
  have hpos : 0 < 2 * ((∑ v, (1 / (m : ℝ)) * cylGap S w B v ^ 2) + L * t) := by
    have : 0 ≤ ∑ v, (1 / (m : ℝ)) * cylGap S w B v ^ 2 :=
      sum_nonneg fun v _ => by positivity
    positivity
  exact div_le_div_of_nonneg_left (by positivity) hpos (by linarith)

/-- **Lower tail** for weighted monochromatic counts. -/
theorem cyl_lower {m : ℕ} (hm : 0 < m) (S : Finset σ) (w : σ → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (B : σ → Finset ι) (a : Fin m) (L Wt : ℝ) (hL0 : 0 < L) (hL : ∀ v, cylGap S w B v ≤ L)
    (hWt : ∑ s ∈ S, w s * (B s).card ≤ Wt) (t : ℝ) (ht : 0 < t) :
    pProb (unif ι m) (fun ω => t ≤ pE (unif ι m) (cyl S w B a) - cyl S w B a ω) ≤
      Real.exp (-(t ^ 2 / (2 * (L * Wt / m + L * t)))) := by
  have h := pE_lower_tail (unif ι m) (unif_isPMF m hm) (cyl S w B a) (cylGap S w B)
    (fun _ => 1 / (m : ℝ)) (fun _ => {a}) L hL0 (fun v => ⟨cylGap_nonneg S w hw B v, hL v⟩)
    (cyl_gap S w hw B a) (cyl_rare S w B a) (fun v => by simp [unif]) t ht
  refine h.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have hv := cyl_var_le (m := m) S w hw B L Wt hL hWt hL0.le
  have hpos : 0 < 2 * ((∑ v, (1 / (m : ℝ)) * cylGap S w B v ^ 2) + L * t) := by
    have : 0 ≤ ∑ v, (1 / (m : ℝ)) * cylGap S w B v ^ 2 :=
      sum_nonneg fun v _ => by positivity
    positivity
  exact div_le_div_of_nonneg_left (by positivity) hpos (by linarith)

end Pseudorandom

end FlattenedPS11

/- PseudorandomLib.VertexPartition -/
section FlattenedPS12
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Step 1: a random vertex partition

Colour every vertex uniformly at random with one of `p` colours and let `H_i` be the set of
edges all of whose vertices have colour `i`. With positive probability
* every vertex has degree at most `(1 + ξ) Δ / p^{r-1}` in every `H_i`, and
* every relevant weight function satisfies `ω(H_i) = (1 ± ξ) ω(H) / p^r` for every `i`.
-/

namespace Pseudorandom

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges of `H` all of whose vertices have colour `i`. -/
def part {p : ℕ} (H : Finset (Finset V)) (τ : V → Fin p) (i : Fin p) : Finset (Finset V) :=
  H.filter (fun e => ∀ v ∈ e, τ v = i)

theorem part_subset {p : ℕ} (H : Finset (Finset V)) (τ : V → Fin p) (i : Fin p) :
    part H τ i ⊆ H := filter_subset _ _

/- ## Degrees -/

/-- Number of edges at `x` whose other vertices all have colour `i`. -/
noncomputable def degCyl {p : ℕ} (H : Finset (Finset V)) (x : V) (i : Fin p) (τ : V → Fin p) :
    ℝ :=
  cyl (H.filter (fun e => x ∈ e)) (fun _ => 1) (fun e => e.erase x) i τ

theorem degree_part_le_degCyl {p : ℕ} (H : Finset (Finset V)) (x : V) (i : Fin p)
    (τ : V → Fin p) : (degree (part H τ i) x : ℝ) ≤ degCyl H x i τ := by
  classical
  unfold degree part degCyl cyl
  rw [filter_filter]
  have : ((H.filter (fun e => (∀ v ∈ e, τ v = i) ∧ x ∈ e)).card : ℝ) =
      ∑ e ∈ H.filter (fun e => x ∈ e), (if ∀ v ∈ e, τ v = i then (1 : ℝ) else 0) := by
    rw [← sum_boole, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases hx : x ∈ e <;> simp [hx]
  rw [this]
  refine sum_le_sum fun e _ => ?_
  rw [one_mul]
  split_ifs with h1 h2 h2 <;> try norm_num
  exact absurd (fun v hv => h1 v (mem_of_mem_erase hv)) h2

theorem pE_degCyl {p : ℕ} (hp : 0 < p) (H : Finset (Finset V)) (r : ℕ) (huni : IsUniform H r)
    (x : V) (i : Fin p) :
    pE (unif V p) (degCyl H x i) = degree H x * (1 / (p : ℝ)) ^ (r - 1) := by
  unfold degCyl
  rw [cyl_pE hp]
  have : ∀ e ∈ H.filter (fun e => x ∈ e), (1 : ℝ) * (1 / (p : ℝ)) ^ (e.erase x).card =
      (1 / (p : ℝ)) ^ (r - 1) := by
    intro e he
    rw [mem_filter] at he
    rw [card_erase_of_mem he.2, huni e he.1, one_mul]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  rfl

omit [Fintype V] in
theorem degCyl_gap_le (H : Finset (Finset V)) (x : V) (C : ℝ) (hC : 0 ≤ C)
    (hcod : ∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ C) (v : V) :
    cylGap (ι := V) (H.filter (fun e => x ∈ e)) (fun _ => (1 : ℝ)) (fun e => e.erase x) v ≤ C := by
  classical
  unfold cylGap
  rw [sum_const, nsmul_eq_mul, mul_one]
  by_cases hv : v = x
  · subst hv
    have : (H.filter (fun e => v ∈ e)).filter (fun e => v ∈ e.erase v) = ∅ := by
      ext e; simp
    rw [this]; simpa using hC
  · refine le_trans ?_ (hcod x v (Ne.symm hv))
    have hsub : (H.filter (fun e => x ∈ e)).filter (fun e => v ∈ e.erase x) ⊆
        H.filter (fun e => x ∈ e ∧ v ∈ e) := by
      intro e he
      simp only [mem_filter, mem_erase] at he ⊢
      exact ⟨he.1.1, he.1.2, he.2.2⟩
    unfold codegree
    exact_mod_cast card_le_card hsub

/-- Tail bound for the degrees. -/
theorem degCyl_tail {p : ℕ} (hp : 0 < p) (H : Finset (Finset V)) (r : ℕ) (hr : 1 ≤ r)
    (huni : IsUniform H r) (Δ C ξ : ℝ) (hΔ : 0 < Δ) (hC : 0 < C) (hξ : 0 < ξ)
    (hdeg : ∀ v, (degree H v : ℝ) ≤ Δ) (hcod : ∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ C)
    (x : V) (i : Fin p) :
    pProb (unif V p) (fun τ => ξ * Δ / (p : ℝ) ^ (r - 1) ≤
        degCyl H x i τ - pE (unif V p) (degCyl H x i)) ≤
      Real.exp (-(ξ ^ 2 * Δ / (2 * C * (r * ((p : ℝ) ^ (r - 1)) ^ 2 / p + ξ * (p : ℝ) ^ (r - 1))))) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hP : (0 : ℝ) < (p : ℝ) ^ (r - 1) := by positivity
  have hWt : ∑ e ∈ H.filter (fun e => x ∈ e), (1 : ℝ) * (e.erase x).card ≤ r * Δ := by
    have : ∀ e ∈ H.filter (fun e => x ∈ e), (1 : ℝ) * (e.erase x).card ≤ r := by
      intro e he
      rw [mem_filter] at he
      rw [card_erase_of_mem he.2, huni e he.1, one_mul]
      exact_mod_cast Nat.sub_le r 1
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    have : ((H.filter (fun e => x ∈ e)).card : ℝ) ≤ Δ := hdeg x
    have : (0 : ℝ) ≤ r := by positivity
    nlinarith
  have h := cyl_upper (ι := V) hp (H.filter (fun e => x ∈ e)) (fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one) (fun e => e.erase x) i C (r * Δ) hC
    (degCyl_gap_le H x C hC.le hcod) hWt (ξ * Δ / (p : ℝ) ^ (r - 1)) (by positivity)
  refine h.trans (le_of_eq ?_)
  congr 2
  field_simp

/- ## Weights -/

theorem weight_part_eq_cyl {p : ℕ} (H : Finset (Finset V)) (w : Finset V → ℝ) (i : Fin p)
    (τ : V → Fin p) : weight w (part H τ i) = cyl H w id i τ := by
  classical
  unfold weight part cyl
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  simp only [id]
  split_ifs <;> simp

theorem pE_weight_cyl {p : ℕ} (hp : 0 < p) (H : Finset (Finset V)) (r : ℕ)
    (huni : IsUniform H r) (w : Finset V → ℝ) (i : Fin p) :
    pE (unif V p) (cyl H w id i) = weight w H * (1 / (p : ℝ)) ^ r := by
  rw [cyl_pE hp, weight, sum_mul]
  refine sum_congr rfl fun e he => ?_
  simp [huni e he]

omit [Fintype V] in
theorem weight_gap_le (H : Finset (Finset V)) (Δ : ℝ)
    (hdeg : ∀ v, (degree H v : ℝ) ≤ Δ) (w : Finset V → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hw : ∀ e ∈ H, w e ≤ m) (v : V) : cylGap (ι := V) H w id v ≤ Δ * m := by
  unfold cylGap
  calc ∑ e ∈ H.filter (fun e => v ∈ id e), w e ≤ ∑ e ∈ H.filter (fun e => v ∈ id e), m :=
        sum_le_sum fun e he => hw e (mem_filter.mp he).1
    _ = (degree H v : ℝ) * m := by rw [sum_const, nsmul_eq_mul]; rfl
    _ ≤ Δ * m := mul_le_mul_of_nonneg_right (hdeg v) hm

/-- Tail bounds for the weights (both directions at once). -/
theorem weight_cyl_tail {p : ℕ} (hp : 0 < p) (H : Finset (Finset V)) (r : ℕ)
    (huni : IsUniform H r) (Δ η ξ : ℝ) (hΔ : 0 < Δ) (hη : 0 < η) (hξ : 0 < ξ)
    (hdeg : ∀ v, (degree H v : ℝ) ≤ Δ) (w : Finset V → ℝ) (hw0 : ∀ e ∈ H, 0 ≤ w e)
    (hwpos : 0 < weight w H) (hwmax : ∀ e ∈ H, w e ≤ η * weight w H) (i : Fin p) :
    pProb (unif V p) (fun τ => ξ * (weight w H / (p : ℝ) ^ r) ≤
        cyl H w id i τ - pE (unif V p) (cyl H w id i)) ≤
      Real.exp (-(ξ ^ 2 / (2 * Δ * η * (r * ((p : ℝ) ^ r) ^ 2 / p + ξ * (p : ℝ) ^ r)))) ∧
    pProb (unif V p) (fun τ => ξ * (weight w H / (p : ℝ) ^ r) ≤
        pE (unif V p) (cyl H w id i) - cyl H w id i τ) ≤
      Real.exp (-(ξ ^ 2 / (2 * Δ * η * (r * ((p : ℝ) ^ r) ^ 2 / p + ξ * (p : ℝ) ^ r)))) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  set ω := weight w H with hω
  have hL0 : 0 < Δ * (η * ω) := by positivity
  have hWt : ∑ e ∈ H, w e * (id e).card ≤ r * ω := by
    rw [hω, weight, mul_sum]
    exact le_of_eq (sum_congr rfl fun e he => by simp [huni e he, mul_comm])
  have hgap := weight_gap_le H Δ hdeg w (η * ω) (by positivity) hwmax
  have ht : 0 < ξ * (ω / (p : ℝ) ^ r) := by positivity
  have heq : (ξ * (ω / (p : ℝ) ^ r)) ^ 2 / (2 * (Δ * (η * ω) * (r * ω) / p +
      Δ * (η * ω) * (ξ * (ω / (p : ℝ) ^ r)))) =
      ξ ^ 2 / (2 * Δ * η * (r * ((p : ℝ) ^ r) ^ 2 / p + ξ * (p : ℝ) ^ r)) := by
    field_simp
  constructor
  · have h := cyl_upper (ι := V) hp H w hw0 id i (Δ * (η * ω)) (r * ω) hL0 hgap hWt _ ht
    rwa [heq] at h
  · have h := cyl_lower (ι := V) hp H w hw0 id i (Δ * (η * ω)) (r * ω) hL0 hgap hWt _ ht
    rwa [heq] at h

/- ## Existence of a good vertex partition -/

omit [Fintype V] in
theorem degree_eq_zero_of_not_mem_biUnion (A H : Finset (Finset V)) (hA : A ⊆ H) {x : V}
    (hx : x ∉ H.biUnion id) : degree A x = 0 := by
  unfold degree
  rw [card_eq_zero, filter_eq_empty_iff]
  intro e he hxe
  exact hx (mem_biUnion.mpr ⟨e, hA he, hxe⟩)

/-- **Step 1.** A random vertex partition is good with positive probability; an additional bad
event `Bad` of probability at most `πB` can be avoided at the same time. -/
theorem vertex_partition_ext {p : ℕ} (hp : 0 < p) (H : Finset (Finset V)) (r : ℕ) (hr : 1 ≤ r)
    (huni : IsUniform H r) (Δ C η ξ : ℝ) (hΔ : 0 < Δ) (hC : 0 < C) (hη : 0 < η) (hξ : 0 < ξ)
    (hdeg : ∀ v, (degree H v : ℝ) ≤ Δ) (hcod : ∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ C)
    {ι : Type*} (W : ι → Finset V → ℝ) (K : Finset ι)
    (hW0 : ∀ k ∈ K, ∀ e ∈ H, 0 ≤ W k e) (hWpos : ∀ k ∈ K, 0 < weight (W k) H)
    (hWmax : ∀ k ∈ K, ∀ e ∈ H, W k e ≤ η * weight (W k) H)
    (Bad : (V → Fin p) → Prop) (πB : ℝ) (hBad : pProb (unif V p) Bad ≤ πB)
    (hfail : ((H.biUnion id).card * p : ℝ) * Real.exp (-(ξ ^ 2 * Δ /
        (2 * C * (r * ((p : ℝ) ^ (r - 1)) ^ 2 / p + ξ * (p : ℝ) ^ (r - 1))))) +
      (2 * K.card * p : ℝ) * Real.exp (-(ξ ^ 2 /
        (2 * Δ * η * (r * ((p : ℝ) ^ r) ^ 2 / p + ξ * (p : ℝ) ^ r)))) + πB < 1) :
    ∃ τ : V → Fin p, (∀ x i, (degree (part H τ i) x : ℝ) ≤ (1 + ξ) * Δ / (p : ℝ) ^ (r - 1)) ∧
      (∀ k ∈ K, ∀ i, |weight (W k) (part H τ i) - weight (W k) H / (p : ℝ) ^ r| ≤
        ξ * (weight (W k) H / (p : ℝ) ^ r)) ∧ ¬ Bad τ := by
  classical
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hP := unif_isPMF (ι := V) p hp
  set U := H.biUnion id with hU
  set E2 := ξ ^ 2 * Δ / (2 * C * (r * ((p : ℝ) ^ (r - 1)) ^ 2 / p + ξ * (p : ℝ) ^ (r - 1)))
  set E1 := ξ ^ 2 / (2 * Δ * η * (r * ((p : ℝ) ^ r) ^ 2 / p + ξ * (p : ℝ) ^ r))
  set bad1 : (V → Fin p) → Prop := fun τ => ∃ xi ∈ U ×ˢ (univ : Finset (Fin p)),
    ξ * Δ / (p : ℝ) ^ (r - 1) ≤ degCyl H xi.1 xi.2 τ - pE (unif V p) (degCyl H xi.1 xi.2)
  set bad2 : (V → Fin p) → Prop := fun τ => ∃ ki ∈ K ×ˢ (univ : Finset (Fin p)),
    ξ * (weight (W ki.1) H / (p : ℝ) ^ r) ≤
      cyl H (W ki.1) id ki.2 τ - pE (unif V p) (cyl H (W ki.1) id ki.2)
  set bad3 : (V → Fin p) → Prop := fun τ => ∃ ki ∈ K ×ˢ (univ : Finset (Fin p)),
    ξ * (weight (W ki.1) H / (p : ℝ) ^ r) ≤
      pE (unif V p) (cyl H (W ki.1) id ki.2) - cyl H (W ki.1) id ki.2 τ
  have h1 : pProb (unif V p) bad1 ≤ (U.card * p : ℝ) * Real.exp (-E2) := by
    refine (pProb_exists_le hP _ _).trans ?_
    refine (sum_le_sum fun xi _ => degCyl_tail hp H r hr huni Δ C ξ hΔ hC hξ hdeg hcod
      xi.1 xi.2).trans (le_of_eq ?_)
    rw [sum_const, card_product, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h2 : pProb (unif V p) bad2 ≤ (K.card * p : ℝ) * Real.exp (-E1) := by
    refine (pProb_exists_le hP _ _).trans ?_
    refine (sum_le_sum fun ki hki => (weight_cyl_tail hp H r huni Δ η ξ hΔ hη hξ hdeg (W ki.1)
      (hW0 _ (mem_product.mp hki).1) (hWpos _ (mem_product.mp hki).1)
      (hWmax _ (mem_product.mp hki).1) ki.2).1).trans (le_of_eq ?_)
    rw [sum_const, card_product, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h3 : pProb (unif V p) bad3 ≤ (K.card * p : ℝ) * Real.exp (-E1) := by
    refine (pProb_exists_le hP _ _).trans ?_
    refine (sum_le_sum fun ki hki => (weight_cyl_tail hp H r huni Δ η ξ hΔ hη hξ hdeg (W ki.1)
      (hW0 _ (mem_product.mp hki).1) (hWpos _ (mem_product.mp hki).1)
      (hWmax _ (mem_product.mp hki).1) ki.2).2).trans (le_of_eq ?_)
    rw [sum_const, card_product, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hall : pProb (unif V p) (fun τ => bad1 τ ∨ bad2 τ ∨ bad3 τ ∨ Bad τ) < 1 := by
    have := pProb_or_le hP bad1 (fun τ => bad2 τ ∨ bad3 τ ∨ Bad τ)
    have := pProb_or_le hP bad2 (fun τ => bad3 τ ∨ Bad τ)
    have := pProb_or_le hP bad3 Bad
    linarith
  obtain ⟨τ, _, hτ⟩ := exists_of_pProb_lt_one hP hall
  simp only [not_or] at hτ
  obtain ⟨n1, n2, n3, n4⟩ := hτ
  refine ⟨τ, fun x i => ?_, fun k hk i => ?_, n4⟩
  · have hrhs : 0 ≤ (1 + ξ) * Δ / (p : ℝ) ^ (r - 1) := by positivity
    by_cases hx : x ∈ U
    · have hn : ¬ (ξ * Δ / (p : ℝ) ^ (r - 1) ≤
          degCyl H x i τ - pE (unif V p) (degCyl H x i)) :=
        fun h => n1 ⟨(x, i), mem_product.mpr ⟨hx, mem_univ _⟩, h⟩
      push_neg at hn
      rw [pE_degCyl hp H r huni x i, one_div_pow] at hn
      have hd := degree_part_le_degCyl H x i τ
      have : (degree H x : ℝ) * (1 / (p : ℝ) ^ (r - 1)) ≤ Δ * (1 / (p : ℝ) ^ (r - 1)) :=
        mul_le_mul_of_nonneg_right (hdeg x) (by positivity)
      have e : (1 + ξ) * Δ / (p : ℝ) ^ (r - 1) =
          Δ * (1 / (p : ℝ) ^ (r - 1)) + ξ * Δ / (p : ℝ) ^ (r - 1) := by ring
      rw [e]; linarith
    · rw [degree_eq_zero_of_not_mem_biUnion _ H (part_subset H τ i) hx]
      simpa using hrhs
  · have hn2 : ¬ (ξ * (weight (W k) H / (p : ℝ) ^ r) ≤
        cyl H (W k) id i τ - pE (unif V p) (cyl H (W k) id i)) :=
      fun h => n2 ⟨(k, i), mem_product.mpr ⟨hk, mem_univ _⟩, h⟩
    have hn3 : ¬ (ξ * (weight (W k) H / (p : ℝ) ^ r) ≤
        pE (unif V p) (cyl H (W k) id i) - cyl H (W k) id i τ) :=
      fun h => n3 ⟨(k, i), mem_product.mpr ⟨hk, mem_univ _⟩, h⟩
    push_neg at hn2 hn3
    rw [pE_weight_cyl hp H r huni, one_div_pow, ← div_eq_mul_one_div] at hn2 hn3
    rw [weight_part_eq_cyl, abs_le]
    constructor <;> linarith

/-- **Step 1.** A random vertex partition is good with positive probability. -/
theorem vertex_partition {p : ℕ} (hp : 0 < p) (H : Finset (Finset V)) (r : ℕ) (hr : 1 ≤ r)
    (huni : IsUniform H r) (Δ C η ξ : ℝ) (hΔ : 0 < Δ) (hC : 0 < C) (hη : 0 < η) (hξ : 0 < ξ)
    (hdeg : ∀ v, (degree H v : ℝ) ≤ Δ) (hcod : ∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ C)
    {ι : Type*} (W : ι → Finset V → ℝ) (K : Finset ι)
    (hW0 : ∀ k ∈ K, ∀ e ∈ H, 0 ≤ W k e) (hWpos : ∀ k ∈ K, 0 < weight (W k) H)
    (hWmax : ∀ k ∈ K, ∀ e ∈ H, W k e ≤ η * weight (W k) H)
    (hfail : ((H.biUnion id).card * p : ℝ) * Real.exp (-(ξ ^ 2 * Δ /
        (2 * C * (r * ((p : ℝ) ^ (r - 1)) ^ 2 / p + ξ * (p : ℝ) ^ (r - 1))))) +
      (2 * K.card * p : ℝ) * Real.exp (-(ξ ^ 2 /
        (2 * Δ * η * (r * ((p : ℝ) ^ r) ^ 2 / p + ξ * (p : ℝ) ^ r)))) < 1) :
    ∃ τ : V → Fin p, (∀ x i, (degree (part H τ i) x : ℝ) ≤ (1 + ξ) * Δ / (p : ℝ) ^ (r - 1)) ∧
      ∀ k ∈ K, ∀ i, |weight (W k) (part H τ i) - weight (W k) H / (p : ℝ) ^ r| ≤
        ξ * (weight (W k) H / (p : ℝ) ^ r) := by
  classical
  obtain ⟨τ, h1, h2, -⟩ := vertex_partition_ext hp H r hr huni Δ C η ξ hΔ hC hη hξ hdeg hcod W K
    hW0 hWpos hWmax (fun _ => False) 0 (by unfold pProb pE; simp) (by linarith)
  exact ⟨τ, h1, h2⟩

end Pseudorandom

end FlattenedPS12

/- PseudorandomLib.EdgePartition -/
section FlattenedPS13
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Step 2: a random edge partition

Every edge receives one of `q` colours uniformly at random. For a family of edge sets `A i`
(the parts of Step 1) let `cls A f i j` be the edges of `A i` with colour `j`. With positive
probability all degrees, codegrees and relevant weights of all classes are close to their
expectations (upper bounds only).
-/

namespace Pseudorandom

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges of `A i` with colour `j`. -/
def cls {p q : ℕ} (A : Fin p → Finset (Finset V)) (f : Finset V → Fin q) (i : Fin p)
    (j : Fin q) : Finset (Finset V) :=
  (A i).filter (fun e => f e = j)

omit [Fintype V] [DecidableEq V] in
theorem cls_subset {p q : ℕ} (A : Fin p → Finset (Finset V)) (f : Finset V → Fin q) (i : Fin p)
    (j : Fin q) : cls A f i j ⊆ A i := filter_subset _ _

/- ## Colour classes of single edges -/

section Single

variable {q : ℕ}

theorem cyl_single_eq (S : Finset (Finset V)) (w : Finset V → ℝ) (j : Fin q)
    (f : Finset V → Fin q) :
    cyl S w (fun e => {e}) j f = ∑ e ∈ S.filter (fun e => f e = j), w e := by
  classical
  unfold cyl
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  simp only [mem_singleton, forall_eq]
  split_ifs <;> simp

theorem pE_cyl_single (hq : 0 < q) (S : Finset (Finset V)) (w : Finset V → ℝ) (j : Fin q) :
    pE (unif (Finset V) q) (cyl S w (fun e => {e}) j) = (∑ e ∈ S, w e) * (1 / q) := by
  rw [cyl_pE hq, sum_mul]
  simp

omit [Fintype V] in
theorem cylGap_single_le (S : Finset (Finset V)) (w : Finset V → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hw : ∀ e ∈ S, w e ≤ L) (v : Finset V) : cylGap S w (fun e => {e}) v ≤ L := by
  classical
  unfold cylGap
  by_cases hv : v ∈ S
  · have : S.filter (fun s => v ∈ ({s} : Finset (Finset V))) = {v} := by
      ext s; simp only [mem_filter, mem_singleton]; constructor
      · rintro ⟨_, h⟩; exact h.symm
      · rintro rfl; exact ⟨hv, rfl⟩
    rw [this, sum_singleton]; exact hw v hv
  · have : S.filter (fun s => v ∈ ({s} : Finset (Finset V))) = ∅ := by
      rw [filter_eq_empty_iff]; intro s hs h; rw [mem_singleton] at h; exact hv (h ▸ hs)
    rw [this, sum_empty]; exact hL

/-- Tail bound for the weight of a colour class. -/
theorem single_tail (hq : 0 < q) (S : Finset (Finset V)) (w : Finset V → ℝ)
    (hw0 : ∀ e ∈ S, 0 ≤ w e) (L Wt : ℝ) (hL : 0 < L) (hwL : ∀ e ∈ S, w e ≤ L)
    (hWt : ∑ e ∈ S, w e ≤ Wt) (j : Fin q) (t : ℝ) (ht : 0 < t) :
    pProb (unif (Finset V) q) (fun f => t ≤ cyl S w (fun e => {e}) j f -
        pE (unif (Finset V) q) (cyl S w (fun e => {e}) j)) ≤
      Real.exp (-(t ^ 2 / (2 * (L * Wt / q + L * t)))) := by
  refine cyl_upper hq S w hw0 (fun e => {e}) j L Wt hL
    (cylGap_single_le S w L hL.le hwL) ?_ t ht
  simpa using hWt

end Single

/- ## Degrees and codegrees outside the vertex set of `H` -/

omit [Fintype V] in
theorem codegree_eq_zero_of_not_mem (A H : Finset (Finset V)) (hA : A ⊆ H) {x y : V}
    (h : x ∉ H.biUnion id ∨ y ∉ H.biUnion id) : codegree A x y = 0 := by
  unfold codegree
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro e he ⟨hx, hy⟩
  rcases h with h | h
  · exact h (mem_biUnion.mpr ⟨e, hA he, hx⟩)
  · exact h (mem_biUnion.mpr ⟨e, hA he, hy⟩)

/- ## Existence of a good edge partition -/

/-- **Step 2.** A random edge partition is good with positive probability; an additional bad
event `Bad` of probability at most `πB` can be avoided at the same time. -/
theorem edge_partition_ext {p q : ℕ} (hq : 0 < q) (H : Finset (Finset V))
    (A : Fin p → Finset (Finset V)) (hA : ∀ i, A i ⊆ H) (D₁ C t₃ t₄ : ℝ) (ht₃ : 0 < t₃)
    (ht₄ : 0 < t₄) (hdeg : ∀ i x, (degree (A i) x : ℝ) ≤ D₁)
    (hcod : ∀ i x y, x ≠ y → (codegree (A i) x y : ℝ) ≤ C)
    {ι : Type*} (W : ι → Finset V → ℝ) (K : Finset ι) (η β γ : ℝ) (hη : 0 < η) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hW0 : ∀ k ∈ K, ∀ e ∈ H, 0 ≤ W k e) (hWpos : ∀ k ∈ K, 0 < weight (W k) H)
    (hWmax : ∀ k ∈ K, ∀ e ∈ H, W k e ≤ η * weight (W k) H)
    (hWA : ∀ k ∈ K, ∀ i, weight (W k) (A i) ≤ β * weight (W k) H)
    (Bad : (Finset V → Fin q) → Prop) (πB : ℝ) (hBad : pProb (unif (Finset V) q) Bad ≤ πB)
    (hfail : ((H.biUnion id).card * p * q : ℝ) *
        Real.exp (-(t₃ ^ 2 / (2 * (1 * D₁ / q + 1 * t₃)))) +
      ((H.biUnion id).card ^ 2 * p * q : ℝ) *
        Real.exp (-(t₄ ^ 2 / (2 * (1 * C / q + 1 * t₄)))) +
      (K.card * p * q : ℝ) * Real.exp (-(γ ^ 2 / (2 * η * (β / q + γ)))) + πB < 1) :
    ∃ f : Finset V → Fin q,
      (∀ i j x, (degree (cls A f i j) x : ℝ) ≤ D₁ / q + t₃) ∧
      (∀ i j x y, x ≠ y → (codegree (cls A f i j) x y : ℝ) ≤ C / q + t₄) ∧
      (∀ k ∈ K, ∀ i j, weight (W k) (cls A f i j) ≤ β * weight (W k) H / q +
        γ * weight (W k) H) ∧ ¬ Bad f := by
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hP := unif_isPMF (ι := Finset V) q hq
  set U := H.biUnion id with hU
  set Sd : Fin p → V → Finset (Finset V) := fun i x => (A i).filter (fun e => x ∈ e)
  set Sc : Fin p → V × V → Finset (Finset V) :=
    fun i xy => (A i).filter (fun e => xy.1 ∈ e ∧ xy.2 ∈ e)
  have hdegS : ∀ i x (j : Fin q) (f : Finset V → Fin q), (degree (cls A f i j) x : ℝ) =
      cyl (Sd i x) (fun _ => 1) (fun e => {e}) j f := by
    intro i x j f
    rw [cyl_single_eq, sum_const, nsmul_eq_mul, mul_one]
    unfold degree cls
    congr 2
    ext e; simp only [Sd, mem_filter]; tauto
  have hcodS : ∀ i x y (j : Fin q) (f : Finset V → Fin q), (codegree (cls A f i j) x y : ℝ) =
      cyl (Sc i (x, y)) (fun _ => 1) (fun e => {e}) j f := by
    intro i x y j f
    rw [cyl_single_eq, sum_const, nsmul_eq_mul, mul_one]
    unfold codegree cls
    congr 2
    ext e; simp only [Sc, mem_filter]; tauto
  have hwS : ∀ k i (j : Fin q) (f : Finset V → Fin q), weight (W k) (cls A f i j) = cyl (A i) (W k) (fun e => {e}) j f := by
    intro k i j f
    rw [cyl_single_eq]; rfl
  set P3 := U ×ˢ ((univ : Finset (Fin p)) ×ˢ (univ : Finset (Fin q)))
  set P4 := (U ×ˢ U).filter (fun xy => xy.1 ≠ xy.2) ×ˢ
    ((univ : Finset (Fin p)) ×ˢ (univ : Finset (Fin q)))
  set P5 := K ×ˢ ((univ : Finset (Fin p)) ×ˢ (univ : Finset (Fin q)))
  set bad3 : (Finset V → Fin q) → Prop := fun f => ∃ a ∈ P3,
    t₃ ≤ cyl (Sd a.2.1 a.1) (fun _ => 1) (fun e => {e}) a.2.2 f -
      pE (unif (Finset V) q) (cyl (Sd a.2.1 a.1) (fun _ => 1) (fun e => {e}) a.2.2)
  set bad4 : (Finset V → Fin q) → Prop := fun f => ∃ a ∈ P4,
    t₄ ≤ cyl (Sc a.2.1 a.1) (fun _ => 1) (fun e => {e}) a.2.2 f -
      pE (unif (Finset V) q) (cyl (Sc a.2.1 a.1) (fun _ => 1) (fun e => {e}) a.2.2)
  set bad5 : (Finset V → Fin q) → Prop := fun f => ∃ a ∈ P5,
    γ * weight (W a.1) H ≤ cyl (A a.2.1) (W a.1) (fun e => {e}) a.2.2 f -
      pE (unif (Finset V) q) (cyl (A a.2.1) (W a.1) (fun e => {e}) a.2.2)
  have h3 : pProb (unif (Finset V) q) bad3 ≤
      (U.card * p * q : ℝ) * Real.exp (-(t₃ ^ 2 / (2 * (1 * D₁ / q + 1 * t₃)))) := by
    refine (pProb_exists_le hP _ _).trans ?_
    refine (sum_le_sum fun a _ => single_tail hq (Sd a.2.1 a.1) (fun _ => 1)
      (fun _ _ => zero_le_one) 1 D₁ one_pos (fun _ _ => le_rfl) ?_ a.2.2 t₃ ht₃).trans
      (le_of_eq ?_)
    · have := hdeg a.2.1 a.1
      unfold degree at this
      simpa [Sd] using this
    · rw [sum_const, card_product, card_product, card_univ, card_univ, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h4 : pProb (unif (Finset V) q) bad4 ≤
      (U.card ^ 2 * p * q : ℝ) * Real.exp (-(t₄ ^ 2 / (2 * (1 * C / q + 1 * t₄)))) := by
    refine (pProb_exists_le hP _ _).trans ?_
    refine (sum_le_sum fun a ha => single_tail hq (Sc a.2.1 a.1) (fun _ => 1)
      (fun _ _ => zero_le_one) 1 C one_pos (fun _ _ => le_rfl) ?_ a.2.2 t₄ ht₄).trans ?_
    · have hne : a.1.1 ≠ a.1.2 := (mem_filter.mp (mem_product.mp ha).1).2
      have := hcod a.2.1 a.1.1 a.1.2 hne
      unfold codegree at this
      simpa [Sc] using this
    · rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [card_product, card_product, card_univ, card_univ, Fintype.card_fin,
        Fintype.card_fin]
      have : ((U ×ˢ U).filter (fun xy => xy.1 ≠ xy.2)).card ≤ U.card ^ 2 := by
        refine (card_filter_le _ _).trans ?_
        rw [card_product, sq]
      push_cast
      have h' : (((U ×ˢ U).filter (fun xy => xy.1 ≠ xy.2)).card : ℝ) ≤ U.card ^ 2 := by
        exact_mod_cast this
      have : (0 : ℝ) ≤ p * q := by positivity
      nlinarith
  have h5 : pProb (unif (Finset V) q) bad5 ≤
      (K.card * p * q : ℝ) * Real.exp (-(γ ^ 2 / (2 * η * (β / q + γ)))) := by
    refine (pProb_exists_le hP _ _).trans ?_
    refine (sum_le_sum (g := fun _ => Real.exp (-(γ ^ 2 / (2 * η * (β / q + γ)))))
      fun a ha => ?_).trans (le_of_eq ?_)
    · have hk := (mem_product.mp ha).1
      set ω := weight (W a.1) H
      have hω := hWpos a.1 hk
      have h := single_tail hq (A a.2.1) (W a.1) (fun e he => hW0 a.1 hk e (hA _ he))
        (η * ω) (β * ω) (by positivity) (fun e he => hWmax a.1 hk e (hA _ he))
        (hWA a.1 hk a.2.1) a.2.2 (γ * ω) (by positivity)
      refine h.trans (le_of_eq ?_)
      have : 0 < β + γ * q := by positivity
      have hω0 : ω ≠ 0 := hω.ne'
      congr 2
      field_simp
    · rw [sum_const, card_product, card_product, card_univ, card_univ, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hall : pProb (unif (Finset V) q) (fun f => bad3 f ∨ bad4 f ∨ bad5 f ∨ Bad f) < 1 := by
    have := pProb_or_le hP bad3 (fun f => bad4 f ∨ bad5 f ∨ Bad f)
    have := pProb_or_le hP bad4 (fun f => bad5 f ∨ Bad f)
    have := pProb_or_le hP bad5 Bad
    linarith
  obtain ⟨f, _, hf⟩ := exists_of_pProb_lt_one hP hall
  simp only [not_or] at hf
  obtain ⟨n3, n4, n5, n6⟩ := hf
  refine ⟨f, fun i j x => ?_, fun i j x y hxy => ?_, fun k hk i j => ?_, n6⟩
  · by_cases hx : x ∈ U
    · have hn : ¬ (t₃ ≤ cyl (Sd i x) (fun _ => 1) (fun e => {e}) j f -
          pE (unif (Finset V) q) (cyl (Sd i x) (fun _ => 1) (fun e => {e}) j)) :=
        fun h => n3 ⟨(x, i, j), by simp [P3, hx], h⟩
      push_neg at hn
      rw [pE_cyl_single hq] at hn
      rw [hdegS]
      have hd := hdeg i x
      have : (∑ e ∈ Sd i x, (fun _ => (1 : ℝ)) e) = degree (A i) x := by
        simp only [sum_const, nsmul_eq_mul, mul_one]; rfl
      rw [this] at hn
      have : (degree (A i) x : ℝ) * (1 / q) ≤ D₁ / q := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hd hqR.le
      linarith
    · rw [degree_eq_zero_of_not_mem_biUnion _ H ((cls_subset A f i j).trans (hA i)) hx]
      have : 0 ≤ D₁ := le_trans (by positivity) (hdeg i x)
      simp only [Nat.cast_zero]
      positivity
  · by_cases hU2 : x ∈ U ∧ y ∈ U
    · have hn : ¬ (t₄ ≤ cyl (Sc i (x, y)) (fun _ => 1) (fun e => {e}) j f -
          pE (unif (Finset V) q) (cyl (Sc i (x, y)) (fun _ => 1) (fun e => {e}) j)) :=
        fun h => n4 ⟨((x, y), i, j), by simp [P4, hU2.1, hU2.2, hxy], h⟩
      push_neg at hn
      rw [pE_cyl_single hq] at hn
      rw [hcodS]
      have hd := hcod i x y hxy
      have : (∑ e ∈ Sc i (x, y), (fun _ => (1 : ℝ)) e) = codegree (A i) x y := by
        simp only [sum_const, nsmul_eq_mul, mul_one]; rfl
      rw [this] at hn
      have : (codegree (A i) x y : ℝ) * (1 / q) ≤ C / q := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hd hqR.le
      linarith
    · rw [not_and_or] at hU2
      rw [codegree_eq_zero_of_not_mem _ H ((cls_subset A f i j).trans (hA i)) hU2]
      have : 0 ≤ C := le_trans (by positivity) (hcod i x y hxy)
      simp only [Nat.cast_zero]
      positivity
  · have hn : ¬ (γ * weight (W k) H ≤ cyl (A i) (W k) (fun e => {e}) j f -
        pE (unif (Finset V) q) (cyl (A i) (W k) (fun e => {e}) j)) :=
      fun h => n5 ⟨(k, i, j), by simp [P5, hk], h⟩
    push_neg at hn
    rw [pE_cyl_single hq] at hn
    rw [hwS]
    have hb := hWA k hk i
    have : (∑ e ∈ A i, W k e) * (1 / q) ≤ β * weight (W k) H / q := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hb hqR.le
    linarith

/-- **Step 2.** A random edge partition is good with positive probability. -/
theorem edge_partition {p q : ℕ} (hq : 0 < q) (H : Finset (Finset V))
    (A : Fin p → Finset (Finset V)) (hA : ∀ i, A i ⊆ H) (D₁ C t₃ t₄ : ℝ) (ht₃ : 0 < t₃)
    (ht₄ : 0 < t₄) (hdeg : ∀ i x, (degree (A i) x : ℝ) ≤ D₁)
    (hcod : ∀ i x y, x ≠ y → (codegree (A i) x y : ℝ) ≤ C)
    {ι : Type*} (W : ι → Finset V → ℝ) (K : Finset ι) (η β γ : ℝ) (hη : 0 < η) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hW0 : ∀ k ∈ K, ∀ e ∈ H, 0 ≤ W k e) (hWpos : ∀ k ∈ K, 0 < weight (W k) H)
    (hWmax : ∀ k ∈ K, ∀ e ∈ H, W k e ≤ η * weight (W k) H)
    (hWA : ∀ k ∈ K, ∀ i, weight (W k) (A i) ≤ β * weight (W k) H)
    (hfail : ((H.biUnion id).card * p * q : ℝ) *
        Real.exp (-(t₃ ^ 2 / (2 * (1 * D₁ / q + 1 * t₃)))) +
      ((H.biUnion id).card ^ 2 * p * q : ℝ) *
        Real.exp (-(t₄ ^ 2 / (2 * (1 * C / q + 1 * t₄)))) +
      (K.card * p * q : ℝ) * Real.exp (-(γ ^ 2 / (2 * η * (β / q + γ)))) < 1) :
    ∃ f : Finset V → Fin q,
      (∀ i j x, (degree (cls A f i j) x : ℝ) ≤ D₁ / q + t₃) ∧
      (∀ i j x y, x ≠ y → (codegree (cls A f i j) x y : ℝ) ≤ C / q + t₄) ∧
      ∀ k ∈ K, ∀ i j, weight (W k) (cls A f i j) ≤ β * weight (W k) H / q +
        γ * weight (W k) H := by
  classical
  obtain ⟨f, h1, h2, h3, -⟩ := edge_partition_ext hq H A hA D₁ C t₃ t₄ ht₃ ht₄ hdeg hcod W K
    η β γ hη hβ hγ hW0 hWpos hWmax hWA (fun _ => False) 0 (by unfold pProb pE; simp) (by linarith)
  exact ⟨f, h1, h2, h3⟩

end Pseudorandom

end FlattenedPS13

/- PseudorandomLib.Thinning -/
section FlattenedPS14
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Thinning a random set of edges to exact marginals

If a random set of edges `M` contains every edge `e ∈ A` with probability at least `x`, then
deleting every edge `e` independently with a suitable probability produces a random subset
`N ⊆ M ∩ A` that contains every edge of `A` with probability exactly `x`.
-/

namespace Pseudorandom

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The marginal probability of an edge. -/
noncomputable def marg (μ : Finset (Finset V) → ℝ) (e : Finset V) : ℝ :=
  ∑ M, μ M * (if e ∈ M then 1 else 0)

/-- **Thinning.** -/
theorem thinning (A : Finset (Finset V)) (μ : Finset (Finset V) → ℝ) (hμ0 : ∀ M, 0 ≤ μ M)
    (hμ1 : ∑ M, μ M = 1) (x : ℝ) (hx0 : 0 ≤ x) (hmarg : ∀ e ∈ A, x ≤ marg μ e) :
    ∃ ν : Finset (Finset V) → ℝ, (∀ N, 0 ≤ ν N) ∧ ∑ N, ν N = 1 ∧
      (∀ N, ν N ≠ 0 → ∃ M, μ M ≠ 0 ∧ N ⊆ M ∧ N ⊆ A) ∧ ∀ e ∈ A, marg ν e = x := by
  classical
  -- keep probabilities
  set s : Finset V → ℝ := fun e => if e ∈ A then x / marg μ e else 0 with hs
  have hs0 : ∀ e, 0 ≤ s e := by
    intro e
    simp only [hs]
    split_ifs with he
    · exact div_nonneg hx0 (hx0.trans (hmarg e he))
    · exact le_rfl
  have hs1 : ∀ e, s e ≤ 1 := by
    intro e
    simp only [hs]
    split_ifs with he
    · rcases (hx0.trans (hmarg e he)).lt_or_eq with hpos | hzero
      · rw [div_le_one hpos]; exact hmarg e he
      · rw [← hzero, div_zero]; norm_num
    · norm_num
  set Pc : Finset V → Bool → ℝ := fun e b => if b then s e else 1 - s e with hPc
  have hP : IsPMF Pc := by
    refine ⟨fun e b => ?_, fun e => ?_⟩
    · simp only [hPc]; split_ifs
      · exact hs0 e
      · linarith [hs1 e]
    · simp [hPc]
  set thin : Finset (Finset V) → (Finset V → Bool) → Finset (Finset V) :=
    fun M c => M.filter (fun e => e ∈ A ∧ c e = true) with hthin
  set ν : Finset (Finset V) → ℝ :=
    fun N => ∑ M, μ M * pE Pc (fun c => if thin M c = N then 1 else 0) with hν
  refine ⟨ν, fun N => ?_, ?_, fun N hN => ?_, fun e he => ?_⟩
  · exact sum_nonneg fun M _ => mul_nonneg (hμ0 M)
      (pE_nonneg hP fun c => by split_ifs <;> norm_num)
  · simp only [hν]
    rw [sum_comm]
    conv_rhs => rw [← hμ1]
    refine sum_congr rfl fun M _ => ?_
    rw [← mul_sum, ← pE_sum]
    have : (fun c => ∑ N, (if thin M c = N then (1 : ℝ) else 0)) = fun _ => 1 := by
      funext c; simp
    rw [this, pE_const hP, mul_one]
  · obtain ⟨M, _, hM⟩ := exists_ne_zero_of_sum_ne_zero hN
    have hμM : μ M ≠ 0 := left_ne_zero_of_mul hM
    have hE := right_ne_zero_of_mul hM
    obtain ⟨c, _, hc⟩ := exists_ne_zero_of_sum_ne_zero hE
    have hc' := right_ne_zero_of_mul hc
    have hNc : thin M c = N := by by_contra h; exact hc' (if_neg h)
    refine ⟨M, hμM, ?_, ?_⟩
    · rw [← hNc]; exact filter_subset _ _
    · rw [← hNc]; intro f hf; exact (mem_filter.mp hf).2.1
  · unfold marg
    simp only [hν]
    simp_rw [sum_mul]
    rw [sum_comm]
    have key : ∀ M, ∑ N, μ M * pE Pc (fun c => if thin M c = N then (1 : ℝ) else 0) *
        (if e ∈ N then 1 else 0) = μ M * ((if e ∈ M then 1 else 0) * s e) := by
      intro M
      simp_rw [mul_assoc]
      rw [← mul_sum]
      congr 1
      have h1 : ∀ N, pE Pc (fun c => if thin M c = N then (1 : ℝ) else 0) *
          (if e ∈ N then 1 else 0) =
          pE Pc (fun c => (if thin M c = N then (1 : ℝ) else 0) * (if e ∈ N then 1 else 0)) := by
        intro N; rw [mul_comm, ← pE_const_mul]; congr 1; funext c; ring
      simp_rw [h1]
      rw [← pE_sum]
      have h2 : (fun c => ∑ N, (if thin M c = N then (1 : ℝ) else 0) *
          (if e ∈ N then 1 else 0)) = fun c => (if e ∈ M then 1 else 0) *
            (if c e = true then 1 else 0) := by
        funext c
        rw [sum_eq_single (thin M c)]
        · simp only [if_true, one_mul, hthin, mem_filter]
          by_cases heM : e ∈ M <;> by_cases hce : c e = true <;> simp [heM, hce, he]
        · intro N _ hN; rw [if_neg (Ne.symm hN), zero_mul]
        · intro h; exact absurd (mem_univ _) h
      rw [h2, pE_const_mul, pE_coord hP e (fun b => if b = true then (1 : ℝ) else 0)]
      simp [hPc]
    simp_rw [key]
    have : ∀ M, μ M * ((if e ∈ M then (1 : ℝ) else 0) * s e) =
        μ M * (if e ∈ M then 1 else 0) * s e := fun M => by ring
    simp_rw [this]
    rw [← sum_mul]
    change marg μ e * s e = x
    simp only [hs, if_pos he]
    rcases (hx0.trans (hmarg e he)).lt_or_eq with hpos | hzero
    · field_simp
    · have hx : x = 0 := le_antisymm (hzero ▸ hmarg e he) hx0
      rw [← hzero, hx]; simp

end Pseudorandom

end FlattenedPS14

/- PseudorandomLib.RandomMatching -/
section FlattenedPS15
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Step 3: combining random matchings of the parts

We are given vertex-disjoint parts `i ∈ [p]`, each split into `q` edge classes `A i j`, and
for each class a random matching `N ⊆ A i j` that contains every edge of `A i j` with
probability exactly `x`. For every part independently we pick a uniformly random class `j`
and a random matching of that class. The union `M` is a matching, every edge of every class
is in `M` with probability `x / q`, and the weight of `M` is concentrated by the
bounded-differences inequality (one coordinate per part).
-/

namespace Pseudorandom

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- `ω(N ∩ A)` as a sum over `A`. -/
theorem weight_inter_eq (w : Finset V → ℝ) (N A : Finset (Finset V)) :
    weight w (N ∩ A) = ∑ e ∈ A, w e * (if e ∈ N then 1 else 0) := by
  classical
  unfold weight
  rw [inter_comm, ← filter_mem_eq_inter, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-- Expected weight of `N ∩ A` for a random `N` with exact marginals on `A`. -/
theorem sum_weight_inter (w : Finset V → ℝ) (A : Finset (Finset V))
    (ν : Finset (Finset V) → ℝ) (x : ℝ) (hmarg : ∀ e ∈ A, marg ν e = x) :
    ∑ N, ν N * weight w (N ∩ A) = x * weight w A := by
  simp_rw [weight_inter_eq, mul_sum]
  rw [sum_comm, weight, mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [← hmarg e he, marg, sum_mul]
  exact sum_congr rfl fun N _ => by ring

/-- **Step 3.** -/
theorem random_matching {p q : ℕ} (hq : 0 < q) (H : Finset (Finset V))
    (hne : ∀ e ∈ H, e.Nonempty)
    (A : Fin p → Fin q → Finset (Finset V)) (hAH : ∀ i j, A i j ⊆ H)
    (hdisj : ∀ i i', i ≠ i' → ∀ j j', ∀ e ∈ A i j, ∀ f ∈ A i' j', Disjoint e f)
    (ν : Fin p → Fin q → Finset (Finset V) → ℝ) (hν0 : ∀ i j N, 0 ≤ ν i j N)
    (hν1 : ∀ i j, ∑ N, ν i j N = 1)
    (hνsupp : ∀ i j N, ν i j N ≠ 0 → IsMatching N ∧ N ⊆ A i j)
    (x : ℝ) (hνmarg : ∀ i j, ∀ e ∈ A i j, marg (ν i j) e = x)
    {ι : Type*} (W : ι → Finset V → ℝ) (K : Finset ι) (hW0 : ∀ k ∈ K, ∀ e ∈ H, 0 ≤ W k e)
    (c t : ι → ℝ) (hc : ∀ k ∈ K, 0 < c k) (ht : ∀ k ∈ K, 0 < t k)
    (hcb : ∀ k ∈ K, ∀ i j, weight (W k) (A i j) ≤ c k)
    (hfail : ∑ k ∈ K, 2 * Real.exp (-(t k ^ 2 / (2 * (p * c k ^ 2 + c k * t k)))) < 1) :
    ∃ M ⊆ H, IsMatching M ∧ ∀ k ∈ K,
      |weight (W k) M - x / q * ∑ i, ∑ j, weight (W k) (A i j)| < t k := by
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  -- the product space
  set P : Fin p → Fin q × Finset (Finset V) → ℝ := fun i a => ν i a.1 a.2 / q with hPdef
  have hP : IsPMF P := by
    refine ⟨fun i a => div_nonneg (hν0 _ _ _) hqR.le, fun i => ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [hPdef]
    simp_rw [← sum_div, hν1]
    simp [hqR.ne']
  set g : ι → Fin p → Fin q × Finset (Finset V) → ℝ :=
    fun k i a => weight (W k) (a.2 ∩ A i a.1) with hgdef
  set F : ι → (Fin p → Fin q × Finset (Finset V)) → ℝ := fun k ω => ∑ i, g k i (ω i)
    with hFdef
  set Mω : (Fin p → Fin q × Finset (Finset V)) → Finset (Finset V) :=
    fun ω => univ.biUnion (fun i => (ω i).2 ∩ A i (ω i).1) with hMdef
  -- basic facts
  have hg0 : ∀ k ∈ K, ∀ i a, 0 ≤ g k i a := fun k hk i a =>
    sum_nonneg fun e he => hW0 k hk e (hAH _ _ (mem_inter.mp he).2)
  have hgc : ∀ k ∈ K, ∀ i a, g k i a ≤ c k := by
    intro k hk i a
    refine le_trans ?_ (hcb k hk i a.1)
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right
      fun e he _ => hW0 k hk e (hAH _ _ he)
  have hEF : ∀ k, pE P (F k) = x / q * ∑ i, ∑ j, weight (W k) (A i j) := by
    intro k
    simp only [hFdef]
    rw [pE_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pE_coord hP i (g k i), Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hPdef, hgdef]
    have := sum_weight_inter (W k) (A i j) (ν i j) x (hνmarg i j)
    have e2 : ∑ N, ν i j N / q * weight (W k) (N ∩ A i j) =
        (∑ N, ν i j N * weight (W k) (N ∩ A i j)) / q := by
      rw [sum_div]; exact sum_congr rfl fun N _ => by ring
    rw [e2, this]; ring
  have hgap : ∀ k ∈ K, CoordGap (F k) (fun _ => c k) := by
    intro k hk i ω a b
    simp only [hFdef]
    rw [← sum_sub_distrib, sum_eq_single i]
    · simp only [Function.update_self]
      have h1 := hg0 k hk i a; have h2 := hg0 k hk i b
      have h3 := hgc k hk i a; have h4 := hgc k hk i b
      rw [abs_le]; constructor <;> linarith
    · intro i' _ hi'
      simp [Function.update_of_ne hi']
    · intro h; exact absurd (mem_univ i) h
  have hrare : ∀ k, CoordRare (F k) (fun _ => (univ : Finset (Fin q × Finset (Finset V)))) :=
    fun k i ω a b ha _ => absurd (mem_univ a) ha
  have hq1 : ∀ i, ∑ a ∈ (univ : Finset (Fin q × Finset (Finset V))), P i a ≤ 1 :=
    fun i => le_of_eq (hP.2 i)
  have htail : ∀ k ∈ K, pProb P (fun ω => t k ≤ F k ω - pE P (F k)) +
      pProb P (fun ω => t k ≤ pE P (F k) - F k ω) ≤
        2 * Real.exp (-(t k ^ 2 / (2 * (p * c k ^ 2 + c k * t k)))) := by
    intro k hk
    have hsum : (∑ _i : Fin p, (1 : ℝ) * c k ^ 2) = p * c k ^ 2 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
    have h1 := pE_upper_tail P hP (F k) (fun _ => c k) (fun _ => 1) _ (c k) (hc k hk)
      (fun _ => ⟨(hc k hk).le, le_rfl⟩) (hgap k hk) (hrare k) hq1 (t k) (ht k hk)
    have h2 := pE_lower_tail P hP (F k) (fun _ => c k) (fun _ => 1) _ (c k) (hc k hk)
      (fun _ => ⟨(hc k hk).le, le_rfl⟩) (hgap k hk) (hrare k) hq1 (t k) (ht k hk)
    rw [hsum] at h1 h2
    linarith
  set bad : (Fin p → Fin q × Finset (Finset V)) → Prop := fun ω =>
    ∃ k ∈ K, t k ≤ F k ω - pE P (F k) ∨ t k ≤ pE P (F k) - F k ω
  have hbad : pProb P bad < 1 := by
    refine lt_of_le_of_lt ((pProb_exists_le hP K _).trans ?_) hfail
    exact sum_le_sum fun k hk => (pProb_or_le hP _ _).trans (htail k hk)
  obtain ⟨ω, hω, hgood⟩ := exists_of_pProb_lt_one hP hbad
  -- the outcome has positive weight in every coordinate
  have hpos : ∀ i, ν i (ω i).1 (ω i).2 ≠ 0 := by
    intro i h
    have : pw P ω = 0 := by
      unfold pw
      exact prod_eq_zero (mem_univ i) (by simp [hPdef, h])
    linarith
  have hsupp : ∀ i, IsMatching (ω i).2 ∧ (ω i).2 ⊆ A i (ω i).1 := fun i =>
    hνsupp i _ _ (hpos i)
  have hpd : ((univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint
      (fun i => (ω i).2 ∩ A i (ω i).1) := by
    intro i _ i' _ hii'
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    have h1 := (mem_inter.mp he).2
    have h2 := (mem_inter.mp he').2
    have := hdisj i i' hii' _ _ e h1 e h2
    rw [disjoint_self_iff_empty] at this
    exact (hne e (hAH _ _ h1)).ne_empty this
  have hweight : ∀ k, weight (W k) (Mω ω) = F k ω := by
    intro k
    simp only [hMdef, hFdef, hgdef, weight]
    rw [sum_biUnion hpd]
  refine ⟨Mω ω, ?_, ?_, fun k hk => ?_⟩
  · intro e he
    simp only [hMdef, mem_biUnion] at he
    obtain ⟨i, _, hi⟩ := he
    exact hAH _ _ (mem_inter.mp hi).2
  · intro e he f hf hef
    simp only [hMdef, mem_biUnion] at he hf
    obtain ⟨i, _, hi⟩ := he
    obtain ⟨i', _, hi'⟩ := hf
    by_cases hii : i = i'
    · subst hii
      exact (hsupp i).1 e (mem_inter.mp hi).1 f (mem_inter.mp hi').1 hef
    · exact hdisj i i' hii _ _ e (mem_inter.mp hi).2 f (mem_inter.mp hi').2
  · rw [hweight, ← hEF k, abs_sub_lt_iff]
    have h1 : ¬ (t k ≤ F k ω - pE P (F k)) := fun h => hgood ⟨k, hk, Or.inl h⟩
    have h2 : ¬ (t k ≤ pE P (F k) - F k ω) := fun h => hgood ⟨k, hk, Or.inr h⟩
    push_neg at h1 h2
    exact ⟨h1, h2⟩

end Pseudorandom

end FlattenedPS15

/- PseudorandomLib.Numerics12 -/
section FlattenedPS16
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Numerical estimates for the proof of Theorem 1.2

Each lemma bounds one of the exponents appearing in the failure probabilities of Steps 1–3
from below by `Δ^ε / 64`.
-/

namespace Pseudorandom

theorem rpow_sq' {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) : (Δ ^ x) ^ 2 = Δ ^ (2 * x) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ.le]; norm_num; ring_nf

/-- Degrees in Step 1. -/
theorem e2_bound {Δ ε δ ξ C P p X : ℝ} (r : ℕ) (hΔ : 0 < Δ) (hξ : ξ = Δ ^ (-(2 * ε)))
    (hξ1 : ξ ≤ 1) (hC : C = Δ ^ (1 - δ)) (hp1 : 1 ≤ p) (hP1 : 1 ≤ P)
    (hPX : P ^ 2 ≤ X ^ (2 * r))
    (h5 : 128 * (r + 1) * X ^ (2 * r) * Δ ^ ε ≤ Δ ^ (δ - 4 * ε)) :
    Δ ^ ε / 64 ≤ ξ ^ 2 * Δ / (2 * C * (r * P ^ 2 / p + ξ * P)) := by
  have hξ0 : 0 < ξ := by rw [hξ]; exact Real.rpow_pos_of_pos hΔ _
  have hC0 : 0 < C := by rw [hC]; exact Real.rpow_pos_of_pos hΔ _
  have hid : ξ ^ 2 * Δ / C = Δ ^ (δ - 4 * ε) := by
    rw [hξ, hC, rpow_sq' hΔ, div_eq_iff (Real.rpow_pos_of_pos hΔ _).ne',
      ← Real.rpow_add_one hΔ.ne', ← Real.rpow_add hΔ]; ring_nf
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hden : r * P ^ 2 / p + ξ * P ≤ (r + 1) * X ^ (2 * r) := by
    have h1 : r * P ^ 2 / p ≤ r * P ^ 2 := div_le_self (by positivity) hp1
    have h2 : ξ * P ≤ P ^ 2 := by nlinarith
    nlinarith
  have hpos : 0 < r * P ^ 2 / p + ξ * P := by positivity
  have hX : 0 < X ^ (2 * r) := lt_of_lt_of_le (by positivity) hPX
  have hεp : 0 < Δ ^ ε := Real.rpow_pos_of_pos hΔ _
  calc Δ ^ ε / 64 ≤ 64 * Δ ^ ε := by linarith
    _ = 128 * (r + 1) * X ^ (2 * r) * Δ ^ ε / (2 * ((r + 1) * X ^ (2 * r))) := by
        field_simp; ring
    _ ≤ Δ ^ (δ - 4 * ε) / (2 * ((r + 1) * X ^ (2 * r))) := by gcongr
    _ ≤ Δ ^ (δ - 4 * ε) / (2 * (r * P ^ 2 / p + ξ * P)) := by
        gcongr
    _ = ξ ^ 2 * Δ / (2 * C * (r * P ^ 2 / p + ξ * P)) := by
        rw [← hid]; field_simp

/-- Weights in Step 1. -/
theorem e1_bound {Δ ε δ ξ η p X : ℝ} (r : ℕ) (hΔ : 0 < Δ) (hξ : ξ = Δ ^ (-(2 * ε)))
    (hξ1 : ξ ≤ 1) (hη : η = Δ ^ (-(1 + δ))) (hp1 : 1 ≤ p)
    (hpX : (p ^ r) ^ 2 ≤ X ^ (2 * r))
    (h5 : 128 * (r + 1) * X ^ (2 * r) * Δ ^ ε ≤ Δ ^ (δ - 4 * ε)) :
    Δ ^ ε / 64 ≤ ξ ^ 2 / (2 * Δ * η * (r * (p ^ r) ^ 2 / p + ξ * p ^ r)) := by
  have hξ0 : 0 < ξ := by rw [hξ]; exact Real.rpow_pos_of_pos hΔ _
  have hη0 : 0 < η := by rw [hη]; exact Real.rpow_pos_of_pos hΔ _
  have hid : ξ ^ 2 / (Δ * η) = Δ ^ (δ - 4 * ε) := by
    rw [hξ, hη, rpow_sq' hΔ, div_eq_iff (by positivity), mul_comm Δ,
      ← Real.rpow_add_one hΔ.ne', ← Real.rpow_add hΔ]; ring_nf
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hpr : 1 ≤ p ^ r := one_le_pow₀ hp1
  have hden : r * (p ^ r) ^ 2 / p + ξ * p ^ r ≤ (r + 1) * X ^ (2 * r) := by
    have h1 : r * (p ^ r) ^ 2 / p ≤ r * (p ^ r) ^ 2 := div_le_self (by positivity) hp1
    have h2 : ξ * p ^ r ≤ (p ^ r) ^ 2 := by nlinarith
    nlinarith
  have hpos : 0 < r * (p ^ r) ^ 2 / p + ξ * p ^ r := by positivity
  have hX : 0 < X ^ (2 * r) := lt_of_lt_of_le (by positivity) hpX
  have hεp : 0 < Δ ^ ε := Real.rpow_pos_of_pos hΔ _
  calc Δ ^ ε / 64 ≤ 64 * Δ ^ ε := by linarith
    _ = 128 * (r + 1) * X ^ (2 * r) * Δ ^ ε / (2 * ((r + 1) * X ^ (2 * r))) := by
        field_simp; ring
    _ ≤ Δ ^ (δ - 4 * ε) / (2 * ((r + 1) * X ^ (2 * r))) := by gcongr
    _ ≤ Δ ^ (δ - 4 * ε) / (2 * (r * (p ^ r) ^ 2 / p + ξ * p ^ r)) := by
        gcongr
    _ = ξ ^ 2 / (2 * Δ * η * (r * (p ^ r) ^ 2 / p + ξ * p ^ r)) := by
        rw [← hid]; field_simp

/-- Degrees in Step 2. -/
theorem e3_bound {Δ ε a ξ m : ℝ} (hΔ : 1 ≤ Δ) (hξ : ξ = Δ ^ (-(2 * ε)))
    (hξ1 : ξ ≤ 1 / 2) (hm : Δ ^ a / 2 ≤ m) (ha : 5 * ε ≤ a) :
    Δ ^ ε / 64 ≤ (ξ * m) ^ 2 / (2 * (1 * ((1 + ξ) * m) + 1 * (ξ * m))) := by
  have hΔ0 : 0 < Δ := by linarith
  have hξ0 : 0 < ξ := by rw [hξ]; exact Real.rpow_pos_of_pos hΔ0 _
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have heq : (ξ * m) ^ 2 / (2 * (1 * ((1 + ξ) * m) + 1 * (ξ * m))) =
      ξ ^ 2 * m / (2 * (1 + 2 * ξ)) := by
    field_simp; ring
  rw [heq]
  have hid : ξ ^ 2 * Δ ^ a = Δ ^ (a - 4 * ε) := by
    rw [hξ, rpow_sq' hΔ0, ← Real.rpow_add hΔ0]; ring_nf
  have hpow : Δ ^ ε ≤ Δ ^ (a - 4 * ε) := Real.rpow_le_rpow_of_exponent_le hΔ (by linarith)
  have h1 : ξ ^ 2 * (Δ ^ a / 2) ≤ ξ ^ 2 * m := by gcongr
  rw [le_div_iff₀ (by positivity)]
  have h2 : 2 * (1 + 2 * ξ) ≤ 4 := by linarith
  have : 0 ≤ ξ ^ 2 * m := by positivity
  nlinarith

/-- Codegrees in Step 2. -/
theorem e4_bound {Δ ε c t : ℝ} (hΔ : 0 < Δ) (ht : t = Δ ^ ε / 2) (hc0 : 0 ≤ c) (hct : c ≤ t) :
    Δ ^ ε / 64 ≤ t ^ 2 / (2 * (1 * c + 1 * t)) := by
  have ht0 : 0 < t := by rw [ht]; have := Real.rpow_pos_of_pos hΔ ε; positivity
  rw [le_div_iff₀ (by positivity)]
  have : Δ ^ ε = 2 * t := by rw [ht]; ring
  rw [this]
  nlinarith

/-- Weights in Step 2. -/
theorem e5_bound {Δ ε ξ η β γ q pr : ℝ} (hΔ : 0 < Δ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1 / 2)
    (hη : 0 < η) (hq : 0 < q) (hpr : 0 < pr) (hβ : β = (1 + ξ) / pr) (hγ : γ = 1 / (2 * q * pr))
    (hηqp : η * (q * pr) ≤ 4 * Δ ^ (-ε)) :
    Δ ^ ε / 64 ≤ γ ^ 2 / (2 * η * (β / q + γ)) := by
  have hu : β / q + γ ≤ 2 / (q * pr) := by
    have : β / q + γ = (3 + 2 * ξ) / (2 * (q * pr)) := by rw [hβ, hγ]; field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hq hpr]
  have hu0 : 0 < β / q + γ := by rw [hβ, hγ]; positivity
  have hneg : Δ ^ (-ε) = 1 / Δ ^ ε := by rw [Real.rpow_neg hΔ.le, one_div]
  have hεp : 0 < Δ ^ ε := Real.rpow_pos_of_pos hΔ _
  rw [hneg] at hηqp
  have hkey : η * (q * pr) * Δ ^ ε ≤ 4 := by
    calc η * (q * pr) * Δ ^ ε ≤ 4 * (1 / Δ ^ ε) * Δ ^ ε :=
          mul_le_mul_of_nonneg_right hηqp hεp.le
      _ = 4 := by field_simp
  rw [le_div_iff₀ (by positivity)]
  calc Δ ^ ε / 64 * (2 * η * (β / q + γ)) ≤ Δ ^ ε / 64 * (2 * η * (2 / (q * pr))) := by
        gcongr
    _ = (η * (q * pr) * Δ ^ ε) / (16 * (q * pr) ^ 2) := by field_simp; ring
    _ ≤ 4 / (16 * (q * pr) ^ 2) := by gcongr
    _ = γ ^ 2 := by rw [hγ]; field_simp; ring

/-- Concentration in Step 3. -/
theorem e6_bound {Δ ε a b ξ β γ q p P ω Y : ℝ} (r : ℕ) (hΔ : 1 ≤ Δ) (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ 1 / 2) (hε : 0 ≤ ε) (ha : 0 ≤ a) (hq : 0 < q) (hp : Δ ^ b ≤ p) (hP : 0 < P) (hY : Y = Δ ^ (1 - a))
    (hqP : Y ≤ q * P) (hpr : p ^ r = p * P) (hβ : β = (1 + ξ) / p ^ r)
    (hγ : γ = 1 / (2 * q * p ^ r)) (hb : b = 2 * a + 3 * ε) (hω : 0 < ω) :
    Δ ^ ε / 64 ≤ (Δ ^ (-ε) * ω / (2 * Δ)) ^ 2 /
      (2 * (p * ((β / q + γ) * ω) ^ 2 + (β / q + γ) * ω * (Δ ^ (-ε) * ω / (2 * Δ)))) := by
  have hΔ0 : 0 < Δ := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le (Real.rpow_pos_of_pos hΔ0 _) hp
  have hY0 : 0 < Y := by rw [hY]; exact Real.rpow_pos_of_pos hΔ0 _
  set s := Δ ^ (-ε) / (2 * Δ) with hs
  have hs0 : 0 < s := by positivity
  set u := β / q + γ with hudef
  have hu0 : 0 < u := by rw [hudef, hβ, hγ]; positivity
  have hpr0 : 0 < p ^ r := by positivity
  have hu : u ≤ 2 / (q * (p * P)) := by
    have : u = (3 + 2 * ξ) / (2 * (q * (p * P))) := by
      rw [hudef, hβ, hγ, hpr]; field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < q * (p * P) := by positivity
    nlinarith
  -- reduce to `ω`-free statement
  have hred : (Δ ^ (-ε) * ω / (2 * Δ)) ^ 2 /
      (2 * (p * (u * ω) ^ 2 + u * ω * (Δ ^ (-ε) * ω / (2 * Δ)))) =
      s ^ 2 / (2 * (p * u ^ 2 + u * s)) := by
    have hsω : Δ ^ (-ε) * ω / (2 * Δ) = s * ω := by rw [hs]; ring
    rw [hsω, show (s * ω) ^ 2 = s ^ 2 * ω ^ 2 by ring,
      show 2 * (p * (u * ω) ^ 2 + u * ω * (s * ω)) = 2 * (p * u ^ 2 + u * s) * ω ^ 2 by ring,
      mul_div_mul_right _ _ (by positivity)]
  rw [hred]
  -- the key powers
  have hsY_eq : s * Y = Δ ^ (-ε - a) / 2 := by
    have e : Δ ^ (-ε) * Δ ^ (1 - a) = Δ ^ (-ε - a) * Δ := by
      rw [← Real.rpow_add hΔ0, ← Real.rpow_add_one hΔ0.ne']; ring_nf
    rw [hs, hY, div_mul_eq_mul_div, e]
    field_simp
  have hsY : s * Y ≤ 1 / 2 := by
    rw [hsY_eq]
    have : Δ ^ (-ε - a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΔ (by linarith)
    linarith
  have hB : s ^ 2 * (Y ^ 2 * Δ ^ b) = Δ ^ ε / 4 := by
    have : s ^ 2 * (Y ^ 2 * Δ ^ b) = (s * Y) ^ 2 * Δ ^ b := by ring
    rw [this, hsY_eq, div_pow, rpow_sq' hΔ0, div_mul_eq_mul_div, ← Real.rpow_add hΔ0, hb]
    ring_nf
  set w := u * (q * (p * P)) with hw
  have hw2 : w ≤ 2 := by
    rw [hw]; rwa [le_div_iff₀ (by positivity)] at hu
  have hw0 : 0 ≤ w := by positivity
  have hZ : Y ^ 2 * Δ ^ b ≤ (q * P) ^ 2 * p := by
    have h1 : Y ^ 2 ≤ (q * P) ^ 2 := by gcongr
    have : 0 ≤ Δ ^ b := (Real.rpow_pos_of_pos hΔ0 _).le
    calc Y ^ 2 * Δ ^ b ≤ (q * P) ^ 2 * Δ ^ b := by gcongr
      _ ≤ (q * P) ^ 2 * p := by gcongr
  have hA : (p * u ^ 2 + u * s) * (Y ^ 2 * Δ ^ b) ≤ 5 := by
    have h1 : p * u ^ 2 * (Y ^ 2 * Δ ^ b) ≤ w ^ 2 := by
      calc p * u ^ 2 * (Y ^ 2 * Δ ^ b) ≤ p * u ^ 2 * ((q * P) ^ 2 * p) := by gcongr
        _ = w ^ 2 := by rw [hw]; ring
    have h2 : u * s * (Y ^ 2 * Δ ^ b) ≤ w * (s * Y) := by
      have : Y * Δ ^ b ≤ (q * P) * p := by
        have : 0 ≤ Δ ^ b := (Real.rpow_pos_of_pos hΔ0 _).le
        calc Y * Δ ^ b ≤ (q * P) * Δ ^ b := by gcongr
          _ ≤ (q * P) * p := by gcongr
      calc u * s * (Y ^ 2 * Δ ^ b) = u * s * Y * (Y * Δ ^ b) := by ring
        _ ≤ u * s * Y * ((q * P) * p) := by gcongr
        _ = w * (s * Y) := by rw [hw]; ring
    have h3 : w * (s * Y) ≤ 2 * (1 / 2) := by
      apply mul_le_mul hw2 hsY (by positivity) (by norm_num)
    have hw4 : w ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hw0 hw2 2
    have : (p * u ^ 2 + u * s) * (Y ^ 2 * Δ ^ b) =
        p * u ^ 2 * (Y ^ 2 * Δ ^ b) + u * s * (Y ^ 2 * Δ ^ b) := by ring
    linarith
  have hZ0 : 0 < Y ^ 2 * Δ ^ b := by
    have := Real.rpow_pos_of_pos hΔ0 b; positivity
  have hεp : 0 < Δ ^ ε := Real.rpow_pos_of_pos hΔ0 _
  have hden0 : 0 < 2 * (p * u ^ 2 + u * s) := by positivity
  rw [le_div_iff₀ hden0]
  refine le_of_mul_le_mul_right ?_ hZ0
  rw [hB]
  have := mul_le_mul_of_nonneg_left hA (show 0 ≤ Δ ^ ε / 32 by positivity)
  calc Δ ^ ε / 64 * (2 * (p * u ^ 2 + u * s)) * (Y ^ 2 * Δ ^ b) =
        Δ ^ ε / 32 * ((p * u ^ 2 + u * s) * (Y ^ 2 * Δ ^ b)) := by ring
    _ ≤ Δ ^ ε / 32 * 5 := this
    _ ≤ Δ ^ ε / 4 := by linarith

end Pseudorandom

end FlattenedPS16

/- PseudorandomLib.Assembly12 -/
section FlattenedPS17
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Assembling the proof of Theorem 1.2

`core_1_2` carries out Steps 1–3 for a fixed (large) `Δ` satisfying the numerical conditions
collected in `Facts12`. The nibble theorem enters as the hypothesis `hnib`.
-/

namespace Pseudorandom

open Finset

/-- The numerical conditions on `Δ`. -/
structure Facts12 (r : ℕ) (δ ε a b ρ κ σ D₀ D : ℝ) : Prop where
  h1 : 2 ≤ D
  h2 : (2 * D ^ b) ^ (r - 1) ≤ D ^ (1 - a)
  h3 : 2 * (2 * D ^ b) ^ (r - 1) * D ^ (a - δ) ≤ D ^ ε
  h4 : D ^ (-(2 * ε)) ≤ 1 / 2
  h5 : 128 * (r + 1) * (2 * D ^ b) ^ (2 * r) * D ^ ε ≤ D ^ (δ - 4 * ε)
  h6 : 64 * r ^ 2 * D ^ 2 * Real.exp (2 * D ^ (ε ^ 2) - D ^ ε / 64) < 1
  h7 : D₀ ≤ D ^ a / 2
  h8 : D ^ ε ≤ (D ^ a / 2) ^ κ
  h9 : D ^ (ε ^ 2) ≤ (D ^ a / 2) ^ σ
  h10 : (D ^ a / 2) ^ (-ρ) + 4 * D ^ (-(2 * ε)) ≤ D ^ (-ε) / 2
  h11 : 1 ≤ D ^ a / 2

theorem num_aux1 {r Δ e : ℝ} (hr : 2 ≤ r) (hΔ : 1 ≤ Δ) (he : 1 ≤ e) :
    (r * e + 2 * e) * (2 * Δ) ≤ 64 * r ^ 2 * Δ ^ 2 * (e * e) := by
  have h1 : r * e + 2 * e ≤ 2 * r * e := by nlinarith
  have h2 : e ≤ e * e := by nlinarith
  have h3 : Δ ≤ Δ ^ 2 := by nlinarith
  have h4 : r ≤ r ^ 2 := by nlinarith
  calc (r * e + 2 * e) * (2 * Δ) ≤ 2 * r * e * (2 * Δ) := by gcongr
    _ = 4 * (r * (e * Δ)) := by ring
    _ ≤ 64 * (r ^ 2 * ((e * e) * Δ ^ 2)) := by
        have : r * (e * Δ) ≤ r ^ 2 * ((e * e) * Δ ^ 2) :=
          mul_le_mul h4 (mul_le_mul h2 h3 (by linarith) (by nlinarith)) (by nlinarith)
            (by nlinarith)
        have : 0 ≤ r * (e * Δ) := mul_nonneg (by linarith) (by nlinarith)
        linarith
    _ = 64 * r ^ 2 * Δ ^ 2 * (e * e) := by ring

theorem num_aux2 {r Δ e : ℝ} (hr : 2 ≤ r) (hΔ : 1 ≤ Δ) (he : 1 ≤ e) :
    r * e * (2 * Δ) * (2 * Δ) + (r * e) ^ 2 * (2 * Δ) * (2 * Δ) + e * (2 * Δ) * (2 * Δ) ≤
      64 * r ^ 2 * Δ ^ 2 * (e * e) := by
  have h2 : e ≤ e * e := by nlinarith
  have h4 : r ≤ r ^ 2 := by nlinarith
  have h5 : r * e ≤ r ^ 2 * (e * e) := mul_le_mul h4 h2 (by linarith) (by nlinarith)
  have h6 : e ≤ r ^ 2 * (e * e) := by nlinarith
  have hΔ2 : 0 ≤ Δ ^ 2 := by positivity
  have : r * e * (2 * Δ) * (2 * Δ) + (r * e) ^ 2 * (2 * Δ) * (2 * Δ) + e * (2 * Δ) * (2 * Δ) =
      4 * Δ ^ 2 * (r * e + r ^ 2 * (e * e) + e) := by ring
  rw [this]
  have : r * e + r ^ 2 * (e * e) + e ≤ 3 * (r ^ 2 * (e * e)) := by linarith
  nlinarith

theorem num_aux3 {r Δ e : ℝ} (hr : 2 ≤ r) (hΔ : 1 ≤ Δ) (he : 1 ≤ e) :
    2 * e ≤ 64 * r ^ 2 * Δ ^ 2 * (e * e) := by
  have h2 : e ≤ e * e := by nlinarith
  have h1 : 1 ≤ r ^ 2 * Δ ^ 2 := by
    have hr1 : 1 ≤ r ^ 2 := by nlinarith
    have hD1 : 1 ≤ Δ ^ 2 := by nlinarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ r ^ 2 * Δ ^ 2 := mul_le_mul hr1 hD1 zero_le_one (by linarith)
  have h3 : e * e ≤ r ^ 2 * Δ ^ 2 * (e * e) := le_mul_of_one_le_left (by nlinarith) h1
  calc 2 * e ≤ 64 * (e * e) := by linarith
    _ ≤ 64 * (r ^ 2 * Δ ^ 2 * (e * e)) := by linarith
    _ = 64 * r ^ 2 * Δ ^ 2 * (e * e) := by ring

/-- The final comparison of expectations. -/
theorem final_estimate {ω wM S P Δ ξ ν Dt q x₀ e : ℝ} (hω : 0 < ω) (hΔ : 0 < Δ) (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ 1 / 2) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hP : 0 < P) (hq : 0 < q) (hDt : 0 < Dt)
    (hDtq : q * Dt = (1 + 2 * ξ) * Δ / P) (hx₀ : x₀ = (1 - ν) / Dt)
    (hS : |S - ω / P| ≤ ξ * (ω / P)) (hM : |wM - x₀ / q * S| < e * ω / (2 * Δ))
    (hsmall : ν + 4 * ξ ≤ e / 2) :
    |wM - ω / Δ| ≤ e * (ω / Δ) := by
  have hE : x₀ / q * S = (1 - ν) * (S * P) / ((1 + 2 * ξ) * Δ) := by
    have : Dt = (1 + 2 * ξ) * Δ / P / q := by rw [← hDtq]; field_simp
    rw [hx₀, this]; field_simp
  rw [abs_le] at hS
  have hZ1 : (1 - ξ) * ω ≤ S * P := by
    have := mul_le_mul_of_nonneg_right hS.1 hP.le
    have e1 : (ω / P - ξ * (ω / P)) * P = (1 - ξ) * ω := by field_simp
    nlinarith [this]
  have hZ2 : S * P ≤ (1 + ξ) * ω := by
    have := mul_le_mul_of_nonneg_right hS.2 hP.le
    have e1 : (ω / P + ξ * (ω / P)) * P = (1 + ξ) * ω := by field_simp
    nlinarith [this]
  have hden : 0 < (1 + 2 * ξ) * Δ := by positivity
  have hup : x₀ / q * S ≤ ω / Δ := by
    rw [hE, div_le_div_iff₀ hden hΔ]
    have h1 : (1 - ν) * (S * P) ≤ 1 * ((1 + ξ) * ω) := by
      apply mul_le_mul (by linarith) hZ2 _ zero_le_one
      nlinarith
    nlinarith
  have hlo : (1 - ν - 3 * ξ) * (ω / Δ) ≤ x₀ / q * S := by
    rw [hE, mul_div_assoc', div_le_div_iff₀ hΔ hden]
    have h1 : (1 - ν) * ((1 - ξ) * ω) ≤ (1 - ν) * (S * P) :=
      mul_le_mul_of_nonneg_left hZ1 (by linarith)
    have h2 : (1 - ν - 3 * ξ) * (1 + 2 * ξ) ≤ (1 - ν) * (1 - ξ) := by nlinarith
    have hωΔ : 0 < ω * Δ := by positivity
    nlinarith
  rw [abs_lt] at hM
  rw [abs_le]
  have hωΔ : 0 < ω / Δ := by positivity
  have hsplit : e * ω / (2 * Δ) = e / 2 * (ω / Δ) := by ring
  rw [hsplit] at hM
  constructor
  · nlinarith
  · nlinarith

set_option maxHeartbeats 4000000 in
/-- Steps 1–3 of the proof of Theorem 1.2 for a fixed `Δ`. -/
theorem core_1_2 (r : ℕ) (hr : 2 ≤ r) (δ ε a b ρ κ σ D₀ : ℝ) (hε : 0 < ε) (ha0 : 0 < a)
    (hb : b = 2 * a + 3 * ε) (hb1 : b ≤ 1) (ha5 : 5 * ε ≤ a)
    (hδa : a + 4 * ε ≤ δ) (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ)
    (hnib : ∀ D : ℝ, D₀ ≤ D → ∀ (V : Type) [Fintype V] [DecidableEq V]
      (H : Finset (Finset V)), IsUniform H r → (∀ v, (degree H v : ℝ) ≤ D) →
      (∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ D ^ κ) → (H.card : ℝ) ≤ Real.exp (D ^ σ) →
      ∃ μ : Finset (Finset V) → ℝ, (∀ M, 0 ≤ μ M) ∧ ∑ M, μ M = 1 ∧
        (∀ M, μ M ≠ 0 → IsMatching M ∧ M ⊆ H) ∧
        ∀ e ∈ H, (1 - D ^ (-ρ)) / D ≤ ∑ M, μ M * (if e ∈ M then 1 else 0))
    (Δ : ℝ) (F : Facts12 r δ ε a b ρ κ σ D₀ Δ)
    (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)) (huni : IsUniform H r)
    (hdeg : ∀ v, (degree H v : ℝ) ≤ Δ)
    (hcod : ∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ Δ ^ (1 - δ))
    (hcard : (H.card : ℝ) ≤ Real.exp (Δ ^ (ε ^ 2)))
    (ι : Type) [Fintype ι] (W : ι → Finset V → ℝ) (hW0 : ∀ k, ∀ e ∈ H, 0 ≤ W k e)
    (hι : (Fintype.card ι : ℝ) ≤ Real.exp (Δ ^ (ε ^ 2))) :
    ∃ M ⊆ H, IsMatching M ∧
      ∀ k, (∀ e ∈ H, W k e * Δ ^ (1 + δ) ≤ weight (W k) H) →
        |weight (W k) M - weight (W k) H / Δ| ≤ Δ ^ (-ε) * (weight (W k) H / Δ) := by
  classical
  have hD2 := F.h1
  have hD0 : 0 < Δ := by linarith
  have hD1 : 1 ≤ Δ := by linarith
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set ξ : ℝ := Δ ^ (-(2 * ε)) with hξ
  have hξ0 : 0 < ξ := Real.rpow_pos_of_pos hD0 _
  have hξ1 : ξ ≤ 1 / 2 := F.h4
  set C : ℝ := Δ ^ (1 - δ) with hC
  have hC0 : 0 < C := Real.rpow_pos_of_pos hD0 _
  set η : ℝ := Δ ^ (-(1 + δ)) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hD0 _
  set Xb : ℝ := 2 * Δ ^ b with hXb
  have hDb1 : 1 ≤ Δ ^ b := Real.one_le_rpow hD1 (by linarith)
  have hDbD : Δ ^ b ≤ Δ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hD1 hb1
  have hXb1 : 1 ≤ Xb := by rw [hXb]; linarith
  -- the number of parts
  set p : ℕ := ⌈Δ ^ b⌉₊ with hpdef
  have hp_ge : Δ ^ b ≤ p := Nat.le_ceil _
  have hp_le : (p : ℝ) ≤ Xb := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Δ ^ b by linarith)
    rw [hXb]; linarith
  have hp1 : (1 : ℝ) ≤ p := hDb1.trans hp_ge
  have hp0 : 0 < p := by exact_mod_cast (lt_of_lt_of_le one_pos hp1)
  have hpD : (p : ℝ) ≤ 2 * Δ := by rw [hXb] at hp_le; linarith
  set P : ℝ := (p : ℝ) ^ (r - 1) with hPdef
  have hP1 : 1 ≤ P := one_le_pow₀ hp1
  have hPX : P ≤ Xb ^ (r - 1) := pow_le_pow_left₀ (by linarith) hp_le _
  set Y : ℝ := Δ ^ (1 - a) with hY
  have hPY : P ≤ Y := hPX.trans F.h2
  have hY1 : 1 ≤ Y := hP1.trans hPY
  have hpr : (p : ℝ) ^ r = p * P := by
    rw [hPdef, ← pow_succ']; congr 1; omega
  -- the number of edge classes
  set q : ℕ := ⌈Y / P⌉₊ with hqdef
  have hq_ge : Y / P ≤ q := Nat.le_ceil _
  have hq0 : 0 < q := Nat.ceil_pos.mpr (by positivity)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqP_ge : Y ≤ q * P := by rwa [div_le_iff₀ (by linarith)] at hq_ge
  have hqP_le : q * P ≤ 2 * Y := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Y / P by positivity)
    rw [← hqdef] at this
    have h2 : (q : ℝ) * P < (Y / P + 1) * P := mul_lt_mul_of_pos_right this (by linarith)
    rw [add_mul, div_mul_cancel₀ _ (by linarith), one_mul] at h2
    linarith
  have hYD : Y ≤ Δ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hD1 (show 1 - a ≤ 1 by linarith)
  have hq_le : (q : ℝ) ≤ 2 * Δ := by
    have : (q : ℝ) ≤ q * P := le_mul_of_one_le_right hqR.le hP1
    linarith
  -- the hypergraph
  have hne : ∀ e ∈ H, e.Nonempty := fun e he => by rw [← card_pos, huni e he]; omega
  set U := H.biUnion id with hU
  set X₀ : ℝ := Δ ^ (ε ^ 2) with hX₀
  set Y₀ : ℝ := Δ ^ ε / 64 with hY₀
  have heX : 1 ≤ Real.exp X₀ := Real.one_le_exp (Real.rpow_pos_of_pos hD0 _).le
  have hUcard : (U.card : ℝ) ≤ r * Real.exp X₀ := by
    have h1 : U.card ≤ ∑ e ∈ H, (id e).card := card_biUnion_le
    have h2 : ∑ e ∈ H, (id e).card = H.card * r := sum_const_nat (fun e he => huni e he)
    have h3 : (U.card : ℝ) ≤ H.card * r := by exact_mod_cast h2 ▸ h1
    have : (0 : ℝ) ≤ r := by positivity
    calc (U.card : ℝ) ≤ H.card * r := h3
      _ ≤ Real.exp X₀ * r := mul_le_mul_of_nonneg_right hcard this
      _ = r * Real.exp X₀ := mul_comm _ _
  -- the relevant weight functions
  set K : Finset ι := univ.filter (fun k => (∀ e ∈ H, W k e * Δ ^ (1 + δ) ≤ weight (W k) H) ∧
    0 < weight (W k) H) with hK
  have hKcard : (K.card : ℝ) ≤ Real.exp X₀ :=
    le_trans (by exact_mod_cast card_le_univ K) hι
  have hWpos : ∀ k ∈ K, 0 < weight (W k) H := fun k hk => (mem_filter.mp hk).2.2
  have hWmax : ∀ k ∈ K, ∀ e ∈ H, W k e ≤ η * weight (W k) H := by
    intro k hk e he
    have h := (mem_filter.mp hk).2.1 e he
    have hpos : 0 < Δ ^ (1 + δ) := Real.rpow_pos_of_pos hD0 _
    rw [hη, Real.rpow_neg hD0.le, ← div_eq_inv_mul, le_div_iff₀ hpos]
    exact h
  have hunion : 64 * r ^ 2 * Δ ^ 2 * (Real.exp X₀ * Real.exp X₀) * Real.exp (-Y₀) < 1 := by
    have := F.h6
    rw [show 2 * Δ ^ (ε ^ 2) - Δ ^ ε / 64 = X₀ + X₀ + -Y₀ by rw [hX₀, hY₀]; ring,
      Real.exp_add, Real.exp_add] at this
    linarith
  have hexpY : ∀ E : ℝ, Y₀ ≤ E → Real.exp (-E) ≤ Real.exp (-Y₀) := fun E h =>
    Real.exp_le_exp.mpr (by linarith)
  have hY₀pos : 0 < Real.exp (-Y₀) := Real.exp_pos _
  -- Step 1: the vertex partition
  have hXb2 : P ^ 2 ≤ Xb ^ (2 * r) := by
    calc P ^ 2 ≤ (Xb ^ (r - 1)) ^ 2 := pow_le_pow_left₀ (by linarith) hPX 2
      _ = Xb ^ (2 * (r - 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ Xb ^ (2 * r) := pow_le_pow_right₀ hXb1 (by omega)
  have hXbr : ((p : ℝ) ^ r) ^ 2 ≤ Xb ^ (2 * r) := by
    calc ((p : ℝ) ^ r) ^ 2 ≤ (Xb ^ r) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hp_le r) 2
      _ = Xb ^ (2 * r) := by rw [← pow_mul, mul_comm]
  have hE2 := e2_bound r hD0 hξ (by linarith) hC hp1 hP1 hXb2 F.h5
  have hE1 := e1_bound r hD0 hξ (by linarith) hη hp1 hXbr F.h5
  obtain ⟨τ, hτdeg, hτw⟩ := vertex_partition hp0 H r (by omega) huni Δ C η ξ hD0 hC0 hη0 hξ0
    hdeg hcod W K (fun k _ => hW0 k) hWpos hWmax (by
      refine lt_of_le_of_lt ?_ hunion
      have e1 := hexpY _ hE2
      have e2 := hexpY _ hE1
      have hU0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
      have hK0 : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
      have hp0' : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      calc (U.card * p : ℝ) * Real.exp (-(ξ ^ 2 * Δ / (2 * C * (r * P ^ 2 / p + ξ * P)))) +
            (2 * K.card * p : ℝ) * Real.exp (-(ξ ^ 2 / (2 * Δ * η *
              (r * ((p : ℝ) ^ r) ^ 2 / p + ξ * (p : ℝ) ^ r))))
          ≤ (U.card * p : ℝ) * Real.exp (-Y₀) + (2 * K.card * p : ℝ) * Real.exp (-Y₀) := by
            gcongr
        _ = (U.card + 2 * K.card) * p * Real.exp (-Y₀) := by ring
        _ ≤ (r * Real.exp X₀ + 2 * Real.exp X₀) * (2 * Δ) * Real.exp (-Y₀) := by gcongr
        _ ≤ 64 * r ^ 2 * Δ ^ 2 * (Real.exp X₀ * Real.exp X₀) * Real.exp (-Y₀) :=
            mul_le_mul_of_nonneg_right (num_aux1 hrR hD1 heX) hY₀pos.le)
  -- Step 2: the edge partition
  set A : Fin p → Finset (Finset V) := part H τ with hAdef
  set m : ℝ := Δ / (q * P) with hmdef
  have hqP0 : 0 < (q : ℝ) * P := by positivity
  have hm_ge : Δ ^ a / 2 ≤ m := by
    have hDY : Δ / Y = Δ ^ a := by
      rw [hY, div_eq_iff (Real.rpow_pos_of_pos hD0 _).ne', ← Real.rpow_add hD0]
      simp
    rw [hmdef, ← hDY, div_div]
    exact div_le_div_of_nonneg_left hD0.le (by positivity) (by linarith)
  set D₁ : ℝ := (1 + ξ) * Δ / P with hD₁
  set t₃ : ℝ := ξ * Δ / (q * P) with ht₃
  set t₄ : ℝ := Δ ^ ε / 2 with ht₄
  set β : ℝ := (1 + ξ) / (p : ℝ) ^ r with hβ
  set γ : ℝ := 1 / (2 * q * (p : ℝ) ^ r) with hγ
  have ht₃0 : 0 < t₃ := by positivity
  have ht₄0 : 0 < t₄ := by have := Real.rpow_pos_of_pos hD0 ε; positivity
  have hβ0 : 0 ≤ β := by positivity
  have hγ0 : 0 < γ := by positivity
  have hD₁q : D₁ / q = (1 + ξ) * m := by
    rw [hD₁, hmdef]; field_simp
  have ht₃m : t₃ = ξ * m := by rw [ht₃, hmdef]; ring
  have hWA : ∀ k ∈ K, ∀ i, weight (W k) (A i) ≤ β * weight (W k) H := by
    intro k hk i
    have h := hτw k hk i
    rw [abs_le] at h
    have : β * weight (W k) H = weight (W k) H / (p : ℝ) ^ r +
        ξ * (weight (W k) H / (p : ℝ) ^ r) := by rw [hβ]; ring
    rw [this]; linarith [h.2]
  have hCq : C / q ≤ t₄ := by
    have h1 : C / q ≤ C * P / Y := by
      rw [div_le_div_iff₀ hqR (by linarith)]
      nlinarith
    have h2 : C * P / Y = P * Δ ^ (a - δ) := by
      rw [hC, hY, mul_comm, mul_div_assoc, ← Real.rpow_sub hD0]; ring_nf
    have h3 : P * Δ ^ (a - δ) ≤ Xb ^ (r - 1) * Δ ^ (a - δ) :=
      mul_le_mul_of_nonneg_right hPX (Real.rpow_pos_of_pos hD0 _).le
    have h4 := F.h3
    rw [ht₄]
    rw [← hXb] at h4
    linarith
  have hCq0 : 0 ≤ C / q := by positivity
  have hE3 : Y₀ ≤ t₃ ^ 2 / (2 * (1 * D₁ / q + 1 * t₃)) := by
    have := e3_bound hD1 hξ hξ1 hm_ge ha5
    rw [mul_div_assoc, hD₁q, ht₃m]; exact this
  have hE4 : Y₀ ≤ t₄ ^ 2 / (2 * (1 * C / q + 1 * t₄)) := by
    have := e4_bound hD0 ht₄ hCq0 hCq
    rw [mul_div_assoc]; exact this
  have hηqp : η * (q * (p : ℝ) ^ r) ≤ 4 * Δ ^ (-ε) := by
    have h1 : η * (q * (p : ℝ) ^ r) = η * ((q * P) * p) := by rw [hpr]; ring
    have h2 : η * ((q * P) * p) ≤ η * ((2 * Y) * Xb) := by
      gcongr
    have h3 : η * ((2 * Y) * Xb) = 4 * Δ ^ (-(1 + δ) + (1 - a) + b) := by
      rw [hη, hY, hXb, Real.rpow_add hD0, Real.rpow_add hD0]; ring
    have h4 : Δ ^ (-(1 + δ) + (1 - a) + b) ≤ Δ ^ (-ε) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by rw [hb]; linarith)
    linarith
  have hE5 : Y₀ ≤ γ ^ 2 / (2 * η * (β / q + γ)) :=
    e5_bound hD0 hξ0.le hξ1 hη0 hqR (by positivity) hβ hγ hηqp
  obtain ⟨f, hfdeg, hfcod, hfw⟩ := edge_partition hq0 H A (fun i => part_subset H τ i) D₁ C
    t₃ t₄ ht₃0 ht₄0 (fun i x => hτdeg x i)
    (fun i x y hxy => le_trans (by exact_mod_cast codegree_mono (part_subset H τ i) x y)
      (hcod x y hxy))
    W K η β γ hη0 hβ0 hγ0 (fun k _ => hW0 k) hWpos hWmax hWA (by
      refine lt_of_le_of_lt ?_ hunion
      have e3 := hexpY _ hE3
      have e4 := hexpY _ hE4
      have e5 := hexpY _ hE5
      have hU0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
      have hK0 : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
      have hp0' : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      calc (U.card * p * q : ℝ) * Real.exp (-(t₃ ^ 2 / (2 * (1 * D₁ / q + 1 * t₃)))) +
            (U.card ^ 2 * p * q : ℝ) * Real.exp (-(t₄ ^ 2 / (2 * (1 * C / q + 1 * t₄)))) +
            (K.card * p * q : ℝ) * Real.exp (-(γ ^ 2 / (2 * η * (β / q + γ))))
          ≤ (U.card * p * q : ℝ) * Real.exp (-Y₀) + (U.card ^ 2 * p * q : ℝ) * Real.exp (-Y₀) +
            (K.card * p * q : ℝ) * Real.exp (-Y₀) := by gcongr
        _ = (U.card * p * q + U.card ^ 2 * p * q + K.card * p * q : ℝ) * Real.exp (-Y₀) := by
            ring
        _ ≤ (r * Real.exp X₀ * (2 * Δ) * (2 * Δ) + (r * Real.exp X₀) ^ 2 * (2 * Δ) * (2 * Δ) +
            Real.exp X₀ * (2 * Δ) * (2 * Δ)) * Real.exp (-Y₀) := by gcongr
        _ ≤ 64 * r ^ 2 * Δ ^ 2 * (Real.exp X₀ * Real.exp X₀) * Real.exp (-Y₀) :=
            mul_le_mul_of_nonneg_right (num_aux2 hrR hD1 heX) hY₀pos.le)
  -- Step 3: random matchings of the classes
  set B : Fin p → Fin q → Finset (Finset V) := fun i j => cls A f i j with hBdef
  have hBH : ∀ i j, B i j ⊆ H := fun i j => (cls_subset A f i j).trans (part_subset H τ i)
  set Dt : ℝ := D₁ / q + t₃ with hDt
  have hm0 : 0 < m := lt_of_lt_of_le (by have := F.h11; linarith) hm_ge
  have hDt_eq : Dt = (1 + 2 * ξ) * m := by rw [hDt, hD₁q, ht₃m]; ring
  have hDt_ge : Δ ^ a / 2 ≤ Dt := by
    rw [hDt_eq]; nlinarith
  have hDt1 : 1 ≤ Dt := F.h11.trans hDt_ge
  have hDt0 : 0 < Dt := by linarith
  set νr : ℝ := Dt ^ (-ρ) with hνr
  have hνr0 : 0 ≤ νr := (Real.rpow_pos_of_pos hDt0 _).le
  have hνr_le : νr ≤ (Δ ^ a / 2) ^ (-ρ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith [F.h11]) hDt_ge (by linarith)
  have hνr1 : νr ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hDt1 (by linarith)
  set x₀ : ℝ := (1 - νr) / Dt with hx₀
  have hx₀0 : 0 ≤ x₀ := div_nonneg (by linarith) hDt0.le
  have hdist : ∀ i j, ∃ ν : Finset (Finset V) → ℝ, (∀ N, 0 ≤ ν N) ∧ ∑ N, ν N = 1 ∧
      (∀ N, ν N ≠ 0 → IsMatching N ∧ N ⊆ B i j) ∧ ∀ e ∈ B i j, marg ν e = x₀ := by
    intro i j
    have hcodB : ∀ u w, u ≠ w → (codegree (B i j) u w : ℝ) ≤ Dt ^ κ := by
      intro u w huw
      have h1 := hfcod i j u w huw
      have h2 : Δ ^ ε ≤ Dt ^ κ :=
        F.h8.trans (Real.rpow_le_rpow (by linarith [F.h11]) hDt_ge hκ)
      have : C / q + t₄ ≤ Δ ^ ε := by rw [ht₄] at hCq ⊢; linarith
      linarith
    have hcardB : ((B i j).card : ℝ) ≤ Real.exp (Dt ^ σ) := by
      have h1 : ((B i j).card : ℝ) ≤ H.card := by exact_mod_cast card_le_card (hBH i j)
      have h2 : X₀ ≤ Dt ^ σ := F.h9.trans (Real.rpow_le_rpow (by linarith [F.h11]) hDt_ge hσ)
      exact h1.trans (hcard.trans (Real.exp_le_exp.mpr h2))
    obtain ⟨μ, hμ0, hμ1, hμsupp, hμmarg⟩ := hnib Dt (F.h7.trans hDt_ge) V (B i j)
      (fun e he => huni e (hBH i j he)) (fun v => hfdeg i j v) hcodB hcardB
    obtain ⟨ν, hν0, hν1, hνsupp, hνmarg⟩ := thinning (B i j) μ hμ0 hμ1 x₀ hx₀0
      (fun e he => hμmarg e he)
    refine ⟨ν, hν0, hν1, fun N hN => ?_, hνmarg⟩
    obtain ⟨M, hM, hNM, hNB⟩ := hνsupp N hN
    have hMm := (hμsupp M hM).1
    exact ⟨fun e he g hg heg => hMm e (hNM he) g (hNM hg) heg, hNB⟩
  choose ν hν0 hν1 hνsupp hνmarg using hdist
  have hdisj : ∀ i i', i ≠ i' → ∀ j j', ∀ e ∈ B i j, ∀ g ∈ B i' j', Disjoint e g := by
    intro i i' hii j j' e he g hg
    have he' : ∀ v ∈ e, τ v = i := (mem_filter.mp ((cls_subset A f i j) he)).2
    have hg' : ∀ v ∈ g, τ v = i' := (mem_filter.mp ((cls_subset A f i' j') hg)).2
    rw [Finset.disjoint_left]
    intro v hve hvg
    exact hii ((he' v hve).symm.trans (hg' v hvg))
  set c : ι → ℝ := fun k => (β / q + γ) * weight (W k) H with hcdef
  set t : ι → ℝ := fun k => Δ ^ (-ε) * weight (W k) H / (2 * Δ) with htdef
  have hu0 : 0 < β / q + γ := by positivity
  have hc : ∀ k ∈ K, 0 < c k := fun k hk => mul_pos hu0 (hWpos k hk)
  have ht : ∀ k ∈ K, 0 < t k := fun k hk => by
    have := hWpos k hk; have := Real.rpow_pos_of_pos hD0 (-ε); simp only [htdef]; positivity
  have hcb : ∀ k ∈ K, ∀ i j, weight (W k) (B i j) ≤ c k := by
    intro k hk i j
    have := hfw k hk i j
    simp only [hcdef]
    calc weight (W k) (B i j) ≤ β * weight (W k) H / q + γ * weight (W k) H := this
      _ = (β / q + γ) * weight (W k) H := by ring
  have hE6 : ∀ k ∈ K, Y₀ ≤ t k ^ 2 / (2 * (p * c k ^ 2 + c k * t k)) := by
    intro k hk
    simp only [htdef, hcdef]
    exact e6_bound r hD1 hξ0.le hξ1 hε.le ha0.le hqR hp_ge (by linarith) hY hqP_ge hpr hβ hγ hb
      (hWpos k hk)
  obtain ⟨M, hMH, hMm, hMw⟩ := random_matching hq0 H hne B hBH hdisj ν hν0 hν1 hνsupp x₀
    hνmarg W K (fun k _ => hW0 k) c t hc ht hcb (by
      refine lt_of_le_of_lt ?_ hunion
      calc ∑ k ∈ K, 2 * Real.exp (-(t k ^ 2 / (2 * (p * c k ^ 2 + c k * t k))))
          ≤ ∑ k ∈ K, 2 * Real.exp (-Y₀) :=
            sum_le_sum fun k hk => by have := hexpY _ (hE6 k hk); linarith
        _ = 2 * K.card * Real.exp (-Y₀) := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * Real.exp X₀ * Real.exp (-Y₀) := by gcongr
        _ ≤ 64 * r ^ 2 * Δ ^ 2 * (Real.exp X₀ * Real.exp X₀) * Real.exp (-Y₀) :=
            mul_le_mul_of_nonneg_right (num_aux3 hrR hD1 heX) hY₀pos.le)
  refine ⟨M, hMH, hMm, fun k hk => ?_⟩
  by_cases hkK : k ∈ K
  · have hω := hWpos k hkK
    have hfib : ∑ i, ∑ j, weight (W k) (B i j) = ∑ i, weight (W k) (A i) :=
      sum_congr rfl fun i _ => sum_fiberwise (A i) f (W k)
    have hS : |∑ i, weight (W k) (A i) - weight (W k) H / P| ≤ ξ * (weight (W k) H / P) := by
      have e1 : weight (W k) H / P = ∑ _i : Fin p, weight (W k) H / (p : ℝ) ^ r := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hpr]
        field_simp
      rw [e1, ← sum_sub_distrib, mul_sum]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hτw k hkK i)
    have hDtq : (q : ℝ) * Dt = (1 + 2 * ξ) * Δ / P := by
      rw [hDt_eq, hmdef]; field_simp
    have hM := hMw k hkK
    rw [hfib] at hM
    exact final_estimate hω hD0 hξ0.le hξ1 hνr0 hνr1 (by linarith) hqR hDt0 hDtq hx₀ hS hM
      (by linarith [F.h10])
  · have h0 : weight (W k) H = 0 := by
      refine le_antisymm ?_ (sum_nonneg fun e he => hW0 k e he)
      by_contra hpos
      push_neg at hpos
      exact hkK (mem_filter.mpr ⟨mem_univ _, hk, hpos⟩)
    have hz : ∀ e ∈ H, W k e = 0 := (sum_eq_zero_iff_of_nonneg (fun e he => hW0 k e he)).mp h0
    have hM0 : weight (W k) M = 0 := sum_eq_zero fun e he => hz e (hMH he)
    rw [h0, hM0]; simp

end Pseudorandom

end FlattenedPS17

/- PseudorandomLib.Eventually12 -/
section FlattenedPS18
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # The numerical conditions of Theorem 1.2 hold for all large `Δ` -/

namespace Pseudorandom

open Filter

/-- `C D^α ≤ D^β` eventually, for `α < β`. -/
theorem eventually_mul_rpow_le_rpow {α β : ℝ} (h : α < β) (C : ℝ) :
    ∀ᶠ D : ℝ in atTop, C * D ^ α ≤ D ^ β := by
  rcases le_or_gt C 0 with hC | hC
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
    have h1 : C * D ^ α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC (Real.rpow_pos_of_pos hD _).le
    exact h1.trans (Real.rpow_pos_of_pos hD _).le
  · filter_upwards [eventually_rpow_le_mul_rpow (σ := α) (γ := β) (c := 1 / C) h (by positivity)]
      with D hD
    calc C * D ^ α ≤ C * (1 / C * D ^ β) := mul_le_mul_of_nonneg_left hD hC.le
      _ = D ^ β := by field_simp

theorem two_mul_rpow_pow {D : ℝ} (hD : 0 < D) (b : ℝ) (n : ℕ) :
    (2 * D ^ b) ^ n = 2 ^ n * D ^ (b * n) := by
  rw [mul_pow, ← Real.rpow_natCast (D ^ b), ← Real.rpow_mul hD.le]

theorem rpow_div_two_rpow {D : ℝ} (hD : 0 < D) (a κ : ℝ) :
    (D ^ a / 2) ^ κ = D ^ (a * κ) / 2 ^ κ := by
  rw [Real.div_rpow (Real.rpow_pos_of_pos hD _).le (by norm_num), ← Real.rpow_mul hD.le]

/-- All numerical conditions hold for large `Δ`. -/
theorem eventually_facts12 (r : ℕ) (hr : 2 ≤ r) {δ ε a b ρ κ σ : ℝ} (D₀ : ℝ) (hε : 0 < ε)
    (hε1 : ε < 1) (ha : 0 < a)
    (e2 : b * ((r - 1 : ℕ) : ℝ) < 1 - a) (e3 : b * ((r - 1 : ℕ) : ℝ) + (a - δ) < ε)
    (e5 : b * ((2 * r : ℕ) : ℝ) + ε < δ - 4 * ε) (e8 : ε < a * κ) (e9 : ε ^ 2 < a * σ)
    (e10 : ε < a * ρ) :
    ∀ᶠ D : ℝ in atTop, Facts12 r δ ε a b ρ κ σ D₀ D := by
  have hε2 : ε ^ 2 < ε := by nlinarith
  have hε2pos : 0 < ε ^ 2 := by positivity
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_mul_rpow_le_rpow e2 (2 ^ (r - 1)),
    eventually_mul_rpow_le_rpow e3 (2 * 2 ^ (r - 1)),
    eventually_const_le_rpow (by positivity : (0 : ℝ) < 2 * ε) 2,
    eventually_mul_rpow_le_rpow e5 (128 * (r + 1) * 2 ^ (2 * r)),
    eventually_rpow_le_mul_rpow (c := 1 / 512) hε2 (by norm_num),
    eventually_const_le_rpow hε (512 * Real.log (64 * r ^ 2)),
    eventually_mul_log_le_rpow hε 1024,
    eventually_const_le_rpow ha (2 * D₀),
    eventually_mul_rpow_le_rpow e8 (2 ^ κ),
    eventually_mul_rpow_le_rpow e9 (2 ^ σ),
    eventually_mul_rpow_le_rpow (show -(a * ρ) < -ε by linarith) (4 * 2 ^ ρ),
    eventually_mul_rpow_le_rpow (show -(2 * ε) < -ε by linarith) 16,
    eventually_const_le_rpow ha 2]
    with D hD2 f2 f3 f4 f5 f6a f6b f6c f7 f8 f9 f10a f10b f11
  have hD0 : 0 < D := by linarith
  have hDε : 0 < D ^ ε := Real.rpow_pos_of_pos hD0 _
  refine ⟨hD2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [two_mul_rpow_pow hD0]; exact f2
  · rw [two_mul_rpow_pow hD0, mul_assoc (2 : ℝ), mul_assoc, ← Real.rpow_add hD0, ← mul_assoc]
    exact f3
  · rw [Real.rpow_neg hD0.le, inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hD0 _)
      (by norm_num)]
    linarith
  · rw [two_mul_rpow_pow hD0]
    calc 128 * (r + 1) * (2 ^ (2 * r) * D ^ (b * ((2 * r : ℕ) : ℝ))) * D ^ ε =
        128 * (r + 1) * 2 ^ (2 * r) * D ^ (b * ((2 * r : ℕ) : ℝ) + ε) := by
          rw [Real.rpow_add hD0]; ring
      _ ≤ _ := f5
  · -- the union bound
    have hlog : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
    have hsum : Real.log (64 * r ^ 2) + 2 * Real.log D + (2 * D ^ (ε ^ 2) - D ^ ε / 64) < 0 := by
      have : 2 * Real.log D ≤ D ^ ε / 512 := by linarith
      have : Real.log (64 * r ^ 2) ≤ D ^ ε / 512 := by linarith
      have : D ^ (ε ^ 2) ≤ D ^ ε / 512 := by linarith
      linarith
    have hr0 : (0 : ℝ) < 64 * r ^ 2 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      positivity
    have : 64 * r ^ 2 * D ^ 2 * Real.exp (2 * D ^ (ε ^ 2) - D ^ ε / 64) =
        Real.exp (Real.log (64 * r ^ 2) + 2 * Real.log D + (2 * D ^ (ε ^ 2) - D ^ ε / 64)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hr0, show 2 * Real.log D = Real.log (D ^ 2)
        by rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
    rw [this]
    calc _ < Real.exp 0 := Real.exp_lt_exp.mpr hsum
      _ = 1 := Real.exp_zero
  · linarith
  · rw [rpow_div_two_rpow hD0, le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), mul_comm]
    exact f8
  · rw [rpow_div_two_rpow hD0, le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), mul_comm]
    exact f9
  · have e : (D ^ a / 2) ^ (-ρ) = 2 ^ ρ * D ^ (-(a * ρ)) := by
      rw [rpow_div_two_rpow hD0, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
        mul_comm, mul_neg]
    rw [e]; linarith
  · linarith

end Pseudorandom

end FlattenedPS18

/- PseudorandomLib.Theorem12 -/
section FlattenedPS19
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Theorem 1.2 of Ehard–Glock–Joos (statement and proof)

**Theorem 1.2.** Suppose `δ ∈ (0,1)` and `r ∈ ℕ` with `r ≥ 2`, and let `ε := δ / (50 r²)`.
Then there exists `Δ₀` such that for all `Δ ≥ Δ₀` the following holds. Let `H` be an
`r`-uniform hypergraph with `Δ(H) ≤ Δ`, `Δ_c(H) ≤ Δ^{1-δ}` and `e(H) ≤ exp(Δ^{ε²})`. Suppose
that `W` is a set of at most `exp(Δ^{ε²})` weight functions on `E(H)`. Then there is a matching
`M` in `H` such that `ω(M) = (1 ± Δ^{-ε}) ω(E(H)) / Δ` for all `ω ∈ W` with
`ω(E(H)) ≥ max_{e ∈ E(H)} ω(e) Δ^{1+δ}`.

Formalization choices:
* The family `W` is an indexed family `W : ι → (Finset V → ℝ)` over a finite type `ι`
  (repetitions are allowed, which only makes the statement more general).
* Weights only need to be nonnegative on the edges of `H`.
* The condition `ω(E(H)) ≥ max_e ω(e) Δ^{1+δ}` is written edge by edge; for nonempty `H` this
  is the same condition, and for empty `H` both sides of the conclusion are `0`.
* `ω(M) = (1 ± Δ^{-ε}) ω(E(H))/Δ` is written as `|ω(M) - ω(E(H))/Δ| ≤ Δ^{-ε} ω(E(H))/Δ`.
-/

namespace Pseudorandom

open Finset

/-- **Theorem 1.2** (Ehard–Glock–Joos). -/
theorem theorem_1_2 (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (r : ℕ) (hr : 2 ≤ r) :
    ∃ Δ₀ : ℝ, ∀ Δ : ℝ, Δ₀ ≤ Δ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
      IsUniform H r →
      (∀ v, (degree H v : ℝ) ≤ Δ) →
      (∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ Δ ^ (1 - δ)) →
      (H.card : ℝ) ≤ Real.exp (Δ ^ ((δ / (50 * r ^ 2)) ^ 2)) →
      ∀ (ι : Type) [Fintype ι] (W : ι → Finset V → ℝ),
      (∀ k, ∀ e ∈ H, 0 ≤ W k e) →
      (Fintype.card ι : ℝ) ≤ Real.exp (Δ ^ ((δ / (50 * r ^ 2)) ^ 2)) →
      ∃ M ⊆ H, IsMatching M ∧
        ∀ k, (∀ e ∈ H, W k e * Δ ^ (1 + δ) ≤ weight (W k) H) →
          |weight (W k) M - weight (W k) H / Δ| ≤
            Δ ^ (-(δ / (50 * r ^ 2))) * (weight (W k) H / Δ) := by
  set ε : ℝ := δ / (50 * r ^ 2) with hεdef
  have hR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hR0 : (0 : ℝ) < r := by linarith
  have hεδ : ε * (50 * r ^ 2) = δ := by rw [hεdef]; field_simp
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hε1 : ε < 1 := by nlinarith
  set a : ℝ := 10 * r * ε with ha
  set b : ℝ := 2 * a + 3 * ε with hb
  set ρ : ℝ := 3 / (20 * r) with hρ
  set σ : ℝ := 3 * ε / (20 * r) with hσ
  have ha0 : 0 < a := by positivity
  have hρ0 : 0 < ρ := by positivity
  have hσ0 : 0 ≤ σ := by positivity
  have haρ : a * ρ = 3 / 2 * ε := by rw [ha, hρ]; field_simp; ring
  have haσ : a * σ = 3 / 2 * ε ^ 2 := by rw [ha, hσ]; field_simp; ring
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hr2 : ((2 * r : ℕ) : ℝ) = 2 * r := by push_cast; ring
  have hsum : (2 * r + 4) * ρ + ρ + σ < 1 := by
    have : (2 * r + 4) * ρ + ρ + σ = (6 * r + 15 + 3 * ε) / (20 * r) := by
      rw [hρ, hσ]; field_simp; ring
    rw [this, div_lt_one (by positivity)]
    linarith
  have hr2' : (20 * r + 3 : ℝ) ≤ 50 * r ^ 2 := by nlinarith
  have hb1 : b ≤ 1 := by
    calc b = (20 * r + 3) * ε := by rw [hb, ha]; ring
      _ ≤ 50 * r ^ 2 * ε := mul_le_mul_of_nonneg_right hr2' hε.le
      _ = δ := by rw [← hεδ]; ring
      _ ≤ 1 := hδ1.le
  have ha5 : 5 * ε ≤ a := by
    have := mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ 10 * r by linarith) hε.le
    rw [ha]; linarith
  have hδa : a + 4 * ε ≤ δ := by
    have h1 : (10 * r + 4 : ℝ) ≤ 50 * r ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 hε.le
    rw [ha, ← hεδ]; linarith
  obtain ⟨D₀, hD₀⟩ := Nibble.nibble_marginal r hr hρ0 hρ0.le hσ0 hsum
  have e2 : b * ((r - 1 : ℕ) : ℝ) < 1 - a := by
    rw [hr1, hb, ha]
    have : (20 * r ^ 2 - 7 * r - 3) * ε < 50 * r ^ 2 * ε := by nlinarith
    nlinarith
  have e3 : b * ((r - 1 : ℕ) : ℝ) + (a - δ) < ε := by
    rw [hr1, hb, ha, ← hεδ]; nlinarith
  have e5 : b * ((2 * r : ℕ) : ℝ) + ε < δ - 4 * ε := by
    rw [hr2, hb, ha, ← hεδ]
    have : 0 < (10 * r ^ 2 - 6 * r - 5) * ε := by
      apply mul_pos _ hε; nlinarith
    nlinarith
  have e8 : ε < a * ρ := by rw [haρ]; linarith
  have e9 : ε ^ 2 < a * σ := by
    rw [haσ]; have : 0 < ε ^ 2 := by positivity
    linarith
  obtain ⟨Δ₀, hΔ₀⟩ := Filter.eventually_atTop.mp (eventually_facts12 r hr D₀ hε hε1 ha0
    e2 e3 e5 e8 e9 e8)
  refine ⟨Δ₀, fun Δ hΔ V _ _ H huni hdeg hcod hcard ι _ W hW0 hι => ?_⟩
  exact core_1_2 r hr δ ε a b ρ ρ σ D₀ hε ha0 rfl hb1 ha5 hδa hρ0.le hρ0.le hσ0
    (fun D hD V _ _ H => hD₀ D hD V H) Δ (hΔ₀ Δ hΔ) V H huni hdeg hcod hcard ι W hW0 hι

end Pseudorandom

end FlattenedPS19

namespace Bridge

open Filter Topology Finset Green97 Pseudorandom
open scoped BigOperators

/- ### 1. Toroidal 4-partite linear hypergraph encoding -/

abbrev TV (n : ℕ) := (Fin n ⊕ Fin n) ⊕ (ZMod n ⊕ ZMod n)

def dm {n : ℕ} (p : Fin n × Fin n) : ZMod n :=
  (p.2.val : ZMod n) - (p.1.val : ZMod n)

def dp {n : ℕ} (p : Fin n × Fin n) : ZMod n :=
  (p.2.val : ZMod n) + (p.1.val : ZMod n)

def tEdge {n : ℕ} (p : Fin n × Fin n) : Finset (TV n) :=
  {Sum.inl (Sum.inl p.1), Sum.inl (Sum.inr p.2),
   Sum.inr (Sum.inl (dm p)), Sum.inr (Sum.inr (dp p))}

lemma tEdge_card {n : ℕ} (p : Fin n × Fin n) : (tEdge p).card = 4 := by
  unfold tEdge
  rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]

lemma tEdge_injective {n : ℕ} : Function.Injective (@tEdge n) := by
  intro p q hpq
  have h1 : Sum.inl (Sum.inl p.1) ∈ tEdge q := by
    rw [← hpq]; simp [tEdge]
  have h2 : Sum.inl (Sum.inr p.2) ∈ tEdge q := by
    rw [← hpq]; simp [tEdge]
  simp only [tEdge, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, or_false, false_or] at h1 h2
  exact Prod.ext h1 h2

lemma fin_eq_of_zmod_val_eq {n : ℕ} [NeZero n] {a b : Fin n}
    (h : (a.val : ZMod n) = (b.val : ZMod n)) : a = b := by
  apply Fin.ext
  have ha : ((a.val : ZMod n)).val = a.val := ZMod.val_natCast_of_lt a.isLt
  have hb : ((b.val : ZMod n)).val = b.val := ZMod.val_natCast_of_lt b.isLt
  rw [← ha, ← hb, h]

lemma zmod_two_mul_cancel {n : ℕ} (hodd : n % 2 = 1) {a b : ZMod n}
    (h : (2 : ZMod n) * a = (2 : ZMod n) * b) : a = b := by
  have h2k : 2 * ((n + 1) / 2) = n + 1 := by omega
  have hinv : (((n + 1) / 2 : ℕ) : ZMod n) * (2 : ZMod n) = 1 := by
    have hcast : ((2 * ((n + 1) / 2) : ℕ) : ZMod n) = ((n + 1 : ℕ) : ZMod n) :=
      congrArg (Nat.cast : ℕ → ZMod n) h2k
    push_cast at hcast
    rw [ZMod.natCast_self, zero_add] at hcast
    rw [mul_comm]
    exact hcast
  calc a = 1 * a := (one_mul a).symm
    _ = (((n + 1) / 2 : ℕ) : ZMod n) * ((2 : ZMod n) * a) := by rw [← hinv, mul_assoc]
    _ = (((n + 1) / 2 : ℕ) : ZMod n) * ((2 : ZMod n) * b) := by rw [h]
    _ = 1 * b := by rw [← mul_assoc, hinv]
    _ = b := one_mul b

lemma tEdge_unique_of_two_mem {n : ℕ} [NeZero n] (hodd : n % 2 = 1)
    {p q : Fin n × Fin n} {u v : TV n} (huv : u ≠ v)
    (hup : u ∈ tEdge p) (hvp : v ∈ tEdge p)
    (huq : u ∈ tEdge q) (hvq : v ∈ tEdge q) : p = q := by
  simp only [tEdge, Finset.mem_insert, Finset.mem_singleton] at hup hvp huq hvq
  rcases u with (r | c) | (m | s) <;> rcases v with (r' | c') | (m' | s')
  · simp only [Sum.inl.injEq, reduceCtorEq, or_false] at hup hvp
    exact absurd (by rw [hup, hvp]) huv
  · simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hup hvp huq hvq
    exact Prod.ext (hup.symm.trans huq) (hvp.symm.trans hvq)
  · simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hup hvp huq hvq
    have hr : p.1 = q.1 := hup.symm.trans huq
    have hm : dm p = dm q := hvp.symm.trans hvq
    have hc : (p.2.val : ZMod n) = (q.2.val : ZMod n) := by
      unfold dm at hm; rw [hr] at hm; exact sub_left_inj.mp hm
    exact Prod.ext hr (fin_eq_of_zmod_val_eq hc)
  · simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hup hvp huq hvq
    have hr : p.1 = q.1 := hup.symm.trans huq
    have hs : dp p = dp q := hvp.symm.trans hvq
    have hc : (p.2.val : ZMod n) = (q.2.val : ZMod n) := by
      unfold dp at hs; rw [hr] at hs; exact add_right_cancel hs
    exact Prod.ext hr (fin_eq_of_zmod_val_eq hc)
  · simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hup hvp huq hvq
    exact Prod.ext (hvp.symm.trans hvq) (hup.symm.trans huq)
  · simp only [Sum.inl.injEq, reduceCtorEq, or_false, false_or] at hup hvp
    exact absurd (by rw [hup, hvp]) huv
  · simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hup hvp huq hvq
    have hc : p.2 = q.2 := hup.symm.trans huq
    have hm : dm p = dm q := hvp.symm.trans hvq
    have hr : (p.1.val : ZMod n) = (q.1.val : ZMod n) := by
      unfold dm at hm; rw [hc] at hm; exact sub_right_inj.mp hm
    exact Prod.ext (fin_eq_of_zmod_val_eq hr) hc
  · simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hup hvp huq hvq
    have hc : p.2 = q.2 := hup.symm.trans huq
    have hs : dp p = dp q := hvp.symm.trans hvq
    have hr : (p.1.val : ZMod n) = (q.1.val : ZMod n) := by
      unfold dp at hs; rw [hc] at hs; exact add_left_cancel hs
    exact Prod.ext (fin_eq_of_zmod_val_eq hr) hc
  · simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hup hvp huq hvq
    have hm : dm p = dm q := hup.symm.trans huq
    have hr : p.1 = q.1 := hvp.symm.trans hvq
    have hc : (p.2.val : ZMod n) = (q.2.val : ZMod n) := by
      unfold dm at hm; rw [hr] at hm; exact sub_left_inj.mp hm
    exact Prod.ext hr (fin_eq_of_zmod_val_eq hc)
  · simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hup hvp huq hvq
    have hm : dm p = dm q := hup.symm.trans huq
    have hc : p.2 = q.2 := hvp.symm.trans hvq
    have hr : (p.1.val : ZMod n) = (q.1.val : ZMod n) := by
      unfold dm at hm; rw [hc] at hm; exact sub_right_inj.mp hm
    exact Prod.ext (fin_eq_of_zmod_val_eq hr) hc
  · simp only [Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hup hvp
    exact absurd (by rw [hup, hvp]) huv
  · simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hup hvp huq hvq
    have hm : dm p = dm q := hup.symm.trans huq
    have hs : dp p = dp q := hvp.symm.trans hvq
    unfold dm at hm; unfold dp at hs
    have h2c : (2 : ZMod n) * (p.2.val : ZMod n) = (2 : ZMod n) * (q.2.val : ZMod n) := by
      calc (2 : ZMod n) * (p.2.val : ZMod n)
          = ((p.2.val : ZMod n) - (p.1.val : ZMod n)) + ((p.2.val : ZMod n) + (p.1.val : ZMod n)) := by ring
        _ = ((q.2.val : ZMod n) - (q.1.val : ZMod n)) + ((q.2.val : ZMod n) + (q.1.val : ZMod n)) := by rw [hm, hs]
        _ = (2 : ZMod n) * (q.2.val : ZMod n) := by ring
    have h2r : (2 : ZMod n) * (p.1.val : ZMod n) = (2 : ZMod n) * (q.1.val : ZMod n) := by
      calc (2 : ZMod n) * (p.1.val : ZMod n)
          = ((p.2.val : ZMod n) + (p.1.val : ZMod n)) - ((p.2.val : ZMod n) - (p.1.val : ZMod n)) := by ring
        _ = ((q.2.val : ZMod n) + (q.1.val : ZMod n)) - ((q.2.val : ZMod n) - (q.1.val : ZMod n)) := by rw [hm, hs]
        _ = (2 : ZMod n) * (q.1.val : ZMod n) := by ring
    exact Prod.ext (fin_eq_of_zmod_val_eq (zmod_two_mul_cancel hodd h2r))
      (fin_eq_of_zmod_val_eq (zmod_two_mul_cancel hodd h2c))
  · simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hup hvp huq hvq
    have hs : dp p = dp q := hup.symm.trans huq
    have hr : p.1 = q.1 := hvp.symm.trans hvq
    have hc : (p.2.val : ZMod n) = (q.2.val : ZMod n) := by
      unfold dp at hs; rw [hr] at hs; exact add_right_cancel hs
    exact Prod.ext hr (fin_eq_of_zmod_val_eq hc)
  · simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hup hvp huq hvq
    have hs : dp p = dp q := hup.symm.trans huq
    have hc : p.2 = q.2 := hvp.symm.trans hvq
    have hr : (p.1.val : ZMod n) = (q.1.val : ZMod n) := by
      unfold dp at hs; rw [hc] at hs; exact add_left_cancel hs
    exact Prod.ext (fin_eq_of_zmod_val_eq hr) hc
  · simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hup hvp huq hvq
    have hs : dp p = dp q := hup.symm.trans huq
    have hm : dm p = dm q := hvp.symm.trans hvq
    unfold dm at hm; unfold dp at hs
    have h2c : (2 : ZMod n) * (p.2.val : ZMod n) = (2 : ZMod n) * (q.2.val : ZMod n) := by
      calc (2 : ZMod n) * (p.2.val : ZMod n)
          = ((p.2.val : ZMod n) - (p.1.val : ZMod n)) + ((p.2.val : ZMod n) + (p.1.val : ZMod n)) := by ring
        _ = ((q.2.val : ZMod n) - (q.1.val : ZMod n)) + ((q.2.val : ZMod n) + (q.1.val : ZMod n)) := by rw [hm, hs]
        _ = (2 : ZMod n) * (q.2.val : ZMod n) := by ring
    have h2r : (2 : ZMod n) * (p.1.val : ZMod n) = (2 : ZMod n) * (q.1.val : ZMod n) := by
      calc (2 : ZMod n) * (p.1.val : ZMod n)
          = ((p.2.val : ZMod n) + (p.1.val : ZMod n)) - ((p.2.val : ZMod n) - (p.1.val : ZMod n)) := by ring
        _ = ((q.2.val : ZMod n) + (q.1.val : ZMod n)) - ((q.2.val : ZMod n) - (q.1.val : ZMod n)) := by rw [hm, hs]
        _ = (2 : ZMod n) * (q.1.val : ZMod n) := by ring
    exact Prod.ext (fin_eq_of_zmod_val_eq (zmod_two_mul_cancel hodd h2r))
      (fin_eq_of_zmod_val_eq (zmod_two_mul_cancel hodd h2c))
  · simp only [Sum.inr.injEq, reduceCtorEq, false_or] at hup hvp
    exact absurd (by rw [hup, hvp]) huv

lemma tEdge_image_uniform {n : ℕ} (S : Finset (Fin n × Fin n)) :
    Pseudorandom.IsUniform (S.image tEdge) 4 := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨p, -, rfl⟩
  exact tEdge_card p

lemma tEdge_image_codegree_le_one {n : ℕ} [NeZero n] (hodd : n % 2 = 1)
    (S : Finset (Fin n × Fin n)) {u v : TV n} (huv : u ≠ v) :
    codegree (S.image tEdge) u v ≤ 1 := by
  unfold codegree
  refine Finset.card_le_one.mpr ?_
  intro e₁ he₁ e₂ he₂
  rw [Finset.mem_filter] at he₁ he₂
  rcases Finset.mem_image.mp he₁.1 with ⟨p, -, rfl⟩
  rcases Finset.mem_image.mp he₂.1 with ⟨q, -, rfl⟩
  exact congrArg tEdge (tEdge_unique_of_two_mem hodd huv he₁.2.1 he₁.2.2 he₂.2.1 he₂.2.2)

lemma tEdge_image_degree {n : ℕ} (S : Finset (Fin n × Fin n)) (v : TV n) :
    degree (S.image tEdge) v = (S.filter (fun p => v ∈ tEdge p)).card := by
  unfold degree
  rw [Finset.filter_image, Finset.card_image_of_injective _ tEdge_injective]

/- ### 2. Random subsampling via Bernstein inequality -/

lemma sum_filter_eq_of_supp {n : ℕ}
    (XR XC : Finset (Fin n)) (XM XP : Finset (ZMod n))
    (w : Fin n × Fin n → ℝ)
    (hsupp : ∀ p, ¬ (p.1 ∈ XR ∧ p.2 ∈ XC ∧ dm p ∈ XM ∧ dp p ∈ XP) → w p = 0)
    (hR : ∀ r ∈ XR, ∑ c : Fin n, w (r, c) = 1)
    (hC : ∀ c ∈ XC, ∑ r : Fin n, w (r, c) = 1)
    (hM : ∀ m ∈ XM, ∑ p ∈ Finset.univ.filter (dm · = m), w p = 1)
    (hP : ∀ u ∈ XP, ∑ p ∈ Finset.univ.filter (dp · = u), w p = 1) :
    let E : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun p => p.1 ∈ XR ∧ p.2 ∈ XC ∧ dm p ∈ XM ∧ dp p ∈ XP
    let A : Finset (TV n) :=
      (XR.image (fun r => Sum.inl (Sum.inl r))) ∪
      (XC.image (fun c => Sum.inl (Sum.inr c))) ∪
      (XM.image (fun m => Sum.inr (Sum.inl m))) ∪
      (XP.image (fun u => Sum.inr (Sum.inr u)))
    ∀ v ∈ A, ∑ p ∈ E.filter (fun p => v ∈ tEdge p), w p = 1 := by
  intro E A v hv
  have hsum_E : ∀ (P : Fin n × Fin n → Prop) [DecidablePred P],
      ∑ p ∈ E.filter P, w p = ∑ p ∈ Finset.univ.filter P, w p := by
    intro P _
    refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _)) ?_
    intro p hp hpnot
    rw [Finset.mem_filter] at hp hpnot
    have hpE : p ∉ E := fun h => hpnot ⟨h, hp.2⟩
    exact hsupp p (by simpa [E] using hpE)
  simp only [A, Finset.mem_union, Finset.mem_image] at hv
  rcases hv with (((⟨r, hr, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨m, hm, rfl⟩) | ⟨u, hu, rfl⟩)
  · have hfilt : (E.filter fun p => Sum.inl (Sum.inl r) ∈ tEdge p) =
        E.filter fun p => p.1 = r := by
      ext p; simp [tEdge, eq_comm]
    rw [hfilt, hsum_E]
    have heq : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = r), w p =
        ∑ c : Fin n, w (r, c) := by
      have himg : Finset.univ.filter (fun p : Fin n × Fin n => p.1 = r) =
          Finset.univ.image (fun c : Fin n => (r, c)) := by
        ext ⟨r', c'⟩; simp [eq_comm]
      rw [himg, Finset.sum_image (by intro a _ b _ h; exact congrArg Prod.snd h)]
    rw [heq, hR r hr]
  · have hfilt : (E.filter fun p => Sum.inl (Sum.inr c) ∈ tEdge p) =
        E.filter fun p => p.2 = c := by
      ext p; simp [tEdge, eq_comm]
    rw [hfilt, hsum_E]
    have heq : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 = c), w p =
        ∑ r : Fin n, w (r, c) := by
      have himg : Finset.univ.filter (fun p : Fin n × Fin n => p.2 = c) =
          Finset.univ.image (fun r : Fin n => (r, c)) := by
        ext ⟨r', c'⟩; simp [eq_comm]
      rw [himg, Finset.sum_image (by intro a _ b _ h; exact congrArg Prod.fst h)]
    rw [heq, hC c hc]
  · have hfilt : (E.filter fun p => Sum.inr (Sum.inl m) ∈ tEdge p) =
        E.filter fun p => dm p = m := by
      ext p; simp [tEdge, eq_comm]
    rw [hfilt, hsum_E, hM m hm]
  · have hfilt : (E.filter fun p => Sum.inr (Sum.inr u) ∈ tEdge p) =
        E.filter fun p => dp p = u := by
      ext p; simp [tEdge, eq_comm]
    rw [hfilt, hsum_E, hP u hu]

lemma exists_regular_subhypergraph {n : ℕ} [NeZero n]
    (XR XC : Finset (Fin n)) (XM XP : Finset (ZMod n))
    (w : Fin n × Fin n → ℝ) (Δ : ℝ) (hΔ1 : 1 ≤ Δ)
    (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p * Δ ≤ 1)
    (hsupp : ∀ p, ¬ (p.1 ∈ XR ∧ p.2 ∈ XC ∧ dm p ∈ XM ∧ dp p ∈ XP) → w p = 0)
    (hR : ∀ r ∈ XR, ∑ c : Fin n, w (r, c) = 1)
    (hC : ∀ c ∈ XC, ∑ r : Fin n, w (r, c) = 1)
    (hM : ∀ m ∈ XM, ∑ p ∈ Finset.univ.filter (dm · = m), w p = 1)
    (hP : ∀ u ∈ XP, ∑ p ∈ Finset.univ.filter (dp · = u), w p = 1)
    (hprob : (8 : ℝ) * (n : ℝ) * Real.exp (-(Δ ^ (1 / 2 : ℝ) / 4)) < 1) :
    ∃ S : Finset (Fin n × Fin n),
      (∀ p ∈ S, p.1 ∈ XR ∧ p.2 ∈ XC ∧ dm p ∈ XM ∧ dp p ∈ XP) ∧
      (∀ r ∈ XR, Δ - Δ ^ (3 / 4 : ℝ) ≤ ((S.filter (fun p => p.1 = r)).card : ℝ)) ∧
      (∀ v : TV n, (degree (S.image tEdge) v : ℝ) ≤ Δ + Δ ^ (3 / 4 : ℝ)) := by
  let E : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => p.1 ∈ XR ∧ p.2 ∈ XC ∧ dm p ∈ XM ∧ dp p ∈ XP
  let A : Finset (TV n) :=
    (XR.image (fun r => Sum.inl (Sum.inl r))) ∪
    (XC.image (fun c => Sum.inl (Sum.inr c))) ∪
    (XM.image (fun m => Sum.inr (Sum.inl m))) ∪
    (XP.image (fun u => Sum.inr (Sum.inr u)))
  let P : (Fin n × Fin n) → Bool → ℝ := fun p b => if b then w p * Δ else 1 - w p * Δ
  have hΔpos : 0 < Δ := by linarith only [hΔ1]
  have hPMF : IsPMF P := by
    refine ⟨fun p b => ?_, fun p => ?_⟩
    · cases b with
      | false => dsimp [P]; linarith only [hw1 p]
      | true => dsimp [P]; exact mul_nonneg (hw0 p) hΔpos.le
    · rw [Fintype.sum_bool]; dsimp [P]; ring
  let Ev : TV n → Finset (Fin n × Fin n) := fun v => E.filter (fun p => v ∈ tEdge p)
  let fv : TV n → ((Fin n × Fin n) → Bool) → ℝ :=
    fun v ω => ∑ p ∈ Ev v, if ω p then (1 : ℝ) else 0
  have hw_sum : ∀ v ∈ A, ∑ p ∈ Ev v, w p = 1 :=
    sum_filter_eq_of_supp XR XC XM XP w hsupp hR hC hM hP
  have hE_fv : ∀ v ∈ A, pE P (fv v) = Δ := by
    intro v hv
    dsimp only [fv]
    rw [pE_sum]
    have hcoord : ∀ p ∈ Ev v, pE P (fun ω => if ω p then (1 : ℝ) else 0) = w p * Δ := by
      intro p _
      rw [pE_coord hPMF p (fun b => if b then (1 : ℝ) else 0), Fintype.sum_bool]
      simp [P]
    rw [Finset.sum_congr rfl hcoord, ← Finset.sum_mul, hw_sum v hv, one_mul]
  set t : ℝ := Δ ^ (3 / 4 : ℝ) with ht_def
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hΔpos _
  have ht_le_Δ : t ≤ Δ := by
    rw [ht_def]
    calc Δ ^ (3 / 4 : ℝ) ≤ Δ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hΔ1 (by norm_num)
      _ = Δ := Real.rpow_one Δ
  have hexp_le : Real.exp (-(t ^ 2 / (2 * (Δ + 1 * t)))) ≤
      Real.exp (-(Δ ^ (1 / 2 : ℝ) / 4)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    have ht2 : t ^ 2 = Δ ^ (3 / 2 : ℝ) := by
      rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hΔpos.le]
      norm_num
    have hpow : Δ ^ (3 / 2 : ℝ) = Δ ^ (1 / 2 : ℝ) * Δ := by
      calc Δ ^ (3 / 2 : ℝ) = Δ ^ ((1 / 2 : ℝ) + 1) := by norm_num
        _ = Δ ^ (1 / 2 : ℝ) * Δ ^ (1 : ℝ) := Real.rpow_add hΔpos _ _
        _ = Δ ^ (1 / 2 : ℝ) * Δ := by rw [Real.rpow_one]
    rw [ht2, hpow, div_le_div_iff₀ (by norm_num) (by linarith only [hΔpos, ht_pos])]
    have h12 : 0 ≤ Δ ^ (1 / 2 : ℝ) := (Real.rpow_pos_of_pos hΔpos _).le
    nlinarith only [h12, ht_le_Δ]
  have htail : ∀ v ∈ A,
      pProb P (fun ω => t ≤ fv v ω - Δ ∨ t ≤ Δ - fv v ω) ≤
        2 * Real.exp (-(Δ ^ (1 / 2 : ℝ) / 4)) := by
    intro v hv
    let c : Fin n × Fin n → ℝ := fun p => if p ∈ Ev v then 1 else 0
    let q : Fin n × Fin n → ℝ := fun p => w p * Δ
    let R : Fin n × Fin n → Finset Bool := fun _ => {true}
    have hc : ∀ p, 0 ≤ c p ∧ c p ≤ 1 := by
      intro p; dsimp [c]; split_ifs <;> norm_num
    have hgap : CoordGap (fv v) c := by
      intro p ω a b
      dsimp only [fv, c]
      rw [← Finset.sum_sub_distrib]
      by_cases hp : p ∈ Ev v
      · rw [if_pos hp]
        have hzero : ∀ x ∈ Ev v, x ≠ p →
            (if Function.update ω p a x then (1 : ℝ) else 0) -
            (if Function.update ω p b x then (1 : ℝ) else 0) = 0 := by
          intro x _ hxp
          rw [Function.update_of_ne hxp, Function.update_of_ne hxp, sub_self]
        rw [Finset.sum_eq_single p (fun x hx hxp => hzero x hx hxp) (fun h => absurd hp h)]
        rw [Function.update_self, Function.update_self]
        cases a <;> cases b <;> norm_num
      · rw [if_neg hp]
        have hzero : ∀ x ∈ Ev v,
            (if Function.update ω p a x then (1 : ℝ) else 0) -
            (if Function.update ω p b x then (1 : ℝ) else 0) = 0 := by
          intro x hx
          have hxp : x ≠ p := fun h => hp (h ▸ hx)
          rw [Function.update_of_ne hxp, Function.update_of_ne hxp, sub_self]
        rw [Finset.sum_eq_zero hzero, abs_zero]
    have hrare : CoordRare (fv v) R := by
      intro p ω a b ha hb
      simp only [R, Finset.mem_singleton] at ha hb
      cases a <;> cases b <;> simp_all
    have hq : ∀ p, ∑ a ∈ R p, P p a ≤ q p := by
      intro p; simp [R, P, q]
    have hV : ∑ p, q p * c p ^ 2 = Δ := by
      have hterm : ∀ p : Fin n × Fin n, q p * c p ^ 2 = if p ∈ Ev v then w p * Δ else 0 := by
        intro p; dsimp [q, c]; split_ifs <;> ring
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          ← Finset.sum_mul, hw_sum v hv, one_mul]
    have hup := pE_upper_tail P hPMF (fv v) c q R 1 zero_lt_one hc hgap hrare hq t ht_pos
    have hlo := pE_lower_tail P hPMF (fv v) c q R 1 zero_lt_one hc hgap hrare hq t ht_pos
    rw [hE_fv v hv, hV] at hup hlo
    calc pProb P (fun ω => t ≤ fv v ω - Δ ∨ t ≤ Δ - fv v ω)
        ≤ pProb P (fun ω => t ≤ fv v ω - Δ) + pProb P (fun ω => t ≤ Δ - fv v ω) :=
          pProb_or_le hPMF _ _
      _ ≤ Real.exp (-(t ^ 2 / (2 * (Δ + 1 * t)))) + Real.exp (-(t ^ 2 / (2 * (Δ + 1 * t)))) :=
          add_le_add hup hlo
      _ ≤ 2 * Real.exp (-(Δ ^ (1 / 2 : ℝ) / 4)) := by linarith only [hexp_le]
  have hbad_lt : pProb P (fun ω => ∃ v ∈ A, t ≤ fv v ω - Δ ∨ t ≤ Δ - fv v ω) < 1 := by
    have hA_card : A.card ≤ 4 * n := by
      calc A.card ≤ Fintype.card (TV n) := Finset.card_le_univ A
        _ = 4 * n := by
          simp only [TV, Fintype.card_sum, Fintype.card_fin, ZMod.card]; ring
    have hA_card_r : (A.card : ℝ) ≤ (4 : ℝ) * (n : ℝ) := by exact_mod_cast hA_card
    calc pProb P (fun ω => ∃ v ∈ A, t ≤ fv v ω - Δ ∨ t ≤ Δ - fv v ω)
        ≤ ∑ v ∈ A, pProb P (fun ω => t ≤ fv v ω - Δ ∨ t ≤ Δ - fv v ω) :=
          pProb_exists_le hPMF A _
      _ ≤ ∑ _v ∈ A, (2 * Real.exp (-(Δ ^ (1 / 2 : ℝ) / 4))) :=
          Finset.sum_le_sum htail
      _ = (A.card : ℝ) * (2 * Real.exp (-(Δ ^ (1 / 2 : ℝ) / 4))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((4 : ℝ) * (n : ℝ)) * (2 * Real.exp (-(Δ ^ (1 / 2 : ℝ) / 4))) := by
          apply mul_le_mul_of_nonneg_right hA_card_r (by positivity)
      _ = (8 : ℝ) * (n : ℝ) * Real.exp (-(Δ ^ (1 / 2 : ℝ) / 4)) := by ring
      _ < 1 := hprob
  rcases exists_of_pProb_lt_one hPMF hbad_lt with ⟨ω, -, hgood⟩
  push Not at hgood
  let S : Finset (Fin n × Fin n) := E.filter (fun p => ω p = true)
  have hdeg_eq : ∀ v : TV n, ((S.filter (fun p => v ∈ tEdge p)).card : ℝ) = fv v ω := by
    intro v
    dsimp only [fv]
    rw [Finset.sum_boole]
    refine congrArg (fun s : Finset (Fin n × Fin n) => (s.card : ℝ)) ?_
    ext p
    simp only [S, Ev, Finset.mem_filter]
    tauto
  refine ⟨S, ?_, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  · intro r hr
    have hvA : Sum.inl (Sum.inl r) ∈ A := by simp [A, hr]
    have hlt := (hgood _ hvA).2
    have hfilt : S.filter (fun p => p.1 = r) = S.filter (fun p => Sum.inl (Sum.inl r) ∈ tEdge p) := by
      ext p; simp [tEdge, eq_comm]
    rw [hfilt, hdeg_eq]
    linarith only [hlt]
  · intro v
    rw [tEdge_image_degree, hdeg_eq]
    by_cases hvA : v ∈ A
    · linarith only [(hgood v hvA).1]
    · have hempty : Ev v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpE, hvp⟩
        rcases (Finset.mem_filter.mp hpE).2 with ⟨h1, h2, h3, h4⟩
        simp only [tEdge, Finset.mem_insert, Finset.mem_singleton] at hvp
        apply hvA
        rcases hvp with rfl | rfl | rfl | rfl
        · simp [A, h1]
        · simp [A, h2]
        · simp [A, h3]
        · simp [A, h4]
      simp only [fv, hempty, Finset.sum_empty]
      linarith only [hΔpos, ht_pos]

/- ### 3. Asymptotic parameter inequalities -/

lemma natLog2_le_two_log (n : ℕ) (hn : 2 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow_r : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpow_r
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith only [this]
  have hL0 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  nlinarith only [hlog, hlog2, hL0]

lemma eventually_natLog_pow_le_rpow (d : ℕ) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * ((Nat.log 2 n : ℝ) ^ d) ≤ (n : ℝ) ^ c := by
  have hC : ∀ᶠ n : ℕ in atTop, max C 1 ≤ (n : ℝ) ^ (c / 2) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (c / 2)) atTop atTop :=
      (tendsto_rpow_atTop (half_pos hc)).comp tendsto_natCast_atTop_atTop
    exact ht.eventually_ge_atTop (max C 1)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hpow : (n : ℝ) ^ (c / 2) ≤ (n : ℝ) ^ c :=
      Real.rpow_le_rpow_of_exponent_le hn_r (by linarith only [hc])
    simp only [pow_zero, mul_one]
    linarith only [le_max_left C 1, hn, hpow]
  · set a : ℝ := c / (2 * (d : ℝ))
    have ha : 0 < a := by positivity
    have hlog_o : ∀ᶠ x : ℝ in atTop, Real.log x ≤ (1 / 2) * x ^ a := by
      have h := (isLittleO_log_rpow_atTop ha).bound (show (0 : ℝ) < 1 / 2 by norm_num)
      filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      rw [Real.norm_of_nonneg (Real.log_nonneg hx1),
          Real.norm_of_nonneg (Real.rpow_nonneg (by linarith only [hx1]) a)] at hx
      exact hx
    have hlog_n : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (1 / 2) * (n : ℝ) ^ a :=
      tendsto_natCast_atTop_atTop.eventually hlog_o
    filter_upwards [hC, hlog_n, eventually_ge_atTop 2] with n hCn hln hn2
    have hL : (Nat.log 2 n : ℝ) ≤ (n : ℝ) ^ a := by
      have := natLog2_le_two_log n hn2
      linarith only [this, hln]
    have hLd : (Nat.log 2 n : ℝ) ^ d ≤ (n : ℝ) ^ (c / 2) := by
      calc (Nat.log 2 n : ℝ) ^ d ≤ ((n : ℝ) ^ a) ^ d :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hL d
        _ = (n : ℝ) ^ (a * (d : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        _ = (n : ℝ) ^ (c / 2) := by
            congr 1; dsimp [a]; field_simp
    have hC1 : C ≤ (n : ℝ) ^ (c / 2) := le_trans (le_max_left C 1) hCn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hprod : (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (c / 2) = (n : ℝ) ^ c := by
      rw [← Real.rpow_add hn_pos]; ring_nf
    by_cases hC0 : 0 ≤ C
    · calc C * (Nat.log 2 n : ℝ) ^ d
          ≤ (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (c / 2) :=
            mul_le_mul hC1 hLd (pow_nonneg (Nat.cast_nonneg _) d) (by positivity)
        _ = (n : ℝ) ^ c := hprod
    · have hle0 : C * (Nat.log 2 n : ℝ) ^ d ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC0) (pow_nonneg (Nat.cast_nonneg _) d)
      exact le_trans hle0 (Real.rpow_nonneg (Nat.cast_nonneg n) c)

lemma eventually_log_le_rpow {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log (n : ℝ) ≤ (n : ℝ) ^ c := by
  have h := (isLittleO_log_rpow_atTop hc).bound (show (0 : ℝ) < 1 / max (|C| + 1) 1 by positivity)
  have h1 : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (1 / max (|C| + 1) 1) * (n : ℝ) ^ c := by
    have h0 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ (1 / max (|C| + 1) 1) * x ^ c := by
      filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      rw [Real.norm_of_nonneg (Real.log_nonneg hx1),
          Real.norm_of_nonneg (Real.rpow_nonneg (by linarith only [hx1]) c)] at hx
      exact hx
    exact tendsto_natCast_atTop_atTop.eventually h0
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
  have hln0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hM : 0 < max (|C| + 1) 1 := by positivity
  have hC_le : C ≤ max (|C| + 1) 1 := le_trans (by linarith only [le_abs_self C]) (le_max_left _ _)
  calc C * Real.log (n : ℝ)
      ≤ max (|C| + 1) 1 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hC_le hln0
    _ ≤ max (|C| + 1) 1 * ((1 / max (|C| + 1) 1) * (n : ℝ) ^ c) :=
        mul_le_mul_of_nonneg_left hn hM.le
    _ = (n : ℝ) ^ c := by field_simp [hM.ne']

lemma eventually_H3_params (Δ₀ ε : ℝ) (hε_pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      4 ≤ n ∧
      (Nat.log 2 n : ℝ) ^ 7 ≤ (n : ℝ) ^ (1 / 2 : ℝ) ∧
      max Δ₀ 16 ≤ (n : ℝ) ^ (1 / 2 : ℝ) ∧
      16 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧
      Real.log 8 + 1 ≤ Real.log (n : ℝ) ∧
      2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε ^ 2 / 2) ∧
      2 * (Nat.log 2 n : ℝ) ^ 200 ≤ (n : ℝ) ∧
      6 * (Nat.log 2 n : ℝ) ^ 200 ≤ (n : ℝ) ^ (ε / 2) := by
  have hge4 : ∀ᶠ n : ℕ in atTop, 4 ≤ n := eventually_ge_atTop 4
  have hL7 : ∀ᶠ n : ℕ in atTop, 1 * ((Nat.log 2 n : ℝ) ^ 7) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    eventually_natLog_pow_le_rpow 7 (by norm_num) 1
  have hΔ_big : ∀ᶠ n : ℕ in atTop, max Δ₀ 16 ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (max Δ₀ 16)
  have hchern : ∀ᶠ n : ℕ in atTop, 16 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    eventually_log_le_rpow (by norm_num) 16
  have hlog8 : ∀ᶠ n : ℕ in atTop, Real.log 8 + 1 ≤ Real.log (n : ℝ) := by
    have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact ht.eventually_ge_atTop (Real.log 8 + 1)
  have hcard_exp : ∀ᶠ n : ℕ in atTop, 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε ^ 2 / 2) :=
    eventually_log_le_rpow (by positivity) 2
  have hL200_half : ∀ᶠ n : ℕ in atTop, 2 * ((Nat.log 2 n : ℝ) ^ 200) ≤ (n : ℝ) ^ (1 : ℝ) :=
    eventually_natLog_pow_le_rpow 200 (by norm_num) 2
  have hL200_eps : ∀ᶠ n : ℕ in atTop, 6 * ((Nat.log 2 n : ℝ) ^ 200) ≤ (n : ℝ) ^ (ε / 2) :=
    eventually_natLog_pow_le_rpow 200 (half_pos hε_pos) 6
  filter_upwards [hge4, hL7, hΔ_big, hchern, hlog8, hcard_exp, hL200_half, hL200_eps]
    with n h1 h2 h3 h4 h5 h6 h7 h8
  rw [one_mul] at h2
  rw [Real.rpow_one] at h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/- ### 4. Pure real algebra helpers for Theorem 1.2 -/

lemma egj_weight_domination {Δ Hcard XRcard : ℝ}
    (hΔ16 : 16 ≤ Δ) (hXR : Δ ≤ XRcard)
    (hHcard : XRcard * (Δ - Δ ^ (3 / 4 : ℝ)) ≤ Hcard) :
    (Δ + Δ ^ (3 / 4 : ℝ)) ^ (1 + (1 / 2 : ℝ)) ≤ Hcard := by
  have hΔ_pos : 0 < Δ := by linarith only [hΔ16]
  have hΔ'_pos : 0 < Δ + Δ ^ (3 / 4 : ℝ) :=
    add_pos hΔ_pos (Real.rpow_pos_of_pos hΔ_pos _)
  have hΔ_34_le_half : Δ ^ (3 / 4 : ℝ) ≤ Δ / 2 := by
    have h2 : (2 : ℝ) ≤ Δ ^ (1 / 4 : ℝ) := by
      calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
            have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
            rw [h16, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ Δ ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hΔ16 (by norm_num)
    have hprod : Δ ^ (3 / 4 : ℝ) * Δ ^ (1 / 4 : ℝ) = Δ := by
      rw [← Real.rpow_add hΔ_pos]; norm_num
    have hmul : Δ ^ (3 / 4 : ℝ) * 2 ≤ Δ ^ (3 / 4 : ℝ) * Δ ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hΔ_pos.le _)
    linarith only [hmul, hprod]
  have hΔ'_le : Δ + Δ ^ (3 / 4 : ℝ) ≤ (3 / 2 : ℝ) * Δ := by linarith only [hΔ_34_le_half]
  have h32_pow : ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) ≤ 2 := by
    have hsq : ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hnn : 0 ≤ (3 / 2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    nlinarith only [hsq, hnn]
  have h4_le_sqrt : (4 : ℝ) ≤ Δ ^ (1 / 2 : ℝ) := by
    calc (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
          have h16 : (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [h16, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ Δ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hΔ16 (by norm_num)
  have hΔ32 : Δ ^ (3 / 2 : ℝ) * Δ ^ (1 / 2 : ℝ) = Δ ^ 2 := by
    rw [← Real.rpow_add hΔ_pos]; norm_num
  have hlhs : (Δ + Δ ^ (3 / 4 : ℝ)) ^ (1 + (1 / 2 : ℝ)) ≤ 2 * Δ ^ (3 / 2 : ℝ) := by
    have heq : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [heq]
    calc (Δ + Δ ^ (3 / 4 : ℝ)) ^ (3 / 2 : ℝ)
        ≤ ((3 / 2 : ℝ) * Δ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hΔ'_pos.le hΔ'_le (by norm_num)
      _ = (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * Δ ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) hΔ_pos.le
      _ ≤ 2 * Δ ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h32_pow (Real.rpow_nonneg hΔ_pos.le _)
  have hmid : 2 * Δ ^ (3 / 2 : ℝ) ≤ Δ ^ 2 / 2 := by
    have hmul : Δ ^ (3 / 2 : ℝ) * 4 ≤ Δ ^ (3 / 2 : ℝ) * Δ ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left h4_le_sqrt (Real.rpow_nonneg hΔ_pos.le _)
    linarith only [hmul, hΔ32]
  have hrhs : Δ ^ 2 / 2 ≤ Hcard := by
    calc Δ ^ 2 / 2 = Δ * (Δ / 2) := by ring
      _ ≤ XRcard * (Δ - Δ ^ (3 / 4 : ℝ)) :=
          mul_le_mul hXR (by linarith only [hΔ_34_le_half]) (by linarith only [hΔ_pos])
            (by linarith only [hΔ_pos, hXR])
      _ ≤ Hcard := hHcard
  exact le_trans hlhs (le_trans hmid hrhs)

lemma egj_card_lower_bound {Δ ε Hcard MHcard XRcard nr : ℝ}
    (hΔ1 : 1 ≤ Δ) (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4)
    (hXR0 : 0 ≤ XRcard) (hXR_le : XRcard ≤ nr)
    (hHcard : XRcard * (Δ - Δ ^ (3 / 4 : ℝ)) ≤ Hcard)
    (hMH : (1 - (Δ + Δ ^ (3 / 4 : ℝ)) ^ (-ε)) * (Hcard / (Δ + Δ ^ (3 / 4 : ℝ))) ≤ MHcard) :
    XRcard - 3 * nr * Δ ^ (-ε) ≤ MHcard := by
  have hΔ_pos : 0 < Δ := by linarith only [hΔ1]
  set Δ' : ℝ := Δ + Δ ^ (3 / 4 : ℝ) with hΔ'_def
  have hΔ'_ge_Δ : Δ ≤ Δ' := by
    rw [hΔ'_def]; linarith only [Real.rpow_pos_of_pos hΔ_pos (3 / 4 : ℝ)]
  have hΔ'_ge_1 : 1 ≤ Δ' := le_trans hΔ1 hΔ'_ge_Δ
  have hΔ'_pos : 0 < Δ' := by linarith only [hΔ'_ge_1]
  have hratio_ge : XRcard * (1 - 2 * Δ ^ (-(1 / 4 : ℝ))) ≤ Hcard / Δ' := by
    have h1 : XRcard * (Δ - Δ ^ (3 / 4 : ℝ)) / Δ' ≤ Hcard / Δ' :=
      div_le_div_of_nonneg_right hHcard hΔ'_pos.le
    refine le_trans ?_ h1
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hXR0
    rw [le_div_iff₀ hΔ'_pos]
    have hmul : Δ ^ (-(1 / 4 : ℝ)) * Δ = Δ ^ (3 / 4 : ℝ) := by
      calc Δ ^ (-(1 / 4 : ℝ)) * Δ = Δ ^ (-(1 / 4 : ℝ)) * Δ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = Δ ^ (-(1 / 4 : ℝ) + 1) := (Real.rpow_add hΔ_pos _ _).symm
        _ = Δ ^ (3 / 4 : ℝ) := by norm_num
    have hnonneg : 0 ≤ Δ ^ (-(1 / 4 : ℝ)) * Δ ^ (3 / 4 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg hΔ_pos.le _) (Real.rpow_nonneg hΔ_pos.le _)
    have hexp : (1 - 2 * Δ ^ (-(1 / 4 : ℝ))) * (Δ + Δ ^ (3 / 4 : ℝ)) =
        Δ - Δ ^ (3 / 4 : ℝ) - 2 * (Δ ^ (-(1 / 4 : ℝ)) * Δ ^ (3 / 4 : ℝ)) := by
      linear_combination -2 * hmul
    rw [hΔ'_def]
    linarith only [hexp, hnonneg]
  have hΔ'eps_le : Δ' ^ (-ε) ≤ Δ ^ (-ε) := by
    rw [Real.rpow_neg hΔ'_pos.le, Real.rpow_neg hΔ_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hΔ_pos _)
      (Real.rpow_le_rpow hΔ_pos.le hΔ'_ge_Δ hε_pos.le)
  have hΔ14_le : Δ ^ (-(1 / 4 : ℝ)) ≤ Δ ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le hΔ1 (by linarith only [hε_lt])
  have h1_sub : 0 ≤ 1 - Δ' ^ (-ε) := by
    have hle1 : Δ' ^ (-ε) ≤ 1 := by
      rw [Real.rpow_neg hΔ'_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hΔ'_ge_1 hε_pos.le)
    linarith only [hle1]
  have hstep1 : (1 - Δ' ^ (-ε)) * (XRcard * (1 - 2 * Δ ^ (-(1 / 4 : ℝ)))) ≤ MHcard :=
    le_trans (mul_le_mul_of_nonneg_left hratio_ge h1_sub) hMH
  have hprod_nn : 0 ≤ Δ' ^ (-ε) * (2 * Δ ^ (-(1 / 4 : ℝ))) :=
    mul_nonneg (Real.rpow_nonneg hΔ'_pos.le _)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hΔ_pos.le _))
  have hfac : 1 - 3 * Δ ^ (-ε) ≤ (1 - Δ' ^ (-ε)) * (1 - 2 * Δ ^ (-(1 / 4 : ℝ))) := by
    have hexp : (1 - Δ' ^ (-ε)) * (1 - 2 * Δ ^ (-(1 / 4 : ℝ))) =
        1 - Δ' ^ (-ε) - 2 * Δ ^ (-(1 / 4 : ℝ)) + Δ' ^ (-ε) * (2 * Δ ^ (-(1 / 4 : ℝ))) := by ring
    linarith only [hexp, hΔ'eps_le, hΔ14_le, hprod_nn]
  have hstep2 : XRcard * (1 - 3 * Δ ^ (-ε)) ≤
      (1 - Δ' ^ (-ε)) * (XRcard * (1 - 2 * Δ ^ (-(1 / 4 : ℝ)))) := by
    have hmul := mul_le_mul_of_nonneg_left hfac hXR0
    have hcomm : XRcard * ((1 - Δ' ^ (-ε)) * (1 - 2 * Δ ^ (-(1 / 4 : ℝ)))) =
        (1 - Δ' ^ (-ε)) * (XRcard * (1 - 2 * Δ ^ (-(1 / 4 : ℝ)))) := by ring
    linarith only [hmul, hcomm]
  have hstep3 : XRcard - 3 * nr * Δ ^ (-ε) ≤ XRcard * (1 - 3 * Δ ^ (-ε)) := by
    have hnn : 0 ≤ 3 * Δ ^ (-ε) := mul_nonneg (by norm_num) (Real.rpow_nonneg hΔ_pos.le _)
    have hmul := mul_le_mul_of_nonneg_right hXR_le hnn
    have he1 : XRcard * (1 - 3 * Δ ^ (-ε)) = XRcard - XRcard * (3 * Δ ^ (-ε)) := by ring
    have he2 : 3 * nr * Δ ^ (-ε) = nr * (3 * Δ ^ (-ε)) := by ring
    linarith only [hmul, he1, he2]
  exact le_trans hstep3 (le_trans hstep2 hstep1)

/- ### 5. Main proof of H3 -/

theorem solve_H3 : RoundWeights := by
  obtain ⟨Δ₀, hEGJ⟩ := theorem_1_2 (1 / 2) (by norm_num) (by norm_num) 4 (by norm_num)
  set ε : ℝ := (1 / 2 : ℝ) / (50 * ((4 : ℕ) : ℝ) ^ 2) with hε_def
  have hε_pos : 0 < ε := by rw [hε_def]; positivity
  have hε_lt : ε < 1 / 4 := by rw [hε_def]; norm_num
  have hmod : ∀ᶠ n : ℕ in toroidalDegrees, n % 6 = 1 ∨ n % 6 = 5 :=
    Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h => h)
  filter_upwards [hmod, Filter.Eventually.filter_mono inf_le_left (eventually_H3_params Δ₀ ε hε_pos)]
    with n hmodn hgood
  rcases hgood with ⟨hn4, hL7n, hΔbign, hchernn, hlog8n, hcardn, hL200n, hL200epsn⟩
  dsimp only
  set L := Nat.log 2 n
  set k := n / L ^ 200
  have hodd : n % 2 = 1 := by omega
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL_ge2 : 2 ≤ L := by
    have h := Nat.log_mono_right (b := 2) (show 2 ^ 2 ≤ n by omega)
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  intro XR XC XM XP hRC hRM hRP hw_ex
  rcases hw_ex with ⟨w, hw_bnd, hsupp, hR, hC, hM, hP⟩
  by_cases hXR0 : XR.card = 0
  · refine ⟨∅, by simp, by simp, ?_⟩
    rw [hXR0]; simp
  set Δ : ℝ := (n : ℝ) / (L : ℝ) ^ 7 with hΔ_def
  have hΔ_ge_sqrt : (n : ℝ) ^ (1 / 2 : ℝ) ≤ Δ := by
    rw [hΔ_def, le_div_iff₀ (by positivity)]
    have hmul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    calc (n : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ) ^ 7
        ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hL7n (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) := hmul
  have hΔ_ge_16 : (16 : ℝ) ≤ Δ := le_trans (le_max_right Δ₀ 16) (le_trans hΔbign hΔ_ge_sqrt)
  have hΔ_ge_Δ₀ : Δ₀ ≤ Δ := le_trans (le_max_left Δ₀ 16) (le_trans hΔbign hΔ_ge_sqrt)
  have hΔ1 : (1 : ℝ) ≤ Δ := by linarith only [hΔ_ge_16]
  have hΔ_pos : 0 < Δ := by linarith only [hΔ1]
  -- Lower bound XR.card ≥ Δ
  have hXR_ge_Δ : Δ ≤ (XR.card : ℝ) := by
    obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hXR0)
    have h1 : (1 : ℝ) = ∑ c ∈ XC, w (r₀, c) := by
      rw [← hR r₀ hr₀]
      symm
      refine Finset.sum_subset (Finset.subset_univ XC) ?_
      intro c _ hcnot
      exact hsupp (r₀, c) (fun h => hcnot h.2.1)
    have h2 : ∑ c ∈ XC, w (r₀, c) ≤ (XC.card : ℝ) * ((L : ℝ) ^ 7 / (n : ℝ)) := by
      calc ∑ c ∈ XC, w (r₀, c)
          ≤ ∑ _c ∈ XC, ((L : ℝ) ^ 7 / (n : ℝ)) :=
            Finset.sum_le_sum fun c _ => (hw_bnd (r₀, c)).2
        _ = (XC.card : ℝ) * ((L : ℝ) ^ 7 / (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [← hRC] at h2
    rw [hΔ_def, div_le_iff₀ (by positivity)]
    have h3 : (1 : ℝ) ≤ (XR.card : ℝ) * ((L : ℝ) ^ 7 / (n : ℝ)) := h1 ▸ h2
    have hmul := mul_le_mul_of_nonneg_right h3 hn_pos.le
    have hrhs : (XR.card : ℝ) * ((L : ℝ) ^ 7 / (n : ℝ)) * (n : ℝ) = (XR.card : ℝ) * (L : ℝ) ^ 7 := by
      field_simp [hn_pos.ne']
    linarith only [hmul, hrhs]
  -- Check Bernstein union bound probability < 1
  have hprob : (8 : ℝ) * (n : ℝ) * Real.exp (-(Δ ^ (1 / 2 : ℝ) / 4)) < 1 := by
    have hΔhalf : (n : ℝ) ^ (1 / 4 : ℝ) ≤ Δ ^ (1 / 2 : ℝ) := by
      calc (n : ℝ) ^ (1 / 4 : ℝ) = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ Δ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hΔ_ge_sqrt (by norm_num)
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hlog_lt : Real.log (8 * (n : ℝ)) < Δ ^ (1 / 2 : ℝ) / 4 := by
      rw [Real.log_mul (by norm_num) hn_pos.ne']
      linarith only [hchernn, hlog8n, hΔhalf, hlogn_nn]
    have hexp_lt : (8 : ℝ) * (n : ℝ) < Real.exp (Δ ^ (1 / 2 : ℝ) / 4) := by
      rw [← Real.exp_log (show (0 : ℝ) < 8 * (n : ℝ) by positivity)]
      exact Real.exp_lt_exp.mpr hlog_lt
    calc (8 : ℝ) * (n : ℝ) * Real.exp (-(Δ ^ (1 / 2 : ℝ) / 4))
        < Real.exp (Δ ^ (1 / 2 : ℝ) / 4) * Real.exp (-(Δ ^ (1 / 2 : ℝ) / 4)) :=
          mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  -- Apply random subsampling
  have hw0 : ∀ p, 0 ≤ w p := fun p => (hw_bnd p).1
  have hw1 : ∀ p, w p * Δ ≤ 1 := by
    intro p
    calc w p * Δ ≤ ((L : ℝ) ^ 7 / (n : ℝ)) * ((n : ℝ) / (L : ℝ) ^ 7) :=
          mul_le_mul_of_nonneg_right (hw_bnd p).2 hΔ_pos.le
      _ = 1 := by field_simp [hn_pos.ne', hL_pos.ne']
  obtain ⟨S, hS_in, hS_row, hS_deg⟩ :=
    exists_regular_subhypergraph XR XC XM XP w Δ hΔ1 hw0 hw1 hsupp hR hC hM hP hprob
  -- Set up Ehard-Glock-Joos theorem_1_2 on H := S.image tEdge
  let H : Finset (Finset (TV n)) := S.image tEdge
  set Δ' : ℝ := Δ + Δ ^ (3 / 4 : ℝ) with hΔ'_def
  have hΔ'_ge_Δ : Δ ≤ Δ' := by
    rw [hΔ'_def]; linarith only [Real.rpow_pos_of_pos hΔ_pos (3 / 4 : ℝ)]
  have hΔ'_ge_Δ₀ : Δ₀ ≤ Δ' := le_trans hΔ_ge_Δ₀ hΔ'_ge_Δ
  have hΔ'_ge_1 : (1 : ℝ) ≤ Δ' := le_trans hΔ1 hΔ'_ge_Δ
  have hΔ'_pos : 0 < Δ' := by linarith only [hΔ'_ge_1]
  -- Lower bound H.card = S.card ≥ XR.card * (Δ - Δ^(3/4))
  have hH_card_eq : H.card = S.card := Finset.card_image_of_injective S tEdge_injective
  have hS_card_ge : (XR.card : ℝ) * (Δ - Δ ^ (3 / 4 : ℝ)) ≤ (S.card : ℝ) := by
    have hpart : S.card = ∑ r ∈ XR, (S.filter (fun p => p.1 = r)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := XR) (fun p hp => (hS_in p hp).1)
    have hpart_r : (S.card : ℝ) = ∑ r ∈ XR, ((S.filter (fun p => p.1 = r)).card : ℝ) := by
      exact_mod_cast hpart
    rw [hpart_r]
    calc (XR.card : ℝ) * (Δ - Δ ^ (3 / 4 : ℝ))
        = ∑ _r ∈ XR, (Δ - Δ ^ (3 / 4 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ XR, ((S.filter (fun p => p.1 = r)).card : ℝ) :=
          Finset.sum_le_sum fun r hr => hS_row r hr
  have hH_card_ge : (XR.card : ℝ) * (Δ - Δ ^ (3 / 4 : ℝ)) ≤ (H.card : ℝ) := by
    rw [hH_card_eq]; exact hS_card_ge
  -- Check H.card ≤ exp((Δ')^(ε^2))
  have hH_card_ub : (H.card : ℝ) ≤ Real.exp ((Δ') ^ (ε ^ 2)) := by
    have hH_le_n2 : H.card ≤ n ^ 2 := by
      calc H.card = S.card := hH_card_eq
        _ ≤ Fintype.card (Fin n × Fin n) := Finset.card_le_univ S
        _ = n ^ 2 := by simp [sq]
    have hH_le_n2_r : (H.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hH_le_n2
    have hpow_le : (n : ℝ) ^ (ε ^ 2 / 2) ≤ (Δ') ^ (ε ^ 2) := by
      calc (n : ℝ) ^ (ε ^ 2 / 2)
          = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (ε ^ 2) := by
            rw [← Real.rpow_mul hn_pos.le]; ring_nf
        _ ≤ (Δ') ^ (ε ^ 2) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) (le_trans hΔ_ge_sqrt hΔ'_ge_Δ) (by positivity)
    have hn2_exp : (n : ℝ) ^ 2 = Real.exp (2 * Real.log (n : ℝ)) := by
      have hcast2 : (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) := by norm_num
      rw [hcast2, ← Real.log_pow, Real.exp_log (by positivity)]
    calc (H.card : ℝ) ≤ (n : ℝ) ^ 2 := hH_le_n2_r
      _ = Real.exp (2 * Real.log (n : ℝ)) := hn2_exp
      _ ≤ Real.exp ((n : ℝ) ^ (ε ^ 2 / 2)) := Real.exp_le_exp.mpr hcardn
      _ ≤ Real.exp ((Δ') ^ (ε ^ 2)) := Real.exp_le_exp.mpr hpow_le
  -- Check codegree ≤ (Δ')^(1 - 1/2)
  have hcod : ∀ u v : TV n, u ≠ v → (codegree H u v : ℝ) ≤ (Δ') ^ (1 - (1 / 2 : ℝ)) := by
    intro u v huv
    have hc1 : (codegree H u v : ℝ) ≤ 1 := by
      exact_mod_cast tEdge_image_codegree_le_one hodd S huv
    have h1pow : (1 : ℝ) ≤ (Δ') ^ (1 - (1 / 2 : ℝ)) :=
      Real.one_le_rpow hΔ'_ge_1 (by norm_num)
    exact le_trans hc1 h1pow
  -- Check Fintype.card Unit ≤ exp(...)
  have hunit : (Fintype.card Unit : ℝ) ≤ Real.exp ((Δ') ^ (ε ^ 2)) := by
    simp only [Fintype.card_unique, Nat.cast_one]
    exact Real.one_le_exp (Real.rpow_nonneg hΔ'_pos.le _)
  -- Invoke Ehard-Glock-Joos theorem_1_2
  obtain ⟨MH, hMH_sub, hMH_match, hMH_wt⟩ :=
    hEGJ Δ' hΔ'_ge_Δ₀ (TV n) H (tEdge_image_uniform S) hS_deg hcod hH_card_ub
      Unit (fun _ _ => (1 : ℝ)) (fun _ _ _ => zero_le_one) hunit
  have hwt_cond : ∀ e ∈ H, (1 : ℝ) * (Δ') ^ (1 + (1 / 2 : ℝ)) ≤ weight (fun _ => (1 : ℝ)) H := by
    intro _ _
    have hwtH : weight (fun _ => (1 : ℝ)) H = (H.card : ℝ) := by unfold weight; simp
    rw [hwtH, one_mul, hΔ'_def]
    exact egj_weight_domination hΔ_ge_16 hXR_ge_Δ hH_card_ge
  have hMH_approx := hMH_wt () hwt_cond
  have hwt_MH : weight (fun _ => (1 : ℝ)) MH = (MH.card : ℝ) := by unfold weight; simp
  have hwt_H : weight (fun _ => (1 : ℝ)) H = (H.card : ℝ) := by unfold weight; simp
  rw [hwt_MH, hwt_H] at hMH_approx
  have hMH_ge : (1 - Δ' ^ (-ε)) * ((H.card : ℝ) / Δ') ≤ (MH.card : ℝ) := by
    have h := (abs_le.mp hMH_approx).1
    have hmul : (1 - Δ' ^ (-ε)) * ((H.card : ℝ) / Δ') =
        (H.card : ℝ) / Δ' - Δ' ^ (-ε) * ((H.card : ℝ) / Δ') := by ring
    linarith only [h, hmul]
  have hXR_le_n : (XR.card : ℝ) ≤ (n : ℝ) := by
    have h1 : XR.card ≤ Fintype.card (Fin n) := Finset.card_le_univ XR
    rw [Fintype.card_fin] at h1
    exact_mod_cast h1
  have hMH_ge_XR : (XR.card : ℝ) - 3 * (n : ℝ) * Δ ^ (-ε) ≤ (MH.card : ℝ) :=
    egj_card_lower_bound hΔ1 hε_pos hε_lt (Nat.cast_nonneg _) hXR_le_n hH_card_ge hMH_ge
  have herr_le_k : 3 * (n : ℝ) * Δ ^ (-ε) ≤ (k : ℝ) := by
    have hL200_pos : 0 < L ^ 200 := pow_pos (by omega) 200
    have hk_ge : (n : ℝ) / (2 * (L : ℝ) ^ 200) ≤ (k : ℝ) := by
      have hdiv_lt : n < (k + 1) * L ^ 200 := by
        dsimp [k]; rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hL200_pos
      have hdiv_lt_r : (n : ℝ) < ((k : ℝ) + 1) * (L : ℝ) ^ 200 := by exact_mod_cast hdiv_lt
      have hk1 : (n : ℝ) / (L : ℝ) ^ 200 - 1 ≤ (k : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        linarith only [hdiv_lt_r]
      have h1_le : (1 : ℝ) ≤ (n : ℝ) / (2 * (L : ℝ) ^ 200) := by
        rw [one_le_div (by positivity)]; exact hL200n
      have hhalf : (n : ℝ) / (L : ℝ) ^ 200 - (n : ℝ) / (2 * (L : ℝ) ^ 200) =
          (n : ℝ) / (2 * (L : ℝ) ^ 200) := by ring
      linarith only [hk1, h1_le, hhalf]
    have hΔ_neg_eps : Δ ^ (-ε) ≤ (n : ℝ) ^ (-(ε / 2)) := by
      calc Δ ^ (-ε)
          = (Δ ^ ε)⁻¹ := Real.rpow_neg hΔ_pos.le ε
        _ ≤ (((n : ℝ) ^ (1 / 2 : ℝ)) ^ ε)⁻¹ :=
            inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hn_pos _) _)
              (Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hΔ_ge_sqrt hε_pos.le)
        _ = ((n : ℝ) ^ (ε / 2))⁻¹ := by
            rw [← Real.rpow_mul hn_pos.le]; ring_nf
        _ = (n : ℝ) ^ (-(ε / 2)) := (Real.rpow_neg hn_pos.le _).symm
    have hmain : 3 * (n : ℝ) * (n : ℝ) ^ (-(ε / 2)) ≤ (n : ℝ) / (2 * (L : ℝ) ^ 200) := by
      rw [Real.rpow_neg hn_pos.le, le_div_iff₀ (by positivity)]
      have hpos : 0 < (n : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hn_pos _
      have hmul : 6 * (L : ℝ) ^ 200 * ((n : ℝ) ^ (ε / 2))⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ hpos, one_mul]
        exact hL200epsn
      have hre : 3 * (n : ℝ) * ((n : ℝ) ^ (ε / 2))⁻¹ * (2 * (L : ℝ) ^ 200) =
          (n : ℝ) * (6 * (L : ℝ) ^ 200 * ((n : ℝ) ^ (ε / 2))⁻¹) := by ring
      rw [hre]
      have hstep := mul_le_mul_of_nonneg_left hmul hn_pos.le
      rw [mul_one] at hstep
      exact hstep
    calc 3 * (n : ℝ) * Δ ^ (-ε)
        ≤ 3 * (n : ℝ) * (n : ℝ) ^ (-(ε / 2)) :=
          mul_le_mul_of_nonneg_left hΔ_neg_eps (by positivity)
      _ ≤ (n : ℝ) / (2 * (L : ℝ) ^ 200) := hmain
      _ ≤ (k : ℝ) := hk_ge
  -- Pull matching MH back from H = S.image tEdge to Finset (Fin n × Fin n)
  let M : Finset (Fin n × Fin n) := S.filter (fun p => tEdge p ∈ MH)
  have hM_img : M.image tEdge = MH := by
    ext e
    simp only [M, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨_, hpMH⟩, rfl⟩; exact hpMH
    · intro heMH
      rcases Finset.mem_image.mp (hMH_sub heMH) with ⟨p, hpS, rfl⟩
      exact ⟨p, ⟨hpS, heMH⟩, rfl⟩
  have hM_card : M.card = MH.card := by
    rw [← hM_img, Finset.card_image_of_injective M tEdge_injective]
  refine ⟨M, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    have hpMH : tEdge p ∈ MH := (Finset.mem_filter.mp hp).2
    have hqMH : tEdge q ∈ MH := (Finset.mem_filter.mp hq).2
    have hne : tEdge p ≠ tEdge q := fun h => hpq (tEdge_injective h)
    have hdisj : Disjoint (tEdge p) (tEdge q) := hMH_match _ hpMH _ hqMH hne
    rw [Finset.disjoint_left] at hdisj
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      exact hdisj (a := Sum.inl (Sum.inl p.1)) (by simp [tEdge]) (by rw [h]; simp [tEdge])
    · intro h
      exact hdisj (a := Sum.inl (Sum.inr p.2)) (by simp [tEdge]) (by rw [h]; simp [tEdge])
    · intro h
      have hdm : dm p = dm q := h
      exact hdisj (a := Sum.inr (Sum.inl (dm p))) (by simp [tEdge]) (by rw [hdm]; simp [tEdge])
    · intro h
      have hdp : dp p = dp q := h
      exact hdisj (a := Sum.inr (Sum.inr (dp p))) (by simp [tEdge]) (by rw [hdp]; simp [tEdge])
  · intro p hp
    exact hS_in p (Finset.mem_filter.mp hp).1
  · have hcast : (XR.card : ℝ) ≤ (M.card : ℝ) + (k : ℝ) := by
      rw [hM_card]; linarith only [hMH_ge_XR, herr_le_k]
    exact_mod_cast hcast

end Bridge

end WeightedNibble

private theorem roundWeights : RoundWeights :=
  WeightedNibble.Bridge.solve_H3
end

end ToroidalOuter

open ToroidalOuter Finset in
theorem OMA.solution : OMA.R_Green97_green_97_variants_bowtell_keevash_R2.H2 := by
  filter_upwards [fractional, roundWeights] with n hres hround
  dsimp only at hres hround ⊢
  intro B1 B2 B3 B4 hB1 hB2 hB3 hB4
  obtain ⟨E1, E2, U1, U2, E3, E4, U3, U4, D, hd1, hd2, hd3, hd4,
    hu1, hu2, hu3, hu4, he1, he2, he3, he4, hlo, hhi,
    d1, d2, d3, d4, c1, c2, c3, c4, weights⟩ := hres B1 B2 B3 B4 hB1 hB2 hB3 hB4
  refine ⟨E1, E2, U1, U2, E3, E4, U3, U4, D, hd1, hd2, hd3, hd4,
    hu1, hu2, hu3, hu4, he1, he2, he3, he4, hlo, hhi, d1, d2, d3, d4, c1, c2, c3, c4, ?_⟩
  intro S1 S2 S3 S4 hs1 hs2 hs3 hs4 h12 h13 h14 hsize
  have w := weights S1 S2 S3 S4 hs1 hs2 hs3 hs4 h12 h13 h14 hsize
  refine hround (E1 \ S1) (E2 \ S2) (E3 \ S3) (E4 \ S4) ?_ ?_ ?_ w
  · rw [card_sdiff_of_subset (Finset.Subset.trans hs1 hu1), card_sdiff_of_subset (Finset.Subset.trans hs2 hu2),
        he1, he2, h12]
  · rw [card_sdiff_of_subset (Finset.Subset.trans hs1 hu1), card_sdiff_of_subset (Finset.Subset.trans hs3 hu3),
        he1, he3, h13]
  · rw [card_sdiff_of_subset (Finset.Subset.trans hs1 hu1), card_sdiff_of_subset (Finset.Subset.trans hs4 hu4),
        he1, he4, h14]
