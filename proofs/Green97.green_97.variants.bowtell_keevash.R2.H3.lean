import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R2
import Mathlib

/-!
# 固定行集上的部分匹配计数

使用多轮随机选择的计数下界。对每个可能的行集取一个纤维，选取最大纤维。
行集的选择只造成次指数损失，所以限制到这一纤维仍然保留所需的对数下界。

改编自 lefttosolve2/open-math-agents 的 Green97.green_97.variants.bowtell_keevash.R1 及其子步骤。
https://github.com/lefttosolve2/open-math-agents/tree/9158def2fe8379aff804e2ae75ed5f727d388001
原文件采用 Apache-2.0 许可。原归约由 @minimumnz 提出，组合构造和计数证明来自
@bigdegenenergy，熵上界来自 @yuka30240。本版合并公共引理，修改归约接口和计数论证。
-/

namespace ToroidalCounting

section

open Filter Topology Finset Green97
open scoped BigOperators

private def RawCount : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in toroidalDegrees,
    let s := n / (Nat.log 2 n) ^ 2
    let k := n / (Nat.log 2 n) ^ 8
    let Δ := n / (Nat.log 2 n) ^ 40
    let dm := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
    ∀ (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (D : ℕ),
      let av := fun p : Fin n × Fin n ↦ p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP
      AR.card = s ∧ AC.card = s ∧ AM.card = s ∧ AP.card = s ∧ n - 3 * s ≤ D ∧ D ≤ n ∧
      (∀ r ∉ AR, let d := (univ.filter fun c : Fin n ↦ av (r, c)).card; D ≤ d + Δ ∧ d ≤ D + Δ) ∧
      (∀ c ∉ AC, let d := (univ.filter fun r : Fin n ↦ av (r, c)).card; D ≤ d + Δ ∧ d ≤ D + Δ) ∧
      (∀ m ∉ AM, let d := (univ.filter fun p : Fin n × Fin n ↦ av p ∧ dm p = m).card; D ≤ d + Δ ∧ d ≤ D + Δ) ∧
      (∀ u ∉ AP, let d := (univ.filter fun p : Fin n × Fin n ↦ av p ∧ dp p = u).card; D ≤ d + Δ ∧ d ≤ D + Δ) →
      let M_cnt := Nat.card { M : Finset (Fin n × Fin n) //
        (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
        (∀ p ∈ M, av p) ∧ n ≤ M.card + s + k }
      0 < M_cnt ∧ -3 - ε ≤ Real.log (M_cnt : ℝ) / (n : ℝ) - Real.log (n : ℝ)

end

namespace Nibble

open Filter Topology Finset Green97
open scoped BigOperators

/-- Single-round Bernoulli lower degree concentration: bad weight is at most `1 / 8`. -/
def LowerDegree : Prop :=
  ∀ (n m : ℕ) (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (D Δ δ : ℝ),
    let dm := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
    let av := fun R C M P (p : Fin n × Fin n) ↦ p.1 ∉ R ∧ p.2 ∉ C ∧ dm p ∉ M ∧ dp p ∉ P
    let degB := fun R C M P (lo hi : ℝ) ↦
      (∀ r ∉ R, let d := ((univ.filter fun c : Fin n ↦ av R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ c ∉ C, let d := ((univ.filter fun r : Fin n ↦ av R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ x ∉ M, let d := ((univ.filter fun p : Fin n × Fin n ↦ av R C M P p ∧ dm p = x).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ u ∉ P, let d := ((univ.filter fun p : Fin n × Fin n ↦ av R C M P p ∧ dp p = u).card : ℝ); lo ≤ d ∧ d ≤ hi)
    let iso := fun S : Finset (Fin n × Fin n) ↦
      S.filter fun p ↦ ∀ q ∈ S, q ≠ p → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q
    let E := univ.filter (av AR AC AM AP)
    Odd n → 1 ≤ m →
    AR.card + m = n → AC.card + m = n → AM.card + m = n → AP.card + m = n →
    0 < δ → δ ≤ 1 / 10000 → 0 ≤ Δ → 10 * Δ ≤ D → D ≤ (n : ℝ) →
    (10 : ℝ) ^ 12 * (n : ℝ) ≤ δ ^ 6 * D ^ 2 → degB AR AC AM AP (D - Δ) (D + Δ) →
    ∀ B : Finset (Finset (Fin n × Fin n)), B ⊆ E.powerset →
      (∀ S ∈ B, ¬ degB (AR ∪ (iso S).image Prod.fst) (AC ∪ (iso S).image Prod.snd)
        (AM ∪ (iso S).image dm) (AP ∪ (iso S).image dp)
        (D * (1 - 3 * δ) - (Δ * (1 + 3 * δ * (Δ / D)) + 2000 * δ ^ 2 * D)) (n : ℝ)) →
      ∑ S ∈ B, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) ≤ 1 / 8

/-- Single-round Bernoulli upper degree concentration: bad weight is at most `1 / 8`. -/
def UpperDegree : Prop :=
  ∀ (n m : ℕ) (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (D Δ δ : ℝ),
    let dm := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
    let av := fun R C M P (p : Fin n × Fin n) ↦ p.1 ∉ R ∧ p.2 ∉ C ∧ dm p ∉ M ∧ dp p ∉ P
    let degB := fun R C M P (lo hi : ℝ) ↦
      (∀ r ∉ R, let d := ((univ.filter fun c : Fin n ↦ av R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ c ∉ C, let d := ((univ.filter fun r : Fin n ↦ av R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ x ∉ M, let d := ((univ.filter fun p : Fin n × Fin n ↦ av R C M P p ∧ dm p = x).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ u ∉ P, let d := ((univ.filter fun p : Fin n × Fin n ↦ av R C M P p ∧ dp p = u).card : ℝ); lo ≤ d ∧ d ≤ hi)
    let iso := fun S : Finset (Fin n × Fin n) ↦
      S.filter fun p ↦ ∀ q ∈ S, q ≠ p → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q
    let E := univ.filter (av AR AC AM AP)
    Odd n → 1 ≤ m →
    AR.card + m = n → AC.card + m = n → AM.card + m = n → AP.card + m = n →
    0 < δ → δ ≤ 1 / 10000 → 0 ≤ Δ → 10 * Δ ≤ D → D ≤ (n : ℝ) →
    (10 : ℝ) ^ 12 * (n : ℝ) ≤ δ ^ 6 * D ^ 2 → degB AR AC AM AP (D - Δ) (D + Δ) →
    ∀ B : Finset (Finset (Fin n × Fin n)), B ⊆ E.powerset →
      (∀ S ∈ B, ¬ degB (AR ∪ (iso S).image Prod.fst) (AC ∪ (iso S).image Prod.snd)
        (AM ∪ (iso S).image dm) (AP ∪ (iso S).image dp)
        0 (D * (1 - 3 * δ) + (Δ * (1 + 3 * δ * (Δ / D)) + 2000 * δ ^ 2 * D))) →
      ∑ S ∈ B, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) ≤ 1 / 8

/-- Single-round averaging, collision bound, and binomial log lower bound for good matchings. -/
def Extract : Prop :=
  ∀ (n m : ℕ) (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (D Δ δ : ℝ),
    let dm := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
    let av := fun R C M P (p : Fin n × Fin n) ↦ p.1 ∉ R ∧ p.2 ∉ C ∧ dm p ∉ M ∧ dp p ∉ P
    let degB := fun R C M P (lo hi : ℝ) ↦
      (∀ r ∉ R, let d := ((univ.filter fun c : Fin n ↦ av R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ c ∉ C, let d := ((univ.filter fun r : Fin n ↦ av R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ x ∉ M, let d := ((univ.filter fun p : Fin n × Fin n ↦ av R C M P p ∧ dm p = x).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
      (∀ u ∉ P, let d := ((univ.filter fun p : Fin n × Fin n ↦ av R C M P p ∧ dp p = u).card : ℝ); lo ≤ d ∧ d ≤ hi)
    let iso := fun S : Finset (Fin n × Fin n) ↦
      S.filter fun p ↦ ∀ q ∈ S, q ≠ p → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q
    let E := univ.filter (av AR AC AM AP)
    Odd n → 1 ≤ m →
    AR.card + m = n → AC.card + m = n → AM.card + m = n → AP.card + m = n →
    0 < δ → δ ≤ 1 / 10000 → 0 ≤ Δ → 10 * Δ ≤ D → D ≤ (n : ℝ) →
    (10 : ℝ) ^ 12 * (n : ℝ) ≤ δ ^ 6 * D ^ 2 → degB AR AC AM AP (D - Δ) (D + Δ) →
    ∀ G : Finset (Finset (Fin n × Fin n)), G ⊆ E.powerset →
      (3 / 4 : ℝ) ≤ ∑ S ∈ G, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) →
      ∃ (r : ℕ) (ℱ : Finset (Finset (Fin n × Fin n))),
        0 < ℱ.card ∧ (∀ M ∈ ℱ, ∃ S ∈ G, iso S = M) ∧ (∀ M ∈ ℱ, M.card = r) ∧
        δ * (1 - 1000 * δ - 2 * (Δ / D)) * (m : ℝ) ≤ (r : ℝ) ∧
        (r : ℝ) ≤ δ * (1 + 1000 * δ + 2 * (Δ / D)) * (m : ℝ) ∧
        (r : ℝ) * (Real.log D - Real.log δ + 1 - 2048 * δ * Real.log (n : ℝ) -
          4 * (Δ / D) - 4 * δ) - 3 * Real.log (n : ℝ) - 5 ≤ Real.log (ℱ.card : ℝ)

lemma wt_nonneg {α : Type*} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (E S : Finset α) :
    0 ≤ q ^ S.card * (1 - q) ^ (E.card - S.card) :=
  mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (sub_nonneg.mpr hq1) _)

lemma sum_wt_powerset {α : Type*} [DecidableEq α] (q : ℝ) (E : Finset α) :
    ∑ S ∈ E.powerset, q ^ S.card * (1 - q) ^ (E.card - S.card) = 1 := by
  induction E using Finset.induction_on with
  | empty => simp
  | insert a E ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have h1 : ∑ S ∈ E.powerset, q ^ S.card * (1 - q) ^ ((insert a E).card - S.card) =
        (1 - q) * ∑ S ∈ E.powerset, q ^ S.card * (1 - q) ^ (E.card - S.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hcard : S.card ≤ E.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hcard, pow_succ]
      ring
    have h2 : ∑ S ∈ E.powerset, q ^ (insert a S).card * (1 - q) ^ ((insert a E).card - (insert a S).card) =
        q * ∑ S ∈ E.powerset, q ^ S.card * (1 - q) ^ (E.card - S.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haS,
        Nat.succ_sub_succ_eq_sub, pow_succ]
      ring
    rw [h1, h2, ih]
    ring

private lemma sum_union_le {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith only [h, hnn]

private abbrev dm {n : ℕ} (p : Fin n × Fin n) : ZMod n :=
  (p.2.val : ZMod n) - (p.1.val : ZMod n)

private abbrev dp {n : ℕ} (p : Fin n × Fin n) : ZMod n :=
  (p.2.val : ZMod n) + (p.1.val : ZMod n)

private abbrev av {n : ℕ} (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (p : Fin n × Fin n) : Prop :=
  p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP

private def DegLo {n : ℕ} (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (lo : ℝ) : Prop :=
  (∀ r ∉ AR, lo ≤ ((Finset.univ.filter fun c : Fin n ↦ av AR AC AM AP (r, c)).card : ℝ)) ∧
  (∀ c ∉ AC, lo ≤ ((Finset.univ.filter fun r : Fin n ↦ av AR AC AM AP (r, c)).card : ℝ)) ∧
  (∀ m ∉ AM, lo ≤ ((Finset.univ.filter fun p : Fin n × Fin n ↦ av AR AC AM AP p ∧ dm p = m).card : ℝ)) ∧
  (∀ u ∉ AP, lo ≤ ((Finset.univ.filter fun p : Fin n × Fin n ↦ av AR AC AM AP p ∧ dp p = u).card : ℝ))

private def DegHi {n : ℕ} (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (hi : ℝ) : Prop :=
  (∀ r ∉ AR, ((Finset.univ.filter fun c : Fin n ↦ av AR AC AM AP (r, c)).card : ℝ) ≤ hi) ∧
  (∀ c ∉ AC, ((Finset.univ.filter fun r : Fin n ↦ av AR AC AM AP (r, c)).card : ℝ) ≤ hi) ∧
  (∀ m ∉ AM, ((Finset.univ.filter fun p : Fin n × Fin n ↦ av AR AC AM AP p ∧ dm p = m).card : ℝ) ≤ hi) ∧
  (∀ u ∉ AP, ((Finset.univ.filter fun p : Fin n × Fin n ↦ av AR AC AM AP p ∧ dp p = u).card : ℝ) ≤ hi)

private abbrev isolated {n : ℕ} (S : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  S.filter fun p ↦ ∀ q ∈ S, q ≠ p → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q

private lemma isolated_isMatch {n : ℕ} (S : Finset (Fin n × Fin n)) :
    ∀ p ∈ isolated S, ∀ q ∈ isolated S, p ≠ q →
      p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q := by
  intro p hp q hq hne
  exact (Finset.mem_filter.mp hp).2 q (Finset.mem_filter.mp hq).1 hne.symm

private lemma card_union_image_match {n : ℕ} {α : Type*} [DecidableEq α]
    (A : Finset α) (f : Fin n × Fin n → α) (M : Finset (Fin n × Fin n))
    (hdisj : ∀ p ∈ M, f p ∉ A)
    (hinj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → f p ≠ f q) :
    (A ∪ M.image f).card = A.card + M.card := by
  have hd : Disjoint A (M.image f) := by
    rw [Finset.disjoint_left]
    intro x hxA hxM
    rcases Finset.mem_image.mp hxM with ⟨p, hp, rfl⟩
    exact hdisj p hp hxA
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn]
  intro p hp q hq hEq
  by_contra hne
  exact hinj p hp q hq hne hEq

private lemma log_factorial_lower (r : ℕ) :
    (r : ℝ) * Real.log (r : ℝ) - (r : ℝ) ≤ Real.log (r.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hf : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have h := Real.pow_div_factorial_le_exp (r : ℝ) hrR.le r
  have h2 := Real.log_le_log (div_pos (pow_pos hrR r) hf) h
  rw [Real.log_exp, Real.log_div (pow_pos hrR r).ne' hf.ne', Real.log_pow] at h2
  linarith

private lemma log_choose_upper {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    Real.log ((m.choose r : ℕ) : ℝ) ≤ (r : ℝ) * (Real.log ((m : ℝ) / (r : ℝ)) + 1) := by
  have hm : 0 < m := lt_of_lt_of_le hr hrm
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hc : 0 < m.choose r := Nat.choose_pos hrm
  have hcR : (0 : ℝ) < ((m.choose r : ℕ) : ℝ) := Nat.cast_pos.mpr hc
  have hfR : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hmul : m.choose r * r.factorial ≤ m ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m r
  have hmulR : ((m.choose r : ℕ) : ℝ) * (r.factorial : ℝ) ≤ (m : ℝ) ^ r := by exact_mod_cast hmul
  have hlog := Real.log_le_log (mul_pos hcR hfR) hmulR
  rw [Real.log_mul hcR.ne' hfR.ne', Real.log_pow] at hlog
  have hfac := log_factorial_lower r
  rw [Real.log_div hmR.ne' hrR.ne']
  linarith

private lemma neg_log_one_sub_le {x : ℝ} (_hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have hpos : 0 < 1 - x := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : (1 - x)⁻¹ - 1 ≤ x + 2 * x ^ 2 := by
    have hmul : (1 - x) * ((1 - x)⁻¹ - 1) ≤ (1 - x) * (x + 2 * x ^ 2) := by
      rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one]
      nlinarith
    exact le_of_mul_le_mul_left hmul hpos
  linarith

private lemma log_le_natLog_add_one (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlt_r : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h := Real.log_le_log (by norm_num) h2e
    rwa [Real.log_exp] at h
  calc
    Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
      Real.log_le_log hpos hlt_r.le
    _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (Nat.log 2 n + 1)
    _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * 1 := by gcongr
    _ = (Nat.log 2 n : ℝ) + 1 := by push_cast; ring

/-- Matching family avoiding `(AR, AC, AM, AP)` with at most `k` uncovered vertices per part. -/
private noncomputable def goodMatchings {n : ℕ} (k m : ℕ)
    (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) : Finset (Finset (Fin n × Fin n)) := by
  classical
  exact Finset.univ.filter fun M ↦
    (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
    (∀ p ∈ M, av AR AC AM AP p) ∧
    m ≤ M.card + k

private lemma matching_step_double_count {n k m r : ℕ}
    (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n))
    (hAR : AR.card + m = n)
    (ℱ : Finset (Finset (Fin n × Fin n)))
    (hℱ_match : ∀ M ∈ ℱ, ∀ p ∈ M, ∀ q ∈ M, p ≠ q →
      p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q)
    (hℱ_av : ∀ M ∈ ℱ, ∀ p ∈ M, av AR AC AM AP p)
    (hℱ_card : ∀ M ∈ ℱ, M.card = r)
    (C : ℕ)
    (hC : ∀ M ∈ ℱ, C ≤ (goodMatchings k (m - r)
      (AR ∪ M.image Prod.fst) (AC ∪ M.image Prod.snd)
      (AM ∪ M.image dm) (AP ∪ M.image dp)).card) :
    ℱ.card * C ≤ (goodMatchings k m AR AC AM AP).card * m.choose r := by
  classical
  let nxt : Finset (Fin n × Fin n) → Finset (Finset (Fin n × Fin n)) := fun M₀ ↦
    goodMatchings k (m - r)
      (AR ∪ M₀.image Prod.fst) (AC ∪ M₀.image Prod.snd)
      (AM ∪ M₀.image dm) (AP ∪ M₀.image dp)
  let Pairs : Finset (Finset (Fin n × Fin n) × Finset (Fin n × Fin n)) :=
    ℱ.sigma nxt |>.map ⟨fun x ↦ (x.1, x.2), by
      rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl⟩
  have hPairs_card : Pairs.card = ∑ M₀ ∈ ℱ, (nxt M₀).card := by
    simp [Pairs, Finset.card_sigma]
  have hLHS : ℱ.card * C ≤ Pairs.card := by
    rw [hPairs_card]
    calc ℱ.card * C = ∑ _M₀ ∈ ℱ, C := by simp [Finset.sum_const]
      _ ≤ ∑ M₀ ∈ ℱ, (nxt M₀).card := Finset.sum_le_sum fun M₀ hM₀ ↦ hC M₀ hM₀
  let φ : Finset (Fin n × Fin n) × Finset (Fin n × Fin n) → Finset (Fin n × Fin n) :=
    fun x ↦ x.1 ∪ x.2
  have hφ_mem : ∀ x ∈ Pairs, φ x ∈ goodMatchings k m AR AC AM AP := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨⟨M₀, M₁⟩, hsig, rfl⟩
    rcases Finset.mem_sigma.mp hsig with ⟨hM₀, hM₁⟩
    rcases (Finset.mem_filter.mp hM₁).2 with ⟨hM₁m, hM₁av, hM₁card⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro p hp q hq hne
      rcases Finset.mem_union.mp hp with hp0 | hp1 <;> rcases Finset.mem_union.mp hq with hq0 | hq1
      · exact hℱ_match M₀ hM₀ p hp0 q hq0 hne
      · have hav1 := hM₁av q hq1
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; exact hav1.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp0, h⟩))
        · intro h; exact hav1.2.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp0, h⟩))
        · intro h; exact hav1.2.2.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp0, h⟩))
        · intro h; exact hav1.2.2.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp0, h⟩))
      · have hav1 := hM₁av p hp1
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; exact hav1.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq0, h.symm⟩))
        · intro h; exact hav1.2.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq0, h.symm⟩))
        · intro h; exact hav1.2.2.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq0, h.symm⟩))
        · intro h; exact hav1.2.2.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq0, h.symm⟩))
      · exact hM₁m p hp1 q hq1 hne
    · intro p hp
      rcases Finset.mem_union.mp hp with hp0 | hp1
      · exact hℱ_av M₀ hM₀ p hp0
      · have hav1 := hM₁av p hp1
        exact ⟨fun h ↦ hav1.1 (Finset.mem_union_left _ h),
          fun h ↦ hav1.2.1 (Finset.mem_union_left _ h),
          fun h ↦ hav1.2.2.1 (Finset.mem_union_left _ h),
          fun h ↦ hav1.2.2.2 (Finset.mem_union_left _ h)⟩
    · have hdisj : Disjoint M₀ M₁ := by
        rw [Finset.disjoint_left]
        intro p hp0 hp1
        exact (hM₁av p hp1).1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp0, rfl⟩))
      have hcard : (M₀ ∪ M₁).card = M₀.card + M₁.card := Finset.card_union_of_disjoint hdisj
      have hM₁card' : m - r ≤ M₁.card + k := hM₁card
      change m ≤ (M₀ ∪ M₁).card + k
      rw [hcard, hℱ_card M₀ hM₀]
      omega
  have hfiber : ∀ M ∈ goodMatchings k m AR AC AM AP,
      (Pairs.filter fun x ↦ φ x = M).card ≤ m.choose r := by
    intro M hM
    have hM_props := (Finset.mem_filter.mp hM).2
    have hM_le_m : M.card ≤ m := by
      have hinj : Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) := by
        intro p hp q hq hEq
        by_contra hne
        exact (hM_props.1 p hp q hq hne).1 hEq
      have hsub : M.image Prod.fst ⊆ Finset.univ \ AR := by
        intro r0 hr0
        rcases Finset.mem_image.mp hr0 with ⟨p, hp, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hM_props.2.1 p hp).1⟩
      have h1 : M.card = (M.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      have h2 : (M.image Prod.fst).card ≤ (Finset.univ \ AR).card := Finset.card_le_card hsub
      have h3 : (Finset.univ \ AR).card = n - AR.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have hmap : (Pairs.filter fun x ↦ φ x = M).image Prod.fst ⊆ M.powersetCard r := by
      intro M₀ hM₀
      rcases Finset.mem_image.mp hM₀ with ⟨⟨M₀', M₁'⟩, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxP, hEq⟩
      rcases Finset.mem_map.mp hxP with ⟨⟨a, b⟩, hsig, hpair⟩
      have hEq1 : a = M₀' := (Prod.mk.inj hpair).1
      rcases Finset.mem_sigma.mp hsig with ⟨haℱ, _⟩
      rw [hEq1] at haℱ
      refine Finset.mem_powersetCard.mpr ⟨?_, hℱ_card M₀' haℱ⟩
      rw [← hEq]
      exact Finset.subset_union_left
    have hinj : Set.InjOn Prod.fst
        ((Pairs.filter fun x ↦ φ x = M) : Set (Finset (Fin n × Fin n) × Finset (Fin n × Fin n))) := by
      intro x hx y hy hEq
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hx) with ⟨hxP, hφx⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hy) with ⟨hyP, hφy⟩
      dsimp only [φ] at hφx hφy
      have hdisj_of : ∀ z ∈ Pairs, Disjoint z.1 z.2 := by
        intro z hz
        rcases Finset.mem_map.mp hz with ⟨⟨a, b⟩, hsig, rfl⟩
        rcases Finset.mem_sigma.mp hsig with ⟨_, hb⟩
        have hbav := (Finset.mem_filter.mp hb).2.2.1
        rw [Finset.disjoint_left]
        intro p hp0 hp1
        dsimp only at hbav hp0 hp1
        exact (hbav p hp1).1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp0, rfl⟩))
      have hdx := hdisj_of x hxP
      have hdy := hdisj_of y hyP
      have h2 : x.2 = y.2 := by
        calc x.2 = (x.1 ∪ x.2) \ x.1 := (Finset.union_sdiff_cancel_left hdx).symm
          _ = M \ x.1 := by rw [hφx]
          _ = M \ y.1 := by rw [hEq]
          _ = (y.1 ∪ y.2) \ y.1 := by rw [hφy]
          _ = y.2 := Finset.union_sdiff_cancel_left hdy
      exact Prod.ext hEq h2
    calc (Pairs.filter fun x ↦ φ x = M).card
        = ((Pairs.filter fun x ↦ φ x = M).image Prod.fst).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (M.powersetCard r).card := Finset.card_le_card hmap
      _ = M.card.choose r := Finset.card_powersetCard r M
      _ ≤ m.choose r := Nat.choose_le_choose r hM_le_m
  have hRHS : Pairs.card ≤ (goodMatchings k m AR AC AM AP).card * m.choose r := by
    calc Pairs.card
        = ∑ M ∈ goodMatchings k m AR AC AM AP, (Pairs.filter fun x ↦ φ x = M).card := by
          rw [← Finset.card_eq_sum_card_fiberwise hφ_mem]
      _ ≤ ∑ _M ∈ goodMatchings k m AR AC AM AP, m.choose r := Finset.sum_le_sum hfiber
      _ = (goodMatchings k m AR AC AM AP).card * m.choose r := by simp [Finset.sum_const]
  exact le_trans hLHS hRHS

private lemma nibble_single_step
    (h1 : LowerDegree) (h2 : UpperDegree) (h3 : Extract)
    {n m : ℕ} (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (D Δ δ : ℝ)
    (hodd : Odd n) (hm : 1 ≤ m)
    (hAR : AR.card + m = n) (hAC : AC.card + m = n) (hAM : AM.card + m = n) (hAP : AP.card + m = n)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10000) (hΔ0 : 0 ≤ Δ) (hΔD : 10 * Δ ≤ D) (hDn : D ≤ (n : ℝ))
    (hconc : (10 : ℝ) ^ 12 * (n : ℝ) ≤ δ ^ 6 * D ^ 2)
    (hlo : DegLo AR AC AM AP (D - Δ)) (hhi : DegHi AR AC AM AP (D + Δ)) :
    let D' := D * (1 - 3 * δ)
    let Δ' := Δ * (1 + 3 * δ * (Δ / D)) + 2000 * δ ^ 2 * D
    ∃ (r : ℕ) (ℱ : Finset (Finset (Fin n × Fin n))),
      0 < ℱ.card ∧
      (∀ M ∈ ℱ, ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
      (∀ M ∈ ℱ, ∀ p ∈ M, av AR AC AM AP p) ∧
      (∀ M ∈ ℱ, M.card = r) ∧
      (∀ M ∈ ℱ, DegLo (AR ∪ M.image Prod.fst) (AC ∪ M.image Prod.snd)
        (AM ∪ M.image dm) (AP ∪ M.image dp) (D' - Δ')) ∧
      (∀ M ∈ ℱ, DegHi (AR ∪ M.image Prod.fst) (AC ∪ M.image Prod.snd)
        (AM ∪ M.image dm) (AP ∪ M.image dp) (D' + Δ')) ∧
      δ * (1 - 1000 * δ - 2 * (Δ / D)) * (m : ℝ) ≤ (r : ℝ) ∧
      (r : ℝ) ≤ δ * (1 + 1000 * δ + 2 * (Δ / D)) * (m : ℝ) ∧
      (r : ℝ) * (Real.log D - Real.log δ + 1 - 2048 * δ * Real.log (n : ℝ) -
        4 * (Δ / D) - 4 * δ) - 3 * Real.log (n : ℝ) - 5 ≤ Real.log (ℱ.card : ℝ) := by
  dsimp only
  set E := Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP
  set D' := D * (1 - 3 * δ)
  set Δ' := Δ * (1 + 3 * δ * (Δ / D)) + 2000 * δ ^ 2 * D
  have hDpos : 0 < D := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hD2 : 0 < δ ^ 6 * D ^ 2 := by nlinarith
    have hDne : D ≠ 0 := by
      intro h0; rw [h0] at hD2; norm_num at hD2
    have hDge : 0 ≤ D := by linarith
    exact lt_of_le_of_ne hDge hDne.symm
  have hq0 : 0 ≤ δ / D := div_nonneg hδ0.le hDpos.le
  have hq1 : δ / D ≤ 1 := by
    rw [div_le_one hDpos]
    have h1' : (10 : ℝ) ^ 12 * D ≤ δ ^ 6 * D ^ 2 := by nlinarith
    have h2' : (10 : ℝ) ^ 12 ≤ δ ^ 6 * D := by nlinarith
    have h3' : δ ^ 6 ≤ 1 := by
      have : δ ≤ 1 := by linarith
      exact pow_le_one₀ hδ0.le this
    nlinarith
  have hdegB :
      (∀ r ∉ AR, let d := ((univ.filter fun c : Fin n ↦ r ∉ AR ∧ c ∉ AC ∧ dm (r, c) ∉ AM ∧ dp (r, c) ∉ AP).card : ℝ); D - Δ ≤ d ∧ d ≤ D + Δ) ∧
      (∀ c ∉ AC, let d := ((univ.filter fun r : Fin n ↦ r ∉ AR ∧ c ∉ AC ∧ dm (r, c) ∉ AM ∧ dp (r, c) ∉ AP).card : ℝ); D - Δ ≤ d ∧ d ≤ D + Δ) ∧
      (∀ x ∉ AM, let d := ((univ.filter fun p : Fin n × Fin n ↦ (p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP) ∧ dm p = x).card : ℝ); D - Δ ≤ d ∧ d ≤ D + Δ) ∧
      (∀ u ∉ AP, let d := ((univ.filter fun p : Fin n × Fin n ↦ (p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP) ∧ dp p = u).card : ℝ); D - Δ ≤ d ∧ d ≤ D + Δ) := by
    refine ⟨fun r hr ↦ ?_, fun c hc ↦ ?_, fun x hx ↦ ?_, fun u hu ↦ ?_⟩
    · have h1 := hlo.1 r hr; have h2 := hhi.1 r hr
      exact ⟨by convert h1 using 1, by convert h2 using 1⟩
    · have h1 := hlo.2.1 c hc; have h2 := hhi.2.1 c hc
      exact ⟨by convert h1 using 1, by convert h2 using 1⟩
    · have h1 := hlo.2.2.1 x hx; have h2 := hhi.2.2.1 x hx
      exact ⟨by convert h1 using 1, by convert h2 using 1⟩
    · have h1 := hlo.2.2.2 u hu; have h2 := hhi.2.2.2 u hu
      exact ⟨by convert h1 using 1, by convert h2 using 1⟩
  classical
  let B1 := E.powerset.filter fun S ↦ ¬ DegLo
    (AR ∪ (isolated S).image Prod.fst) (AC ∪ (isolated S).image Prod.snd)
    (AM ∪ (isolated S).image dm) (AP ∪ (isolated S).image dp) (D' - Δ')
  let B2 := E.powerset.filter fun S ↦ ¬ DegHi
    (AR ∪ (isolated S).image Prod.fst) (AC ∪ (isolated S).image Prod.snd)
    (AM ∪ (isolated S).image dm) (AP ∪ (isolated S).image dp) (D' + Δ')
  have hB1 : ∑ S ∈ B1, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) ≤ 1 / 8 :=
    h1 n m AR AC AM AP D Δ δ hodd hm hAR hAC hAM hAP hδ0 hδ1 hΔ0 hΔD hDn hconc hdegB
      B1 (Finset.filter_subset _ _) (fun S hS hok ↦ (Finset.mem_filter.mp hS).2
        ⟨fun r hr ↦ (hok.1 r hr).1,
         fun c hc ↦ (hok.2.1 c hc).1,
         fun x hx ↦ (hok.2.2.1 x hx).1,
         fun u hu ↦ (hok.2.2.2 u hu).1⟩)
  have hB2 : ∑ S ∈ B2, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) ≤ 1 / 8 :=
    h2 n m AR AC AM AP D Δ δ hodd hm hAR hAC hAM hAP hδ0 hδ1 hΔ0 hΔD hDn hconc hdegB
      B2 (Finset.filter_subset _ _) (fun S hS hok ↦ (Finset.mem_filter.mp hS).2
        ⟨fun r hr ↦ (hok.1 r hr).2,
         fun c hc ↦ (hok.2.1 c hc).2,
         fun x hx ↦ (hok.2.2.1 x hx).2,
         fun u hu ↦ (hok.2.2.2 u hu).2⟩)
  let G := E.powerset \ (B1 ∪ B2)
  have hGsub : G ⊆ E.powerset := Finset.sdiff_subset
  have hBsub : B1 ∪ B2 ⊆ E.powerset :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hGwt : (3 / 4 : ℝ) ≤ ∑ S ∈ G, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) := by
    have htot := sum_wt_powerset (δ / D) E
    have hsplit : ∑ S ∈ G, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) +
        ∑ S ∈ B1 ∪ B2, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) =
        ∑ S ∈ E.powerset, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) :=
      Finset.sum_sdiff hBsub
    have hunion : ∑ S ∈ B1 ∪ B2, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) ≤
        ∑ S ∈ B1, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) +
        ∑ S ∈ B2, (δ / D) ^ S.card * (1 - δ / D) ^ (E.card - S.card) :=
      sum_union_le (fun S ↦ wt_nonneg hq0 hq1 E S)
    linarith
  rcases h3 n m AR AC AM AP D Δ δ hodd hm hAR hAC hAM hAP hδ0 hδ1 hΔ0 hΔD hDn hconc hdegB
      G hGsub hGwt with ⟨r, ℱ, hℱpos, hℱiso, hℱcard, hrlo, hrhi, hℱlog⟩
  refine ⟨r, ℱ, hℱpos, ?_, ?_, hℱcard, ?_, ?_, hrlo, hrhi, hℱlog⟩
  · intro M hM
    rcases hℱiso M hM with ⟨S, _, rfl⟩
    exact isolated_isMatch S
  · intro M hM p hp
    rcases hℱiso M hM with ⟨S, hSG, rfl⟩
    have hSE : S ⊆ E := Finset.mem_powerset.mp (hGsub hSG)
    have hpE : p ∈ E := hSE (Finset.filter_subset _ _ hp)
    exact (Finset.mem_filter.mp hpE).2
  · intro M hM
    rcases hℱiso M hM with ⟨S, hSG, rfl⟩
    have hnot : S ∉ B1 := fun h ↦ (Finset.mem_sdiff.mp hSG).2 (Finset.mem_union_left _ h)
    have hSE : S ∈ E.powerset := hGsub hSG
    by_contra hneg
    exact hnot (Finset.mem_filter.mpr ⟨hSE, hneg⟩)
  · intro M hM
    rcases hℱiso M hM with ⟨S, hSG, rfl⟩
    have hnot : S ∉ B2 := fun h ↦ (Finset.mem_sdiff.mp hSG).2 (Finset.mem_union_right _ h)
    have hSE : S ∈ E.powerset := hGsub hSG
    by_contra hneg
    exact hnot (Finset.mem_filter.mpr ⟨hSE, hneg⟩)

private lemma nibble_induction
    (h1 : LowerDegree) (h2 : UpperDegree) (h3 : Extract)
    {n k m0 T_max : ℕ} {D0 δ η0 η_max err_rate : ℝ}
    (hodd : Odd n) (hn2 : 2 ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100000)
    (hη0 : 0 ≤ η0) (hη_max : η_max ≤ 1 / 100)
    (hη_growth : ∀ j ≤ T_max, (η0 + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) ^ j ≤ η_max)
    (hD0_pos : 0 < D0) (hD0_le : D0 ≤ (n : ℝ))
    (hconc_all : ∀ j ≤ T_max, (10 : ℝ) ^ 12 * (n : ℝ) ≤ δ ^ 6 * (D0 * (1 - 3 * δ) ^ j) ^ 2)
    (hm_end : (m0 : ℝ) * (1 - (95 / 100 : ℝ) * δ) ^ T_max ≤ (k : ℝ))
    (hr_pos : 1 ≤ δ * (95 / 100 : ℝ) * (k : ℝ))
    (herr : 2048 * δ * Real.log (n : ℝ) + 8100 * δ + 20 * η_max ≤ err_rate) :
    ∀ (rem : ℕ), rem ≤ T_max →
      ∀ (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (m : ℕ) (Δ : ℝ),
        AR.card + m = n → AC.card + m = n → AM.card + m = n → AP.card + m = n →
        0 ≤ Δ →
        Δ / (D0 * (1 - 3 * δ) ^ (T_max - rem)) + 700 * δ ≤ (η0 + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) ^ (T_max - rem) →
        (m : ℝ) ≤ (m0 : ℝ) * (1 - (95 / 100 : ℝ) * δ) ^ (T_max - rem) →
        DegLo AR AC AM AP (D0 * (1 - 3 * δ) ^ (T_max - rem) - Δ) →
        DegHi AR AC AM AP (D0 * (1 - 3 * δ) ^ (T_max - rem) + Δ) →
        0 < (goodMatchings k m AR AC AM AP).card ∧
        (m : ℝ) * Real.log (D0 * (1 - 3 * δ) ^ (T_max - rem)) - 3 * (m : ℝ) - (k : ℝ) * Real.log (n : ℝ) -
          (m : ℝ) * err_rate - (rem : ℝ) * (3 * Real.log (n : ℝ) + 5) ≤
          Real.log ((goodMatchings k m AR AC AM AP).card : ℝ) := by
  intro rem
  induction rem with
  | zero =>
    intro hrem AR AC AM AP m Δ hAR hAC hAM hAP hΔ0 hηj hm_le hlo hhi
    have hj : T_max - 0 = T_max := Nat.sub_zero T_max
    rw [hj] at hm_le ⊢
    have hmk_r : (m : ℝ) ≤ (k : ℝ) := le_trans hm_le hm_end
    have hmk : m ≤ k := by exact_mod_cast hmk_r
    have hempty : (∅ : Finset (Fin n × Fin n)) ∈ goodMatchings k m AR AC AM AP := by
      classical
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro p hp; exact absurd hp (Finset.notMem_empty p)
      · intro p hp; exact absurd hp (Finset.notMem_empty p)
      · simp; exact hmk
    have hpos : 0 < (goodMatchings k m AR AC AM AP).card := Finset.card_pos.mpr ⟨∅, hempty⟩
    refine ⟨hpos, ?_⟩
    have hlog_ge0 : (0 : ℝ) ≤ Real.log ((goodMatchings k m AR AC AM AP).card : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hpos)
    have h1m3 : 0 < 1 - 3 * δ := by linarith
    have hD_pos : 0 < D0 * (1 - 3 * δ) ^ T_max := mul_pos hD0_pos (pow_pos h1m3 _)
    have hD_le_n : D0 * (1 - 3 * δ) ^ T_max ≤ (n : ℝ) := by
      have hpow : (1 - 3 * δ) ^ T_max ≤ 1 := pow_le_one₀ h1m3.le (by linarith)
      nlinarith
    have hlogD_le : Real.log (D0 * (1 - 3 * δ) ^ T_max) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hD_pos hD_le_n
    have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have herr_nonneg : 0 ≤ err_rate := by
      have : 0 ≤ η_max := le_trans (by positivity) (hη_growth 0 (Nat.zero_le _))
      nlinarith
    have hterm : (m : ℝ) * Real.log (D0 * (1 - 3 * δ) ^ T_max) ≤ (k : ℝ) * Real.log (n : ℝ) := by
      calc (m : ℝ) * Real.log (D0 * (1 - 3 * δ) ^ T_max)
          ≤ (m : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlogD_le (Nat.cast_nonneg m)
        _ ≤ (k : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hmk_r hlogn_nonneg
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    nlinarith
  | succ rem ih =>
    intro hrem AR AC AM AP m Δ hAR hAC hAM hAP hΔ0 hηj hm_le hlo hhi
    set j := T_max - (rem + 1)
    set D := D0 * (1 - 3 * δ) ^ j
    have hj_le : j ≤ T_max := Nat.sub_le _ _
    have h1m3 : 0 < 1 - 3 * δ := by linarith
    have hD_pos : 0 < D := mul_pos hD0_pos (pow_pos h1m3 _)
    have hD_le_n : D ≤ (n : ℝ) := by
      have hpow : (1 - 3 * δ) ^ j ≤ 1 := pow_le_one₀ h1m3.le (by linarith)
      nlinarith
    have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have herr_nonneg : 0 ≤ err_rate := by
      have : 0 ≤ η_max := le_trans (by positivity) (hη_growth 0 (Nat.zero_le _))
      nlinarith
    by_cases hmk : m ≤ k
    · have hempty : (∅ : Finset (Fin n × Fin n)) ∈ goodMatchings k m AR AC AM AP := by
        classical
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · intro p hp; exact absurd hp (Finset.notMem_empty p)
        · intro p hp; exact absurd hp (Finset.notMem_empty p)
        · simp; exact hmk
      have hpos : 0 < (goodMatchings k m AR AC AM AP).card := Finset.card_pos.mpr ⟨∅, hempty⟩
      refine ⟨hpos, ?_⟩
      have hlog_ge0 : (0 : ℝ) ≤ Real.log ((goodMatchings k m AR AC AM AP).card : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hpos)
      have hmk_r : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
      have hlogD_le : Real.log D ≤ Real.log (n : ℝ) := Real.log_le_log hD_pos hD_le_n
      have hterm : (m : ℝ) * Real.log D ≤ (k : ℝ) * Real.log (n : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hlogD_le (Nat.cast_nonneg m))
          (mul_le_mul_of_nonneg_right hmk_r hlogn_nonneg)
      nlinarith
    · push Not at hmk
      have hm1 : 1 ≤ m := by omega
      have hη_le_max : Δ / D ≤ η_max := by
        have h1 : Δ / D ≤ Δ / D + 700 * δ := by linarith only [hδ0]
        exact le_trans h1 (le_trans hηj (hη_growth j hj_le))
      have hΔD : 10 * Δ ≤ D := by
        have h1 : Δ / D ≤ 1 / 10 := le_trans hη_le_max (le_trans hη_max (by norm_num))
        have h2 : Δ ≤ (1 / 10 : ℝ) * D := (div_le_iff₀ hD_pos).mp h1
        linarith only [h2]
      have hconc : (10 : ℝ) ^ 12 * (n : ℝ) ≤ δ ^ 6 * D ^ 2 := hconc_all j hj_le
      rcases nibble_single_step h1 h2 h3 AR AC AM AP D Δ δ hodd hm1 hAR hAC hAM hAP
        hδ0 (by linarith only [hδ1] : δ ≤ 1 / 10000) hΔ0 hΔD hD_le_n hconc hlo hhi with
        ⟨r, ℱ, hℱpos, hℱmatch, hℱav, hℱcard, hℱlo, hℱhi, hrlo, hrhi, hℱlog⟩
      have hj_succ : T_max - rem = j + 1 := by omega
      set D' := D * (1 - 3 * δ)
      set Δ' := Δ * (1 + 3 * δ * (Δ / D)) + 2000 * δ ^ 2 * D
      have hD'_eq : D0 * (1 - 3 * δ) ^ (T_max - rem) = D' := by
        rw [hj_succ, pow_succ]
        dsimp only [D', D]
        ring
      have hΔ'0 : 0 ≤ Δ' := by
        have : 0 ≤ Δ / D := div_nonneg hΔ0 hD_pos.le
        positivity
      have hD'_pos : 0 < D' := mul_pos hD_pos h1m3
      have hcoef_lo : (95 / 100 : ℝ) ≤ 1 - 1000 * δ - 2 * (Δ / D) := by
        set η : ℝ := Δ / D
        have hηle : η ≤ η_max := hη_le_max
        linarith only [hδ1, hηle, hη_max]
      have hr_ge_95 : δ * (95 / 100 : ℝ) * (m : ℝ) ≤ (r : ℝ) := by
        calc δ * (95 / 100 : ℝ) * (m : ℝ)
            ≤ δ * (1 - 1000 * δ - 2 * (Δ / D)) * (m : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef_lo hδ0.le) (Nat.cast_nonneg m)
          _ ≤ (r : ℝ) := hrlo
      have hr1 : 1 ≤ r := by
        have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show k ≤ m by omega)
        have h1' : δ * (95 / 100 : ℝ) * (k : ℝ) ≤ δ * (95 / 100 : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hkm (mul_nonneg hδ0.le (by norm_num))
        have hr_r : (1 : ℝ) ≤ (r : ℝ) := by linarith only [hr_pos, h1', hr_ge_95]
        exact_mod_cast hr_r
      have hrm : r ≤ m := by
        set η : ℝ := Δ / D
        have hηle : η ≤ η_max := hη_le_max
        have hcoef_hi : 1 + 1000 * δ + 2 * η ≤ 2 := by linarith only [hδ1, hηle, hη_max]
        have h2δ : δ * (1 + 1000 * δ + 2 * η) ≤ 1 := by nlinarith only [hcoef_hi, hδ0, hδ1]
        have hrm_r : (r : ℝ) ≤ (m : ℝ) := by
          calc (r : ℝ) ≤ δ * (1 + 1000 * δ + 2 * η) * (m : ℝ) := hrhi
            _ ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right h2δ (Nat.cast_nonneg m)
            _ = (m : ℝ) := one_mul _
        exact_mod_cast hrm_r
      have hm'_le : ((m - r : ℕ) : ℝ) ≤ (m0 : ℝ) * (1 - (95 / 100 : ℝ) * δ) ^ (T_max - rem) := by
        rw [hj_succ, pow_succ, ← mul_assoc, Nat.cast_sub hrm]
        have h1' : (m : ℝ) - (r : ℝ) ≤ (m : ℝ) * (1 - (95 / 100 : ℝ) * δ) := by linarith only [hr_ge_95]
        have h2' : 0 ≤ 1 - (95 / 100 : ℝ) * δ := by linarith only [hδ1]
        calc (m : ℝ) - (r : ℝ) ≤ (m : ℝ) * (1 - (95 / 100 : ℝ) * δ) := h1'
          _ ≤ ((m0 : ℝ) * (1 - (95 / 100 : ℝ) * δ) ^ j) * (1 - (95 / 100 : ℝ) * δ) :=
            mul_le_mul_of_nonneg_right hm_le h2'
      have hη'_bound : Δ' / D' + 700 * δ ≤
          (η0 + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) ^ (T_max - rem) := by
        rw [hj_succ, pow_succ, ← mul_assoc]
        have hstep : Δ' / D' + 700 * δ ≤ (Δ / D + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) := by
          set η : ℝ := Δ / D
          have hdiv : Δ' / D' = (η * (1 + 3 * δ * η) + 2000 * δ ^ 2) / (1 - 3 * δ) := by
            dsimp only [Δ', D', η]
            field_simp [hD_pos.ne', h1m3.ne']
          rw [hdiv]
          have hgoal : (η * (1 + 3 * δ * η) + 2000 * δ ^ 2) / (1 - 3 * δ) ≤
              (η + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) - 700 * δ := by
            rw [div_le_iff₀ h1m3]
            have hη00 : 0 ≤ η := div_nonneg hΔ0 hD_pos.le
            have hηle : η ≤ 1 / 100 := le_trans hη_le_max hη_max
            have h1' : 0 ≤ δ * η * ((4 / 100 : ℝ) - 3 * η - (912 / 100 : ℝ) * δ) := by
              refine mul_nonneg (mul_nonneg hδ0.le hη00) ?_
              linarith only [hηle, hδ1]
            have h2' : 0 ≤ δ ^ 2 * (128 - 6384 * δ) := by
              refine mul_nonneg (sq_nonneg δ) ?_
              linarith only [hδ1]
            have hid : ((η + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) - 700 * δ) * (1 - 3 * δ) -
                (η * (1 + 3 * δ * η) + 2000 * δ ^ 2) =
                δ * η * ((4 / 100 : ℝ) - 3 * η - (912 / 100 : ℝ) * δ) + δ ^ 2 * (128 - 6384 * δ) := by
              ring
            linarith only [h1', h2', hid]
          exact le_sub_iff_add_le.mp hgoal
        have hpos1 : 0 ≤ 1 + (304 / 100 : ℝ) * δ := by linarith only [hδ0]
        exact le_trans hstep (mul_le_mul_of_nonneg_right hηj hpos1)
      set Φ_next : ℝ := ((m - r : ℕ) : ℝ) * Real.log D' - 3 * ((m - r : ℕ) : ℝ) -
        (k : ℝ) * Real.log (n : ℝ) - ((m - r : ℕ) : ℝ) * err_rate -
        (rem : ℝ) * (3 * Real.log (n : ℝ) + 5)
      have hIH_all : ∀ M₀ ∈ ℱ,
          0 < (goodMatchings k (m - r)
            (AR ∪ M₀.image Prod.fst) (AC ∪ M₀.image Prod.snd)
            (AM ∪ M₀.image dm) (AP ∪ M₀.image dp)).card ∧
          Φ_next ≤ Real.log ((goodMatchings k (m - r)
            (AR ∪ M₀.image Prod.fst) (AC ∪ M₀.image Prod.snd)
            (AM ∪ M₀.image dm) (AP ∪ M₀.image dp)).card : ℝ) := by
        intro M₀ hM₀
        have hAR' : (AR ∪ M₀.image Prod.fst).card + (m - r) = n := by
          rw [card_union_image_match AR Prod.fst M₀
            (fun p hp ↦ (hℱav M₀ hM₀ p hp).1)
            (fun p hp q hq hne ↦ (hℱmatch M₀ hM₀ p hp q hq hne).1), hℱcard M₀ hM₀]
          omega
        have hAC' : (AC ∪ M₀.image Prod.snd).card + (m - r) = n := by
          rw [card_union_image_match AC Prod.snd M₀
            (fun p hp ↦ (hℱav M₀ hM₀ p hp).2.1)
            (fun p hp q hq hne ↦ (hℱmatch M₀ hM₀ p hp q hq hne).2.1), hℱcard M₀ hM₀]
          omega
        have hAM' : (AM ∪ M₀.image dm).card + (m - r) = n := by
          rw [card_union_image_match AM dm M₀
            (fun p hp ↦ (hℱav M₀ hM₀ p hp).2.2.1)
            (fun p hp q hq hne ↦ (hℱmatch M₀ hM₀ p hp q hq hne).2.2.1), hℱcard M₀ hM₀]
          omega
        have hAP' : (AP ∪ M₀.image dp).card + (m - r) = n := by
          rw [card_union_image_match AP dp M₀
            (fun p hp ↦ (hℱav M₀ hM₀ p hp).2.2.2)
            (fun p hp q hq hne ↦ (hℱmatch M₀ hM₀ p hp q hq hne).2.2.2), hℱcard M₀ hM₀]
          omega
        have hres := ih (Nat.le_of_succ_le hrem)
          (AR ∪ M₀.image Prod.fst) (AC ∪ M₀.image Prod.snd)
          (AM ∪ M₀.image dm) (AP ∪ M₀.image dp) (m - r) Δ'
          hAR' hAC' hAM' hAP' hΔ'0 (by rw [hD'_eq]; exact hη'_bound) hm'_le
          (by rw [hD'_eq]; exact hℱlo M₀ hM₀) (by rw [hD'_eq]; exact hℱhi M₀ hM₀)
        rw [hD'_eq] at hres
        exact hres
      obtain ⟨M_min, hM_min_mem, hM_min_le⟩ :=
        Finset.exists_min_image ℱ (fun M₀ ↦ (goodMatchings k (m - r)
          (AR ∪ M₀.image Prod.fst) (AC ∪ M₀.image Prod.snd)
          (AM ∪ M₀.image dm) (AP ∪ M₀.image dp)).card) (Finset.card_pos.mp hℱpos)
      set C := (goodMatchings k (m - r)
        (AR ∪ M_min.image Prod.fst) (AC ∪ M_min.image Prod.snd)
        (AM ∪ M_min.image dm) (AP ∪ M_min.image dp)).card
      have hC_pos : 0 < C := (hIH_all M_min hM_min_mem).1
      have hC_log : Φ_next ≤ Real.log (C : ℝ) := (hIH_all M_min hM_min_mem).2
      have hdc : ℱ.card * C ≤ (goodMatchings k m AR AC AM AP).card * m.choose r :=
        matching_step_double_count AR AC AM AP hAR ℱ hℱmatch hℱav hℱcard C hM_min_le
      have hch_pos : 0 < m.choose r := Nat.choose_pos hrm
      have hcnt_pos : 0 < (goodMatchings k m AR AC AM AP).card := by
        by_contra h0
        have hEq0 : (goodMatchings k m AR AC AM AP).card = 0 := by omega
        rw [hEq0, zero_mul] at hdc
        have hpos_prod : 0 < ℱ.card * C := Nat.mul_pos hℱpos hC_pos
        omega
      refine ⟨hcnt_pos, ?_⟩
      have hdc_r : (ℱ.card : ℝ) * (C : ℝ) ≤
          ((goodMatchings k m AR AC AM AP).card : ℝ) * ((m.choose r : ℕ) : ℝ) := by
        exact_mod_cast hdc
      have hℱpos_r : (0 : ℝ) < (ℱ.card : ℝ) := Nat.cast_pos.mpr hℱpos
      have hCpos_r : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
      have hcnt_r : (0 : ℝ) < ((goodMatchings k m AR AC AM AP).card : ℝ) := Nat.cast_pos.mpr hcnt_pos
      have hch_r : (0 : ℝ) < ((m.choose r : ℕ) : ℝ) := Nat.cast_pos.mpr hch_pos
      have hlog_dc := Real.log_le_log (mul_pos hℱpos_r hCpos_r) hdc_r
      rw [Real.log_mul hℱpos_r.ne' hCpos_r.ne', Real.log_mul hcnt_r.ne' hch_r.ne'] at hlog_dc
      have hch_log := log_choose_upper hr1 hrm
      have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
      have hmr_ratio : (m : ℝ) / (r : ℝ) ≤ (1 / δ) * (1 - (1000 * δ + 2 * (Δ / D)))⁻¹ := by
        set η : ℝ := Δ / D
        set c : ℝ := 1 - (1000 * δ + 2 * η)
        have hcoef' : (95 / 100 : ℝ) ≤ 1 - 1000 * δ - 2 * η := hcoef_lo
        have h1pos : 0 < c := by
          dsimp only [c]
          linarith only [hcoef']
        rw [div_le_iff₀ hr_pos_r]
        have hmul : (m : ℝ) ≤ (1 / δ) * c⁻¹ * (r : ℝ) := by
          have hr_ge_c : δ * c * (m : ℝ) ≤ (r : ℝ) := by
            have hid : δ * c * (m : ℝ) = δ * (1 - 1000 * δ - 2 * η) * (m : ℝ) := by
              dsimp only [c]; ring
            exact hid.le.trans hrlo
          calc (m : ℝ) = (1 / δ) * c⁻¹ * (δ * c * (m : ℝ)) := by field_simp [hδ0.ne', h1pos.ne']
            _ ≤ (1 / δ) * c⁻¹ * (r : ℝ) := by gcongr
        exact hmul
      have hlog_mr : Real.log ((m : ℝ) / (r : ℝ)) ≤
          -Real.log δ + 2000 * δ + 4 * (Δ / D) := by
        set η : ℝ := Δ / D
        set x : ℝ := 1000 * δ + 2 * η
        have hη_nn : 0 ≤ η := div_nonneg hΔ0 hD_pos.le
        have hcoef' : (95 / 100 : ℝ) ≤ 1 - 1000 * δ - 2 * η := hcoef_lo
        have hx0 : 0 ≤ x := by dsimp only [x]; linarith only [hδ0, hη_nn]
        have hx12 : x ≤ 1 / 2 := by dsimp only [x]; linarith only [hcoef']
        have h1pos : 0 < 1 - x := by linarith only [hx12]
        have hmr_x : (m : ℝ) / (r : ℝ) ≤ (1 / δ) * (1 - x)⁻¹ := hmr_ratio
        have hle := Real.log_le_log (div_pos hm_pos_r hr_pos_r) hmr_x
        rw [Real.log_mul (one_div_pos.mpr hδ0).ne' (inv_pos.mpr h1pos).ne',
          Real.log_div one_ne_zero hδ0.ne', Real.log_one, zero_sub, Real.log_inv] at hle
        have hneg := neg_log_one_sub_le hx0 hx12
        have hx2 : x + 2 * x ^ 2 ≤ 2 * x := by nlinarith only [hx0, hx12]
        have h2x : -Real.log δ + 2 * x = -Real.log δ + 2000 * δ + 4 * η := by dsimp only [x]; ring
        have hstep : Real.log ((m : ℝ) / (r : ℝ)) ≤ -Real.log δ + 2 * x := by
          linarith only [hle, hneg, hx2]
        exact hstep.trans (le_of_eq h2x)
      have hch_bound : Real.log ((m.choose r : ℕ) : ℝ) ≤
          (r : ℝ) * (-Real.log δ + 1 + 2000 * δ + 4 * (Δ / D)) := by
        calc Real.log ((m.choose r : ℕ) : ℝ)
            ≤ (r : ℝ) * (Real.log ((m : ℝ) / (r : ℝ)) + 1) := hch_log
          _ ≤ (r : ℝ) * (-Real.log δ + 2000 * δ + 4 * (Δ / D) + 1) := by gcongr
          _ = (r : ℝ) * (-Real.log δ + 1 + 2000 * δ + 4 * (Δ / D)) := by ring
      have hlogD' : Real.log D' = Real.log D + Real.log (1 - 3 * δ) :=
        Real.log_mul hD_pos.ne' h1m3.ne'
      have hneg3 : -Real.log (1 - 3 * δ) ≤ 3 * δ + 18 * δ ^ 2 := by
        have h := neg_log_one_sub_le (by linarith only [hδ0] : 0 ≤ 3 * δ) (by linarith only [hδ1] : 3 * δ ≤ 1 / 2)
        have hsq : 2 * (3 * δ) ^ 2 = 18 * δ ^ 2 := by ring
        linarith only [h, hsq]
      have hmr_cast : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hrm
      have hdrift : -((m : ℝ) - (r : ℝ)) * Real.log (1 - 3 * δ) - 3 * (r : ℝ) ≤
          (r : ℝ) * (6040 * δ + 12 * (Δ / D)) := by
        have hm_ge : 0 ≤ (m : ℝ) - (r : ℝ) := by linarith only [hmr_cast, Nat.cast_nonneg (α := ℝ) (m - r)]
        have h1' : -((m : ℝ) - (r : ℝ)) * Real.log (1 - 3 * δ) ≤ (m : ℝ) * (3 * δ + 18 * δ ^ 2) := by
          have hstep1 : ((m : ℝ) - (r : ℝ)) * (-Real.log (1 - 3 * δ)) ≤
              ((m : ℝ) - (r : ℝ)) * (3 * δ + 18 * δ ^ 2) :=
            mul_le_mul_of_nonneg_left hneg3 hm_ge
          have hstep2 : ((m : ℝ) - (r : ℝ)) * (3 * δ + 18 * δ ^ 2) ≤ (m : ℝ) * (3 * δ + 18 * δ ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [hr_pos_r]) (by positivity)
          linarith only [hstep1, hstep2]
        have h2' : (m : ℝ) * (3 * δ + 18 * δ ^ 2) - 3 * (r : ℝ) ≤
            (3018 * δ + 6 * (Δ / D)) * (δ * (m : ℝ)) := by
          have hid : (m : ℝ) * (3 * δ + 18 * δ ^ 2) -
              3 * (δ * (1 - 1000 * δ - 2 * (Δ / D)) * (m : ℝ)) =
              (3018 * δ + 6 * (Δ / D)) * (δ * (m : ℝ)) := by ring
          have h3r : 3 * (δ * (1 - 1000 * δ - 2 * (Δ / D)) * (m : ℝ)) ≤ 3 * (r : ℝ) :=
            mul_le_mul_of_nonneg_left hrlo (by norm_num)
          exact le_trans (sub_le_sub_left h3r _) (le_of_eq hid)
        have h3' : δ * (m : ℝ) ≤ 2 * (r : ℝ) := by linarith only [hr_ge_95]
        have h4' : 0 ≤ 3018 * δ + 6 * (Δ / D) :=
          add_nonneg (mul_nonneg (by norm_num) hδ0.le) (mul_nonneg (by norm_num) (div_nonneg hΔ0 hD_pos.le))
        have h5' : (3018 * δ + 6 * (Δ / D)) * (δ * (m : ℝ)) ≤
            (3018 * δ + 6 * (Δ / D)) * (2 * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left h3' h4'
        have h6' : (3018 * δ + 6 * (Δ / D)) * (2 * (r : ℝ)) ≤
            (r : ℝ) * (6040 * δ + 12 * (Δ / D)) := by
          have hid : (r : ℝ) * (6040 * δ + 12 * (Δ / D)) -
              (3018 * δ + 6 * (Δ / D)) * (2 * (r : ℝ)) = 4 * (r : ℝ) * δ := by ring
          have hpos : 0 ≤ 4 * (r : ℝ) * δ := by positivity
          exact sub_nonneg.mp (hid ▸ hpos)
        exact le_trans (sub_le_sub_right h1' _) (le_trans h2' (le_trans h5' h6'))
      have hrem_cast : ((rem + 1 : ℕ) : ℝ) = (rem : ℝ) + 1 := by push_cast; ring
      rw [hrem_cast]
      dsimp only [Φ_next] at hC_log
      rw [hmr_cast, hlogD'] at hC_log
      have herr_r : (r : ℝ) * (2048 * δ * Real.log (n : ℝ) + 8100 * δ + 20 * (Δ / D)) ≤
          (r : ℝ) * err_rate := by
        refine mul_le_mul_of_nonneg_left ?_ hr_pos_r.le
        set η : ℝ := Δ / D
        have hηle : η ≤ η_max := hη_le_max
        linarith only [herr, hηle]
      have h56 : 0 ≤ 56 * (r : ℝ) * δ :=
        mul_nonneg (mul_nonneg (by norm_num) hr_pos_r.le) hδ0.le
      have hcomb :
          (m : ℝ) * Real.log D - 3 * (m : ℝ) - (k : ℝ) * Real.log (n : ℝ) - (m : ℝ) * err_rate -
            ((rem : ℝ) + 1) * (3 * Real.log (n : ℝ) + 5) =
          ((((m : ℝ) - (r : ℝ)) * (Real.log D + Real.log (1 - 3 * δ)) - 3 * ((m : ℝ) - (r : ℝ)) -
            (k : ℝ) * Real.log (n : ℝ) - ((m : ℝ) - (r : ℝ)) * err_rate -
            (rem : ℝ) * (3 * Real.log (n : ℝ) + 5)) +
          ((r : ℝ) * (Real.log D - Real.log δ + 1 - 2048 * δ * Real.log (n : ℝ) - 4 * (Δ / D) - 4 * δ) -
            3 * Real.log (n : ℝ) - 5) -
          (r : ℝ) * (-Real.log δ + 1 + 2000 * δ + 4 * (Δ / D))) +
          ((-((m : ℝ) - (r : ℝ)) * Real.log (1 - 3 * δ) - 3 * (r : ℝ)) -
            (r : ℝ) * (6040 * δ + 12 * (Δ / D))) +
          ((r : ℝ) * (2048 * δ * Real.log (n : ℝ) + 8100 * δ + 20 * (Δ / D)) - (r : ℝ) * err_rate) -
          56 * (r : ℝ) * δ := by ring
      rw [hcomb]
      have hA : (-((m : ℝ) - (r : ℝ)) * Real.log (1 - 3 * δ) - 3 * (r : ℝ)) -
          (r : ℝ) * (6040 * δ + 12 * (Δ / D)) ≤ 0 := sub_nonpos.mpr hdrift
      have hE : (r : ℝ) * (2048 * δ * Real.log (n : ℝ) + 8100 * δ + 20 * (Δ / D)) -
          (r : ℝ) * err_rate ≤ 0 := sub_nonpos.mpr herr_r
      have hX : (((m : ℝ) - (r : ℝ)) * (Real.log D + Real.log (1 - 3 * δ)) - 3 * ((m : ℝ) - (r : ℝ)) -
            (k : ℝ) * Real.log (n : ℝ) - ((m : ℝ) - (r : ℝ)) * err_rate -
            (rem : ℝ) * (3 * Real.log (n : ℝ) + 5)) +
          ((r : ℝ) * (Real.log D - Real.log δ + 1 - 2048 * δ * Real.log (n : ℝ) - 4 * (Δ / D) - 4 * δ) -
            3 * Real.log (n : ℝ) - 5) -
          (r : ℝ) * (-Real.log δ + 1 + 2000 * δ + 4 * (Δ / D)) ≤
          Real.log ((goodMatchings k m AR AC AM AP).card : ℝ) := by
        have h1' : _ + _ ≤ Real.log (C : ℝ) + Real.log (#ℱ : ℝ) := add_le_add hC_log hℱlog
        have h2' : Real.log (C : ℝ) + Real.log (#ℱ : ℝ) - Real.log ((m.choose r : ℕ) : ℝ) ≤
            Real.log ((goodMatchings k m AR AC AM AP).card : ℝ) := by linarith only [hlog_dc]
        have h3' : Real.log (C : ℝ) + Real.log (#ℱ : ℝ) -
            (r : ℝ) * (-Real.log δ + 1 + 2000 * δ + 4 * (Δ / D)) ≤
            Real.log (C : ℝ) + Real.log (#ℱ : ℝ) - Real.log ((m.choose r : ℕ) : ℝ) :=
          sub_le_sub_left hch_bound _
        exact le_trans (sub_le_sub_right h1' _) (le_trans h3' h2')
      exact le_trans (sub_le_self _ h56)
        (by simpa only [add_zero] using add_le_add (add_le_add hX hA) hE)

private lemma natLog_poly_eventually_small (K : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * ((Nat.log 2 n : ℝ) ^ K) ≤ (n : ℝ) := by
  have hlim : Tendsto (fun x : ℝ ↦ x ^ K * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := max 1 (|C| / (Real.log 2) ^ K)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hev := (Metric.tendsto_nhds.mp hlim) (1 / B) (one_div_pos.mpr hB)
  rcases Filter.eventually_atTop.mp hev with ⟨X, hX⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (X / Real.log 2))
  filter_upwards [eventually_ge_atTop (max 2 (2 ^ M))] with n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn2M : 2 ^ M ≤ n := le_trans (le_max_right _ _) hn
  have hLM : M ≤ Nat.log 2 n := by
    have h1 := Nat.log_mono_right (b := 2) hn2M
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h1
  set L := Nat.log 2 n
  have hx_ge : X ≤ (L : ℝ) * Real.log 2 := by
    have hM1 : X / Real.log 2 < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
    have hM2 : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLM
    have hlt : X / Real.log 2 < (L : ℝ) := lt_of_lt_of_le hM1 hM2
    exact le_of_lt ((div_lt_iff₀ hlog2).mp hlt)
  have hball := hX ((L : ℝ) * Real.log 2) hx_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hball
  have hexp_le : Real.exp ((L : ℝ) * Real.log 2) ≤ (n : ℝ) := by
    have h2L : (2 : ℝ) ^ L ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hEq : Real.exp ((L : ℝ) * Real.log 2) = (2 : ℝ) ^ L := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    linarith
  have h1 : ((L : ℝ) * Real.log 2) ^ K ≤ (1 / B) * Real.exp ((L : ℝ) * Real.log 2) := by
    have := mul_le_mul_of_nonneg_right hball.le (Real.exp_pos ((L : ℝ) * Real.log 2)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  rw [mul_pow] at h1
  have hC_le : C ≤ B * (Real.log 2) ^ K := by
    have hB2 : |C| / (Real.log 2) ^ K ≤ B := le_max_right _ _
    have hmul := (div_le_iff₀ (pow_pos hlog2 K)).mp hB2
    exact le_trans (le_abs_self C) hmul
  calc C * (L : ℝ) ^ K
      ≤ (B * (Real.log 2) ^ K) * (L : ℝ) ^ K := mul_le_mul_of_nonneg_right hC_le (by positivity)
    _ = B * ((L : ℝ) ^ K * (Real.log 2) ^ K) := by ring
    _ ≤ B * ((1 / B) * Real.exp ((L : ℝ) * Real.log 2)) := mul_le_mul_of_nonneg_left h1 hB.le
    _ = Real.exp ((L : ℝ) * Real.log 2) := by field_simp [hB.ne']
    _ ≤ (n : ℝ) := hexp_le

private lemma final_log_bound {n s k m0 T_max L D_nat cnt : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hn16 : 16 ≤ n) (hL_eq : L = Nat.log 2 n)
    (hL_gt1000 : (1000 : ℝ) < (L : ℝ)) (hL_gt_eps : 200000 / ε < (L : ℝ))
    (hpolyn : (10 : ℝ) ^ 20 * (L : ℝ) ^ 300 ≤ (n : ℝ))
    (hs_le_real : (s : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 2)
    (hk_le_real : (k : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 8)
    (hs_le_n : s ≤ n) (hm0_eq : m0 = n - s)
    (hD0_ge : (n : ℝ) * (1 - 3 / (L : ℝ) ^ 2) ≤ (D_nat : ℝ))
    (hT_le : (T_max : ℝ) ≤ 9 * Real.log (L : ℝ) / (1 / (L : ℝ) ^ 32) + 1)
    (hcnt_log : (m0 : ℝ) * Real.log (D_nat : ℝ) - 3 * (m0 : ℝ) - (k : ℝ) * Real.log (n : ℝ) -
      (m0 : ℝ) * (2048 * (1 / (L : ℝ) ^ 32) * Real.log (n : ℝ) + 8100 * (1 / (L : ℝ) ^ 32) +
        20 * (702 / (L : ℝ) ^ 4)) -
      (T_max : ℝ) * (3 * Real.log (n : ℝ) + 5) ≤ Real.log (cnt : ℝ)) :
    -3 - ε ≤ Real.log (cnt : ℝ) / (n : ℝ) - Real.log (n : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith only [hL_gt1000]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogn_le : Real.log (n : ℝ) ≤ (L : ℝ) + 1 := by rw [hL_eq]; exact log_le_natLog_add_one n (by omega)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hL_pow_le : ∀ p ≤ 300, (L : ℝ) ^ p ≤ (L : ℝ) ^ 300 := fun p hp ↦
    pow_le_pow_right₀ (by linarith only [hL_gt1000] : (1 : ℝ) ≤ (L : ℝ)) hp
  have hlogD_ge : Real.log (n : ℝ) - 4 / (L : ℝ) ^ 2 ≤ Real.log (D_nat : ℝ) := by
    have h3L2 : 3 / (L : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (pow_pos hL_pos 2) (by norm_num)]; nlinarith only [hL_gt1000]
    have h1' := Real.log_le_log (mul_pos hn_pos (by linarith only [h3L2] : 0 < 1 - 3 / (L : ℝ) ^ 2)) hD0_ge
    rw [Real.log_mul hn_pos.ne' (by linarith only [h3L2])] at h1'
    have h2' := neg_log_one_sub_le (div_nonneg (by norm_num) (pow_nonneg hL_pos.le 2)) h3L2
    have h3' : 2 * (3 / (L : ℝ) ^ 2) ^ 2 ≤ 1 / (L : ℝ) ^ 2 := by
      have : (18 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_gt1000]
      calc 2 * (3 / (L : ℝ) ^ 2) ^ 2 = 18 / (L : ℝ) ^ 4 := by ring
        _ ≤ (L : ℝ) ^ 2 / (L : ℝ) ^ 4 := div_le_div_of_nonneg_right this (pow_nonneg hL_pos.le 4)
        _ = 1 / (L : ℝ) ^ 2 := by field_simp [hL_pos.ne']
    have h4' : 3 / (L : ℝ) ^ 2 + 1 / (L : ℝ) ^ 2 = 4 / (L : ℝ) ^ 2 := by ring
    linarith only [h1', h2', h3', h4']
  have hm0_cast : (m0 : ℝ) = (n : ℝ) - (s : ℝ) := by rw [hm0_eq]; exact Nat.cast_sub hs_le_n
  have hm0_le : (m0 : ℝ) ≤ (n : ℝ) := by rw [hm0_eq]; exact_mod_cast Nat.sub_le n s
  have hterm1 : (m0 : ℝ) * Real.log (D_nat : ℝ) / (n : ℝ) - Real.log (n : ℝ) ≥ -(ε / 5) := by
    have h1' : (m0 : ℝ) * Real.log (D_nat : ℝ) ≥
        ((n : ℝ) - (s : ℝ)) * (Real.log (n : ℝ) - 4 / (L : ℝ) ^ 2) := by
      rw [hm0_cast]
      have hm0_nn : 0 ≤ (n : ℝ) - (s : ℝ) := by
        have : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le_n
        linarith only [this]
      exact mul_le_mul_of_nonneg_left hlogD_ge hm0_nn
    have h2' : (s : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * (2 / (L : ℝ)) := by
      have hL1 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by linarith only [hL_gt1000]
      calc (s : ℝ) * Real.log (n : ℝ)
          ≤ ((n : ℝ) / (L : ℝ) ^ 2) * (2 * (L : ℝ)) :=
            mul_le_mul hs_le_real (le_trans hlogn_le hL1) hlogn_nn (div_nonneg hn_pos.le (pow_nonneg hL_pos.le 2))
        _ = (n : ℝ) * (2 / (L : ℝ)) := by field_simp [hL_pos.ne']
    have h3' : 4 / (L : ℝ) ^ 2 + 2 / (L : ℝ) ≤ ε / 5 := by
      have h4L : 4 / (L : ℝ) ^ 2 ≤ 1 / (L : ℝ) := by
        rw [div_le_div_iff₀ (pow_pos hL_pos 2) hL_pos]; nlinarith only [hL_gt1000]
      have h3L : 3 / (L : ℝ) ≤ ε / 5 := by
        rw [div_le_iff₀ hL_pos]
        have hgt : 200000 < (L : ℝ) * ε := (div_lt_iff₀ hε).mp hL_gt_eps
        linarith only [hgt]
      have hsumL : 1 / (L : ℝ) + 2 / (L : ℝ) = 3 / (L : ℝ) := by ring
      linarith only [h4L, h3L, hsumL]
    have h4' : (m0 : ℝ) * Real.log (D_nat : ℝ) ≥ (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * (ε / 5) := by
      have hs4 : 0 ≤ (s : ℝ) * (4 / (L : ℝ) ^ 2) := mul_nonneg (Nat.cast_nonneg s) (div_nonneg (by norm_num) (pow_nonneg hL_pos.le 2))
      nlinarith only [h1', h2', h3', hs4, hn_pos]
    have h5' := div_le_div_of_nonneg_right h4' hn_pos.le
    have hEq : ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * (ε / 5)) / (n : ℝ) =
        Real.log (n : ℝ) - ε / 5 := by field_simp [hn_pos.ne']
    linarith only [h5', hEq]
  have hterm2 : -3 * (m0 : ℝ) / (n : ℝ) ≥ -3 := by
    have h1' : 3 * (m0 : ℝ) / (n : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hn_pos]; linarith only [hm0_le]
    have hEq : -3 * (m0 : ℝ) / (n : ℝ) = -(3 * (m0 : ℝ) / (n : ℝ)) := by ring
    linarith only [h1', hEq]
  have hterm3 : (k : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ ε / 5 := by
    have hL1 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by linarith only [hL_gt1000]
    have hL8 : (L : ℝ) ≤ (L : ℝ) ^ 7 := by
      have := pow_le_pow_right₀ (by linarith only [hL_gt1000] : (1 : ℝ) ≤ (L : ℝ)) (by norm_num : 1 ≤ 7)
      simpa using this
    calc (k : ℝ) * Real.log (n : ℝ) / (n : ℝ)
        ≤ (((n : ℝ) / (L : ℝ) ^ 8) * (2 * (L : ℝ))) / (n : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul hk_le_real (by linarith only [hlogn_le, hL1]) hlogn_nn (div_nonneg hn_pos.le (pow_nonneg hL_pos.le 8)))
            hn_pos.le
      _ = 2 / (L : ℝ) ^ 7 := by field_simp [hn_pos.ne', hL_pos.ne']
      _ ≤ 2 / (L : ℝ) := div_le_div_of_nonneg_left (by norm_num) hL_pos hL8
      _ ≤ ε / 5 := by
        rw [div_le_iff₀ hL_pos]
        have hgt : 200000 < (L : ℝ) * ε := (div_lt_iff₀ hε).mp hL_gt_eps
        linarith only [hgt]
  set err_rate : ℝ := 2048 * (1 / (L : ℝ) ^ 32) * Real.log (n : ℝ) +
    8100 * (1 / (L : ℝ) ^ 32) + 20 * (702 / (L : ℝ) ^ 4)
  have hterm4 : (m0 : ℝ) * err_rate / (n : ℝ) ≤ ε / 5 := by
    have herr_le : err_rate ≤ 20000 / (L : ℝ) := by
      dsimp only [err_rate]
      have hL1 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by linarith only [hL_gt1000]
      have hL31 : (L : ℝ) ≤ (L : ℝ) ^ 31 := by
        have := pow_le_pow_right₀ (by linarith only [hL_gt1000] : (1 : ℝ) ≤ (L : ℝ)) (by norm_num : 1 ≤ 31)
        simpa using this
      have hL4 : (L : ℝ) ≤ (L : ℝ) ^ 4 := by
        have := pow_le_pow_right₀ (by linarith only [hL_gt1000] : (1 : ℝ) ≤ (L : ℝ)) (by norm_num : 1 ≤ 4)
        simpa using this
      have hpow32 : (L : ℝ) ^ 32 = (L : ℝ) * (L : ℝ) ^ 31 := pow_succ' (L : ℝ) 31
      have h1' : 2048 * (1 / (L : ℝ) ^ 32) * Real.log (n : ℝ) ≤ 4096 / (L : ℝ) := by
        have hEq1 : 2048 * (1 / (L : ℝ) ^ 32) * (2 * (L : ℝ)) = 4096 / (L : ℝ) ^ 31 := by
          rw [hpow32, mul_one_div, div_mul_eq_mul_div,
            show (2048 : ℝ) * (2 * (L : ℝ)) = (L : ℝ) * 4096 by ring,
            mul_div_mul_left _ _ hL_pos.ne']
        calc 2048 * (1 / (L : ℝ) ^ 32) * Real.log (n : ℝ)
            ≤ 2048 * (1 / (L : ℝ) ^ 32) * (2 * (L : ℝ)) := by
              have hnn : 0 ≤ 2048 * (1 / (L : ℝ) ^ 32) := mul_nonneg (by norm_num) (one_div_nonneg.mpr (pow_nonneg hL_pos.le 32))
              exact mul_le_mul_of_nonneg_left (by linarith only [hlogn_le, hL1]) hnn
          _ = 4096 / (L : ℝ) ^ 31 := hEq1
          _ ≤ 4096 / (L : ℝ) := div_le_div_of_nonneg_left (by norm_num) hL_pos hL31
      have h2' : 8100 * (1 / (L : ℝ) ^ 32) ≤ 10 / (L : ℝ) := by
        have h810 : (8100 : ℝ) ≤ 10 * (L : ℝ) ^ 31 := by
          have : (810 : ℝ) ≤ (L : ℝ) ^ 31 := le_trans (by linarith only [hL_gt1000]) hL31
          linarith only [this]
        calc 8100 * (1 / (L : ℝ) ^ 32)
            = 8100 / ((L : ℝ) * (L : ℝ) ^ 31) := by rw [mul_one_div, hpow32]
          _ ≤ (10 * (L : ℝ) ^ 31) / ((L : ℝ) * (L : ℝ) ^ 31) :=
              div_le_div_of_nonneg_right h810 (mul_nonneg hL_pos.le (pow_nonneg hL_pos.le 31))
          _ = 10 / (L : ℝ) := mul_div_mul_right 10 (L : ℝ) (pow_ne_zero 31 hL_pos.ne')
      have h3' : 20 * (702 / (L : ℝ) ^ 4) ≤ 14040 / (L : ℝ) := by
        have hEq : 20 * (702 / (L : ℝ) ^ 4) = 14040 / (L : ℝ) ^ 4 := by ring
        rw [hEq]
        exact div_le_div_of_nonneg_left (by norm_num) hL_pos hL4
      have hsum : 4096 / (L : ℝ) + 10 / (L : ℝ) + 14040 / (L : ℝ) ≤ 20000 / (L : ℝ) := by
        have hEq : 4096 / (L : ℝ) + 10 / (L : ℝ) + 14040 / (L : ℝ) = 18146 / (L : ℝ) := by ring
        rw [hEq]
        exact div_le_div_of_nonneg_right (by norm_num) hL_pos.le
      linarith only [h1', h2', h3', hsum]
    have herr_nn : 0 ≤ err_rate := by
      dsimp only [err_rate]
      have h1 : 0 ≤ 2048 * (1 / (L : ℝ) ^ 32) * Real.log (n : ℝ) :=
        mul_nonneg (mul_nonneg (by norm_num) (one_div_nonneg.mpr (pow_nonneg hL_pos.le 32))) hlogn_nn
      have h2 : 0 ≤ 8100 * (1 / (L : ℝ) ^ 32) :=
        mul_nonneg (by norm_num) (one_div_nonneg.mpr (pow_nonneg hL_pos.le 32))
      have h3 : 0 ≤ 20 * (702 / (L : ℝ) ^ 4) :=
        mul_nonneg (by norm_num) (div_nonneg (by norm_num) (pow_nonneg hL_pos.le 4))
      linarith only [h1, h2, h3]
    calc (m0 : ℝ) * err_rate / (n : ℝ)
        ≤ (n : ℝ) * err_rate / (n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm0_le herr_nn) hn_pos.le
      _ = err_rate := by field_simp [hn_pos.ne']
      _ ≤ 20000 / (L : ℝ) := herr_le
      _ ≤ ε / 5 := by
        rw [div_le_iff₀ hL_pos]
        have hgt : 200000 < (L : ℝ) * ε := (div_lt_iff₀ hε).mp hL_gt_eps
        linarith only [hgt]
  have hterm5 : (T_max : ℝ) * (3 * Real.log (n : ℝ) + 5) / (n : ℝ) ≤ ε / 5 := by
    have hlogL_le : Real.log (L : ℝ) ≤ (L : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos hL_pos) (by linarith only [])
    have hT_bound : (T_max : ℝ) ≤ 10 * (L : ℝ) ^ 33 := by
      have h1' : 9 * Real.log (L : ℝ) / (1 / (L : ℝ) ^ 32) ≤ 9 * (L : ℝ) ^ 33 := by
        rw [div_div_eq_mul_div, div_one]
        have h2 : 9 * Real.log (L : ℝ) * (L : ℝ) ^ 32 ≤ 9 * (L : ℝ) * (L : ℝ) ^ 32 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogL_le (by norm_num)) (pow_nonneg hL_pos.le 32)
        have h3 : 9 * (L : ℝ) * (L : ℝ) ^ 32 = 9 * (L : ℝ) ^ 33 := by rw [mul_assoc, ← pow_succ']
        linarith only [h2, h3]
      have h2' : (1 : ℝ) ≤ (L : ℝ) ^ 33 := one_le_pow₀ (by linarith only [hL_gt1000] : (1 : ℝ) ≤ (L : ℝ))
      linarith only [hT_le, h1', h2']
    have h3log : 3 * Real.log (n : ℝ) + 5 ≤ 4 * (L : ℝ) := by linarith only [hlogn_le, hL_gt1000]
    have hL35 : (L : ℝ) ^ 35 ≤ (L : ℝ) ^ 300 := hL_pow_le 35 (by norm_num)
    have hnum : (T_max : ℝ) * (3 * Real.log (n : ℝ) + 5) ≤ 40 * (L : ℝ) ^ 34 := by
      have hEq : (10 * (L : ℝ) ^ 33) * (4 * (L : ℝ)) = 40 * (L : ℝ) ^ 34 := by
        rw [show (10 * (L : ℝ) ^ 33) * (4 * (L : ℝ)) = 40 * ((L : ℝ) ^ 33 * (L : ℝ)) by ring, ← pow_succ]
      calc (T_max : ℝ) * (3 * Real.log (n : ℝ) + 5)
          ≤ (10 * (L : ℝ) ^ 33) * (4 * (L : ℝ)) :=
            mul_le_mul hT_bound h3log (by linarith only [hlogn_nn]) (mul_nonneg (by norm_num) (pow_nonneg hL_pos.le 33))
        _ = 40 * (L : ℝ) ^ 34 := hEq
    have hdiv : 40 * (L : ℝ) ^ 34 / (n : ℝ) ≤ 40 / (L : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hL_pos]
      have hEq : 40 * (L : ℝ) ^ 34 * (L : ℝ) = 40 * (L : ℝ) ^ 35 := by rw [mul_assoc, ← pow_succ]
      rw [hEq]
      nlinarith only [hpolyn, hL35, pow_nonneg hL_pos.le 300]
    have h40 : 40 / (L : ℝ) ≤ ε / 5 := by
      rw [div_le_iff₀ hL_pos]
      have hgt : 200000 < (L : ℝ) * ε := (div_lt_iff₀ hε).mp hL_gt_eps
      linarith only [hgt]
    calc (T_max : ℝ) * (3 * Real.log (n : ℝ) + 5) / (n : ℝ)
        ≤ 40 * (L : ℝ) ^ 34 / (n : ℝ) := div_le_div_of_nonneg_right hnum hn_pos.le
      _ ≤ 40 / (L : ℝ) := hdiv
      _ ≤ ε / 5 := h40
  have hdiv_all := div_le_div_of_nonneg_right hcnt_log hn_pos.le
  have hEq : ((m0 : ℝ) * Real.log (D_nat : ℝ) - 3 * (m0 : ℝ) - (k : ℝ) * Real.log (n : ℝ) -
      (m0 : ℝ) * err_rate - (T_max : ℝ) * (3 * Real.log (n : ℝ) + 5)) / (n : ℝ) =
      (m0 : ℝ) * Real.log (D_nat : ℝ) / (n : ℝ) - 3 * (m0 : ℝ) / (n : ℝ) -
      (k : ℝ) * Real.log (n : ℝ) / (n : ℝ) - (m0 : ℝ) * err_rate / (n : ℝ) -
      (T_max : ℝ) * (3 * Real.log (n : ℝ) + 5) / (n : ℝ) := by ring
  have hneg : -3 * (m0 : ℝ) / (n : ℝ) = -(3 * (m0 : ℝ) / (n : ℝ)) := by ring
  linarith only [hdiv_all, hEq, hneg, hterm1, hterm2, hterm3, hterm4, hterm5, hε]

theorem iterate : LowerDegree → UpperDegree → Extract → RawCount := by
  intro h1 h2 h3 ε hε
  obtain ⟨L0, hL0⟩ := exists_nat_gt (max 1000 (200000 / ε))
  have hmod : ∀ᶠ n : ℕ in toroidalDegrees, n % 6 = 1 ∨ n % 6 = 5 :=
    Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h ↦ h)
  have hge : ∀ᶠ n : ℕ in toroidalDegrees, max 16 (2 ^ L0) ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (eventually_ge_atTop (max 16 (2 ^ L0)))
  have hpoly : ∀ᶠ n : ℕ in toroidalDegrees,
      (10 : ℝ) ^ 20 * ((Nat.log 2 n : ℝ) ^ 300) ≤ (n : ℝ) :=
    Filter.Eventually.filter_mono inf_le_left (natLog_poly_eventually_small 300 ((10 : ℝ) ^ 20))
  filter_upwards [hmod, hge, hpoly] with n hmodn hgn hpolyn
  dsimp only
  set L := Nat.log 2 n
  set s := n / L ^ 2
  set k := n / L ^ 8
  set Δ_nat := n / L ^ 40
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hgn
  have hn2L0 : 2 ^ L0 ≤ n := le_trans (le_max_right _ _) hgn
  have hL_ge_L0 : L0 ≤ L := by
    have h1' := Nat.log_mono_right (b := 2) hn2L0
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h1'
  have hL_gt1000 : (1000 : ℝ) < (L : ℝ) := by
    have : (1000 : ℝ) < (L0 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hL0
    have : (L0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge_L0
    linarith
  have hL_gt_eps : 200000 / ε < (L : ℝ) := by
    have : 200000 / ε < (L0 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hL0
    have : (L0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge_L0
    linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hodd : Odd n := by
    rcases hmodn with h | h <;> exact ⟨n / 2, by omega⟩
  intro AR AC AM AP D_nat hpre
  rcases hpre with ⟨hARs, hACs, hAMs, hAPs, hDlo_nat, hDhi_nat, hdegR, hdegC, hdegM, hdegP⟩
  have hs_le_real : (s : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 2 := by
    have hmul : s * L ^ 2 ≤ n := Nat.div_mul_le_self n (L ^ 2)
    have hmul_r : (s : ℝ) * (L : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hmul
    exact (le_div_iff₀ (by positivity)).mpr hmul_r
  have hk_le_real : (k : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 8 := by
    have hmul : k * L ^ 8 ≤ n := Nat.div_mul_le_self n (L ^ 8)
    have hmul_r : (k : ℝ) * (L : ℝ) ^ 8 ≤ (n : ℝ) := by exact_mod_cast hmul
    exact (le_div_iff₀ (by positivity)).mpr hmul_r
  have hΔ_le_real : (Δ_nat : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 40 := by
    have hmul : Δ_nat * L ^ 40 ≤ n := Nat.div_mul_le_self n (L ^ 40)
    have hmul_r : (Δ_nat : ℝ) * (L : ℝ) ^ 40 ≤ (n : ℝ) := by exact_mod_cast hmul
    exact (le_div_iff₀ (by positivity)).mpr hmul_r
  have hL_pow_le : ∀ p ≤ 300, (L : ℝ) ^ p ≤ (L : ℝ) ^ 300 := fun p hp ↦
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (L : ℝ)) hp
  have hs_le_n : 6 * s ≤ n := by
    have : (6 : ℝ) * (s : ℝ) ≤ (n : ℝ) := by
      have h1' : (6 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
      have h2' := mul_le_mul_of_nonneg_left hs_le_real (by norm_num : (0 : ℝ) ≤ 6)
      have h3' : 6 * ((n : ℝ) / (L : ℝ) ^ 2) ≤ (n : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith
    exact_mod_cast this
  have hD0_ge : (n : ℝ) * (1 - 3 / (L : ℝ) ^ 2) ≤ (D_nat : ℝ) := by
    have h3s_le : 3 * s ≤ n := le_trans (Nat.mul_le_mul_right s (by norm_num : 3 ≤ 6)) hs_le_n
    have h1' : (n : ℝ) - 3 * (s : ℝ) ≤ (D_nat : ℝ) := by
      have : ((n - 3 * s : ℕ) : ℝ) ≤ (D_nat : ℝ) := by exact_mod_cast hDlo_nat
      rw [Nat.cast_sub h3s_le] at this
      push_cast at this
      exact this
    have h2' : 3 * (s : ℝ) ≤ (n : ℝ) * (3 / (L : ℝ) ^ 2) := by
      calc 3 * (s : ℝ) ≤ 3 * ((n : ℝ) / (L : ℝ) ^ 2) := by linarith
        _ = (n : ℝ) * (3 / (L : ℝ) ^ 2) := by ring
    linarith
  have hD0_ge_half : (n : ℝ) / 2 ≤ (D_nat : ℝ) := by
    have h1' : 3 / (L : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hL_gt1000]
    nlinarith only [hD0_ge, h1', hn_pos]
  have hD0_pos : (0 : ℝ) < (D_nat : ℝ) := by linarith only [hD0_ge_half, hn_pos]
  have hD0_le : (D_nat : ℝ) ≤ (n : ℝ) := by exact_mod_cast hDhi_nat
  have hk_ge_half : (n : ℝ) / (2 * (L : ℝ) ^ 8) ≤ (k : ℝ) := by
    have hL8_pos : 0 < L ^ 8 := pow_pos (Nat.cast_pos.mp hL_pos) 8
    have hlt : n < (k + 1) * L ^ 8 := by
      have h := Nat.lt_div_mul_add (a := n) (b := L ^ 8) hL8_pos
      rw [add_mul, one_mul]
      exact h
    have hlt_r : (n : ℝ) < ((k : ℝ) + 1) * (L : ℝ) ^ 8 := by exact_mod_cast hlt
    have hL8 : (L : ℝ) ^ 8 ≤ (L : ℝ) ^ 300 := hL_pow_le 8 (by norm_num)
    have hn_big : 2 * (L : ℝ) ^ 8 ≤ (n : ℝ) := by
      nlinarith only [hpolyn, hL8, show (0 : ℝ) ≤ (L : ℝ) ^ 300 by positivity]
    have hdiv : (n : ℝ) / (L : ℝ) ^ 8 - 1 ≤ (k : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) ^ 8)).mpr hlt_r
      linarith only [this]
    have hhalf : (n : ℝ) / (2 * (L : ℝ) ^ 8) ≤ (n : ℝ) / (L : ℝ) ^ 8 - 1 := by
      rw [le_sub_iff_add_le, div_eq_mul_inv, div_eq_mul_inv]
      have h1' : (n : ℝ) / (L : ℝ) ^ 8 ≥ 2 := by
        rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith only [hn_big]
      have hEq : (n : ℝ) * (2 * (L : ℝ) ^ 8)⁻¹ = (1 / 2) * ((n : ℝ) * ((L : ℝ) ^ 8)⁻¹) := by ring
      rw [hEq]
      rw [div_eq_mul_inv] at h1'
      linarith only [h1']
    linarith only [hdiv, hhalf]
  set δ : ℝ := 1 / (L : ℝ) ^ 32
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 100000 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hL2 : (100000 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_gt1000]
    have h232 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 32 := pow_le_pow_right₀ (by linarith only [hL_gt1000]) (by norm_num)
    linarith only [hL2, h232]
  set T_max : ℕ := Nat.ceil (9 * Real.log (L : ℝ) / δ)
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  have hlogL_ge6 : (6 : ℝ) ≤ Real.log (L : ℝ) := by
    have h1' : Real.exp 6 ≤ (1000 : ℝ) := by
      have h2' : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have h3' : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3']
      calc (Real.exp 1) ^ 6 ≤ (3 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le h2' 6
        _ = 729 := by norm_num
        _ ≤ 1000 := by norm_num
    have h4' := Real.log_le_log (Real.exp_pos 6) (le_trans h1' hL_gt1000.le)
    rwa [Real.log_exp] at h4'
  have hT_ge : 9 * Real.log (L : ℝ) / δ ≤ (T_max : ℝ) := Nat.le_ceil _
  have hT_le : (T_max : ℝ) ≤ 9 * Real.log (L : ℝ) / δ + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hδT_ge : 9 * Real.log (L : ℝ) ≤ δ * (T_max : ℝ) := by
    have := mul_le_mul_of_nonneg_left hT_ge hδ0.le
    rwa [mul_div_cancel₀ _ hδ0.ne'] at this
  have hδT_le : δ * (T_max : ℝ) ≤ 9 * Real.log (L : ℝ) + δ := by
    have := mul_le_mul_of_nonneg_left hT_le hδ0.le
    rw [mul_add, mul_div_cancel₀ _ hδ0.ne', mul_one] at this
    exact this
  set η0 : ℝ := 2 / (L : ℝ) ^ 40
  set η_max : ℝ := 702 / (L : ℝ) ^ 4
  have hη0_nn : 0 ≤ η0 := by positivity
  have hη_max_le : η_max ≤ 1 / 100 := by
    dsimp only [η_max]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1000 : ℝ) ^ 4 ≤ (L : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hL_gt1000.le 4
    linarith
  have hη_growth : ∀ j ≤ T_max, (η0 + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) ^ j ≤ η_max := by
    intro j hj
    have hpow1 : (1 + (304 / 100 : ℝ) * δ) ^ j ≤ Real.exp ((304 / 100 : ℝ) * δ * (j : ℝ)) := by
      have h1' : 1 + (304 / 100 : ℝ) * δ ≤ Real.exp ((304 / 100 : ℝ) * δ) := by
        linarith [Real.add_one_le_exp ((304 / 100 : ℝ) * δ)]
      calc (1 + (304 / 100 : ℝ) * δ) ^ j
          ≤ (Real.exp ((304 / 100 : ℝ) * δ)) ^ j := pow_le_pow_left₀ (by positivity) h1' j
        _ = Real.exp ((j : ℝ) * ((304 / 100 : ℝ) * δ)) := (Real.exp_nat_mul _ j).symm
        _ = Real.exp ((304 / 100 : ℝ) * δ * (j : ℝ)) := by ring_nf
    have hj_r : (j : ℝ) ≤ (T_max : ℝ) := by exact_mod_cast hj
    have hexp_le : Real.exp ((304 / 100 : ℝ) * δ * (j : ℝ)) ≤ (L : ℝ) ^ 28 := by
      have harg : (304 / 100 : ℝ) * δ * (j : ℝ) ≤ 28 * Real.log (L : ℝ) := by
        nlinarith only [hδT_le, hδ1, hlogL_ge6, hj_r, hδ0]
      calc Real.exp ((304 / 100 : ℝ) * δ * (j : ℝ))
          ≤ Real.exp (28 * Real.log (L : ℝ)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log (L : ℝ))) ^ 28 := by rw [← Real.exp_nat_mul]; norm_num
        _ = (L : ℝ) ^ 28 := by rw [Real.exp_log hL_pos]
    have hsum_le : η0 + 700 * δ ≤ 702 / (L : ℝ) ^ 32 := by
      dsimp only [η0, δ]
      have hL32_40 : (L : ℝ) ^ 32 ≤ (L : ℝ) ^ 40 :=
        pow_le_pow_right₀ (by linarith only [hL_gt1000]) (by norm_num)
      have h1' : 2 / (L : ℝ) ^ 40 ≤ 2 / (L : ℝ) ^ 32 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hL32_40
      have h2' : 2 / (L : ℝ) ^ 32 + 700 * (1 / (L : ℝ) ^ 32) = 702 / (L : ℝ) ^ 32 := by ring
      linarith only [h1', h2']
    calc (η0 + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) ^ j
        ≤ (702 / (L : ℝ) ^ 32) * (L : ℝ) ^ 28 :=
          mul_le_mul hsum_le (le_trans hpow1 hexp_le) (by positivity) (by positivity)
      _ = 702 / (L : ℝ) ^ 4 := by field_simp [hL_pos.ne']
  have hconc_all : ∀ j ≤ T_max,
      (10 : ℝ) ^ 12 * (n : ℝ) ≤ δ ^ 6 * ((D_nat : ℝ) * (1 - 3 * δ) ^ j) ^ 2 := by
    intro j hj
    have hj_r : (j : ℝ) ≤ (T_max : ℝ) := by exact_mod_cast hj
    have h1m3 : 0 < 1 - 3 * δ := by linarith only [hδ1]
    have hneg3 : -Real.log (1 - 3 * δ) ≤ 3 * δ + 18 * δ ^ 2 := by
      have h := neg_log_one_sub_le (by linarith only [hδ0] : 0 ≤ 3 * δ) (by linarith only [hδ1] : 3 * δ ≤ 1 / 2)
      have hsq : 2 * (3 * δ) ^ 2 = 18 * δ ^ 2 := by ring
      linarith only [h, hsq]
    have hpow_ge : 1 / (L : ℝ) ^ 28 ≤ (1 - 3 * δ) ^ j := by
      have hlog_pow : Real.log ((1 - 3 * δ) ^ j) ≥ -28 * Real.log (L : ℝ) := by
        rw [Real.log_pow]
        have h1' : (j : ℝ) * Real.log (1 - 3 * δ) ≥ -(j : ℝ) * (3 * δ + 18 * δ ^ 2) := by
          nlinarith only [hneg3, show (0 : ℝ) ≤ (j : ℝ) from Nat.cast_nonneg j]
        have hδj : δ * (j : ℝ) ≤ 9 * Real.log (L : ℝ) + δ := by nlinarith only [hδT_le, hj_r, hδ0]
        have h2' : (j : ℝ) * (3 * δ + 18 * δ ^ 2) ≤ 28 * Real.log (L : ℝ) := by
          nlinarith only [hδj, hδ0, hδ1, hlogL_ge6]
        linarith only [h1', h2']
      have hexp := Real.exp_le_exp.mpr hlog_pow
      rw [Real.exp_log (pow_pos h1m3 j)] at hexp
      have hEq : Real.exp (-28 * Real.log (L : ℝ)) = 1 / (L : ℝ) ^ 28 := by
        rw [neg_mul, Real.exp_neg, show (28 : ℝ) = ((28 : ℕ) : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hL_pos, one_div]
      linarith only [hexp, hEq]
    have hDj_ge : (n : ℝ) / (2 * (L : ℝ) ^ 28) ≤ (D_nat : ℝ) * (1 - 3 * δ) ^ j := by
      calc (n : ℝ) / (2 * (L : ℝ) ^ 28)
          = ((n : ℝ) / 2) * (1 / (L : ℝ) ^ 28) := by ring
        _ ≤ (D_nat : ℝ) * (1 - 3 * δ) ^ j :=
          mul_le_mul hD0_ge_half hpow_ge (by positivity) hD0_pos.le
    have hsq : ((n : ℝ) / (2 * (L : ℝ) ^ 28)) ^ 2 ≤ ((D_nat : ℝ) * (1 - 3 * δ) ^ j) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hDj_ge 2
    have hδ6 : δ ^ 6 = 1 / (L : ℝ) ^ 192 := by dsimp only [δ]; ring
    have hL248 : (L : ℝ) ^ 248 ≤ (L : ℝ) ^ 300 := hL_pow_le 248 (by norm_num)
    have h1' : (10 : ℝ) ^ 12 * (n : ℝ) ≤ (1 / (L : ℝ) ^ 192) * ((n : ℝ) / (2 * (L : ℝ) ^ 28)) ^ 2 := by
      have hEq : (1 / (L : ℝ) ^ 192) * ((n : ℝ) / (2 * (L : ℝ) ^ 28)) ^ 2 =
          (n : ℝ) ^ 2 / (4 * (L : ℝ) ^ 248) := by ring
      rw [hEq, le_div_iff₀ (by positivity)]
      have hbound : (10 : ℝ) ^ 12 * (4 * (L : ℝ) ^ 248) ≤ (n : ℝ) := by
        nlinarith only [hpolyn, hL248, show (0 : ℝ) ≤ (L : ℝ) ^ 300 by positivity]
      nlinarith only [hbound, hn_pos]
    calc (10 : ℝ) ^ 12 * (n : ℝ)
        ≤ δ ^ 6 * ((n : ℝ) / (2 * (L : ℝ) ^ 28)) ^ 2 := by rw [hδ6]; exact h1'
      _ ≤ δ ^ 6 * ((D_nat : ℝ) * (1 - 3 * δ) ^ j) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
  set m0 := n - s
  have hm_end : (m0 : ℝ) * (1 - (95 / 100 : ℝ) * δ) ^ T_max ≤ (k : ℝ) := by
    have h1' : 1 - (95 / 100 : ℝ) * δ ≤ Real.exp (-((95 / 100 : ℝ) * δ)) := by
      linarith only [Real.add_one_le_exp (-((95 / 100 : ℝ) * δ))]
    have hpow : (1 - (95 / 100 : ℝ) * δ) ^ T_max ≤ Real.exp (-((95 / 100 : ℝ) * (δ * (T_max : ℝ)))) := by
      calc (1 - (95 / 100 : ℝ) * δ) ^ T_max
          ≤ (Real.exp (-((95 / 100 : ℝ) * δ))) ^ T_max :=
            pow_le_pow_left₀ (by linarith only [hδ1]) h1' T_max
        _ = Real.exp ((T_max : ℝ) * (-((95 / 100 : ℝ) * δ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((95 / 100 : ℝ) * (δ * (T_max : ℝ)))) := by ring_nf
    have hlog2_le : Real.log 2 ≤ (55 / 100 : ℝ) * Real.log (L : ℝ) := by
      have : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have h := Real.log_le_log (by norm_num) h2e
        rwa [Real.log_exp] at h
      linarith only [this, hlogL_ge6]
    have harg : -((95 / 100 : ℝ) * (δ * (T_max : ℝ))) ≤ -(8 * Real.log (L : ℝ) + Real.log 2) := by
      linarith only [hδT_ge, hlog2_le]
    have hexp : Real.exp (-((95 / 100 : ℝ) * (δ * (T_max : ℝ)))) ≤ 1 / (2 * (L : ℝ) ^ 8) := by
      have h8 : Real.exp (8 * Real.log (L : ℝ)) = (L : ℝ) ^ 8 := by
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hL_pos]
      calc Real.exp (-((95 / 100 : ℝ) * (δ * (T_max : ℝ))))
          ≤ Real.exp (-(8 * Real.log (L : ℝ) + Real.log 2)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (8 * Real.log (L : ℝ)) * Real.exp (Real.log 2))⁻¹ := by
          rw [Real.exp_neg, Real.exp_add]
        _ = 1 / (2 * (L : ℝ) ^ 8) := by
          rw [h8, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div, mul_comm]
    have hm0_le : (m0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n s
    calc (m0 : ℝ) * (1 - (95 / 100 : ℝ) * δ) ^ T_max
        ≤ (n : ℝ) * (1 / (2 * (L : ℝ) ^ 8)) :=
          mul_le_mul hm0_le (le_trans hpow hexp) (pow_nonneg (by linarith only [hδ1]) T_max) hn_pos.le
      _ = (n : ℝ) / (2 * (L : ℝ) ^ 8) := by ring
      _ ≤ (k : ℝ) := hk_ge_half
  have hr_pos : 1 ≤ δ * (95 / 100 : ℝ) * (k : ℝ) := by
    have hL40 : (L : ℝ) ^ 40 ≤ (L : ℝ) ^ 300 := hL_pow_le 40 (by norm_num)
    have h1' : 1 ≤ δ * (95 / 100 : ℝ) * ((n : ℝ) / (2 * (L : ℝ) ^ 8)) := by
      dsimp only [δ]
      have hEq : 1 / (L : ℝ) ^ 32 * (95 / 100 : ℝ) * ((n : ℝ) / (2 * (L : ℝ) ^ 8)) =
          (95 / 200 : ℝ) * (n : ℝ) / (L : ℝ) ^ 40 := by ring
      rw [hEq, one_le_div (pow_pos hL_pos 40)]
      nlinarith only [hpolyn, hL40, pow_nonneg hL_pos.le 300]
    calc (1 : ℝ) ≤ δ * (95 / 100 : ℝ) * ((n : ℝ) / (2 * (L : ℝ) ^ 8)) := h1'
      _ ≤ δ * (95 / 100 : ℝ) * (k : ℝ) := by gcongr
  set err_rate : ℝ := 2048 * δ * Real.log (n : ℝ) + 8100 * δ + 20 * η_max
  have hAR0 : AR.card + m0 = n := by omega
  have hAC0 : AC.card + m0 = n := by omega
  have hAM0 : AM.card + m0 = n := by omega
  have hAP0 : AP.card + m0 = n := by omega
  have hη0_init : (Δ_nat : ℝ) / ((D_nat : ℝ) * (1 - 3 * δ) ^ (T_max - T_max)) + 700 * δ ≤
      (η0 + 700 * δ) * (1 + (304 / 100 : ℝ) * δ) ^ (T_max - T_max) := by
    rw [Nat.sub_self, pow_zero, pow_zero, mul_one, mul_one]
    have h1' : (Δ_nat : ℝ) / (D_nat : ℝ) ≤ η0 := by
      dsimp only [η0]
      rw [div_le_div_iff₀ hD0_pos (pow_pos hL_pos 40)]
      calc (Δ_nat : ℝ) * (L : ℝ) ^ 40 ≤ (n : ℝ) :=
            (le_div_iff₀ (pow_pos hL_pos 40)).mp hΔ_le_real
        _ ≤ 2 * (D_nat : ℝ) := by linarith only [hD0_ge_half]
    linarith only [h1']
  have hlo0 : DegLo AR AC AM AP ((D_nat : ℝ) * (1 - 3 * δ) ^ (T_max - T_max) - (Δ_nat : ℝ)) := by
    rw [Nat.sub_self, pow_zero, mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr
      have h' : (D_nat : ℝ) ≤ (((univ.filter fun c : Fin n ↦ av AR AC AM AP (r, c)).card + Δ_nat : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert (hdegR r hr).1 using 2)
      rw [Nat.cast_add] at h'
      linarith only [h']
    · intro c hc
      have h' : (D_nat : ℝ) ≤ (((univ.filter fun r : Fin n ↦ av AR AC AM AP (r, c)).card + Δ_nat : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert (hdegC c hc).1 using 2)
      rw [Nat.cast_add] at h'
      linarith only [h']
    · intro m hm
      have h' : (D_nat : ℝ) ≤ (((univ.filter fun p : Fin n × Fin n ↦ av AR AC AM AP p ∧ dm p = m).card + Δ_nat : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert (hdegM m hm).1 using 2)
      rw [Nat.cast_add] at h'
      linarith only [h']
    · intro u hu
      have h' : (D_nat : ℝ) ≤ (((univ.filter fun p : Fin n × Fin n ↦ av AR AC AM AP p ∧ dp p = u).card + Δ_nat : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert (hdegP u hu).1 using 2)
      rw [Nat.cast_add] at h'
      linarith only [h']
  have hhi0 : DegHi AR AC AM AP ((D_nat : ℝ) * (1 - 3 * δ) ^ (T_max - T_max) + (Δ_nat : ℝ)) := by
    rw [Nat.sub_self, pow_zero, mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr
      have h' : (((univ.filter fun c : Fin n ↦ av AR AC AM AP (r, c)).card : ℕ) : ℝ) ≤ ((D_nat + Δ_nat : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert (hdegR r hr).2 using 1)
      rwa [Nat.cast_add] at h'
    · intro c hc
      have h' : (((univ.filter fun r : Fin n ↦ av AR AC AM AP (r, c)).card : ℕ) : ℝ) ≤ ((D_nat + Δ_nat : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert (hdegC c hc).2 using 1)
      rwa [Nat.cast_add] at h'
    · intro m hm
      have h' : (((univ.filter fun p : Fin n × Fin n ↦ av AR AC AM AP p ∧ dm p = m).card : ℕ) : ℝ) ≤ ((D_nat + Δ_nat : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert (hdegM m hm).2 using 1)
      rwa [Nat.cast_add] at h'
    · intro u hu
      have h' : (((univ.filter fun p : Fin n × Fin n ↦ av AR AC AM AP p ∧ dp p = u).card : ℕ) : ℝ) ≤ ((D_nat + Δ_nat : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by convert (hdegP u hu).2 using 1)
      rwa [Nat.cast_add] at h'
  have hres := nibble_induction h1 h2 h3 hodd (by omega : 2 ≤ n) hδ0 hδ1 hη0_nn hη_max_le
    hη_growth hD0_pos hD0_le hconc_all hm_end hr_pos (le_refl err_rate)
    T_max (le_refl T_max) AR AC AM AP m0 (Δ_nat : ℝ) hAR0 hAC0 hAM0 hAP0 (Nat.cast_nonneg _)
    hη0_init (by rw [Nat.sub_self, pow_zero, mul_one]) hlo0 hhi0
  rw [Nat.sub_self, pow_zero, mul_one] at hres
  rcases hres with ⟨hcnt_pos, hcnt_log⟩
  have hcard_eq : Nat.card { M : Finset (Fin n × Fin n) //
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧
        ((p.2.val : ZMod n) - (p.1.val : ZMod n)) ≠ ((q.2.val : ZMod n) - (q.1.val : ZMod n)) ∧
        ((p.2.val : ZMod n) + (p.1.val : ZMod n)) ≠ ((q.2.val : ZMod n) + (q.1.val : ZMod n))) ∧
      (∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧
        ((p.2.val : ZMod n) - (p.1.val : ZMod n)) ∉ AM ∧
        ((p.2.val : ZMod n) + (p.1.val : ZMod n)) ∉ AP) ∧
      n ≤ M.card + s + k } = (goodMatchings k m0 AR AC AM AP).card := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    unfold goodMatchings
    dsimp only [av, dm, dp]
    congr 1
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hm1, hm2, hm3⟩; exact ⟨hm1, hm2, by omega⟩
    · rintro ⟨hm1, hm2, hm3⟩; exact ⟨hm1, hm2, by omega⟩
  rw [hcard_eq]
  refine ⟨hcnt_pos, ?_⟩
  exact final_log_bound hε hn16 rfl hL_gt1000 hL_gt_eps hpolyn hs_le_real hk_le_real
    (by omega) rfl hD0_ge hT_le hcnt_log

end Nibble

section
-- Credit: @bigdegenenergy

namespace LowerTail

open Finset
open scoped BigOperators

private def weight {ι : Type*} (E S : Finset ι) (p : ℝ) : ℝ :=
  p ^ S.card * (1 - p) ^ (E.card - S.card)

-- The exponential moment factors over the independent Bernoulli choices.
private theorem tail {ι : Type*} [DecidableEq ι] (E : Finset ι) (a : ι → ℝ)
    (B : Finset (Finset ι)) (hB : B ⊆ E.powerset) (n D δ : ℝ)
    (hn : 0 < n) (hD : 0 < D) (hδ : 0 < δ) (hδmax : δ ≤ 1 / 10000)
    (hp : δ / D ≤ 1) (hscale : 64 * n ≤ δ ^ 6 * D ^ 2)
    (ha : ∀ e ∈ E, 0 ≤ a e ∧ a e ≤ 4)
    (hmean : (δ / D) * (∑ e ∈ E, a e) ≤ 4 * δ * D)
    (hbad : ∀ S ∈ B, (δ / D) * (∑ e ∈ E, a e) + 1000 * δ ^ 2 * D ≤ ∑ e ∈ S, a e) :
    ∑ S ∈ B, weight E S (δ / D) ≤ 1 / (32 * n) := by
  classical
  let p := δ / D
  let μ := p * ∑ e ∈ E, a e
  let T := μ + 1000 * δ ^ 2 * D
  let x := δ ^ 3 * D
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp
  have hw (S : Finset ι) : 0 ≤ weight E S p := by unfold weight; positivity
  have hprod :
      (∑ S ∈ E.powerset, weight E S p * Real.exp (δ * ∑ e ∈ S, a e)) =
      ∏ e ∈ E, (p * Real.exp (δ * a e) + (1 - p)) := by
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS), ← Real.exp_sum, ← Finset.mul_sum]
    unfold weight
    ring
  have hfactor (e : ι) (he : e ∈ E) :
      p * Real.exp (δ * a e) + (1 - p) ≤ Real.exp (p * (δ + 4 * δ ^ 2) * a e) := by
    obtain ⟨h0, h4⟩ := ha e he
    have hz : 0 ≤ δ * a e := by positivity
    have hz1 : δ * a e ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h4 hδ.le]
    have habs : |δ * a e| ≤ 1 := by simpa only [abs_of_nonneg hz] using hz1
    have hex := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2
    have hsq : (δ * a e) ^ 2 ≤ 4 * δ ^ 2 * a e := by
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ δ ^ 2 * a e from by positivity)
        (sub_nonpos.mpr h4)]
    have hb : Real.exp (δ * a e) ≤ 1 + (δ + 4 * δ ^ 2) * a e := by nlinarith only [hex, hsq]
    calc
      _ ≤ 1 + p * (δ + 4 * δ ^ 2) * a e := by
        nlinarith only [mul_le_mul_of_nonneg_left hb hp0]
      _ ≤ _ := by linarith only [Real.add_one_le_exp (p * (δ + 4 * δ ^ 2) * a e)]
  have hmgf :
      (∑ S ∈ E.powerset, weight E S p * Real.exp (δ * ∑ e ∈ S, a e)) ≤
      Real.exp ((δ + 4 * δ ^ 2) * μ) := by
    rw [hprod]
    have heq : (δ + 4 * δ ^ 2) * μ = ∑ e ∈ E, p * (δ + 4 * δ ^ 2) * a e := by
      unfold μ
      rw [← mul_assoc, mul_comm (δ + 4 * δ ^ 2) p, Finset.mul_sum]
    rw [heq, Real.exp_sum]
    exact Finset.prod_le_prod (fun e _ ↦ add_nonneg (mul_nonneg hp0 (Real.exp_pos _).le) hq0) hfactor
  have hgap : (δ + 4 * δ ^ 2) * μ ≤ δ * T - x := by
    have h := mul_le_mul_of_nonneg_left (show μ ≤ 4 * δ * D from hmean)
      (show 0 ≤ 4 * δ ^ 2 from by positivity)
    dsimp [T, x]
    nlinarith only [h, show 0 ≤ δ ^ 3 * D from by positivity]
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxt : 32 * n ≤ Real.exp x := by
    have hq := Real.quadratic_le_exp_of_nonneg hx
    have hxeq : x ^ 2 = δ ^ 6 * D ^ 2 := by dsimp [x]; ring
    rw [← hxeq] at hscale
    linarith only [hq, hscale, hx]
  calc
    (∑ S ∈ B, weight E S p) =
        Real.exp (-(δ * T)) * ∑ S ∈ B, (weight E S p * Real.exp (δ * T)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      rw [← mul_assoc, mul_comm (Real.exp (-(δ * T))), mul_assoc,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.exp (-(δ * T)) *
        ∑ S ∈ E.powerset, (weight E S p * Real.exp (δ * ∑ e ∈ S, a e)) := by
      refine mul_le_mul_of_nonneg_left (?_ : _ ≤ _) (Real.exp_pos _).le
      calc
        _ ≤ ∑ S ∈ B, weight E S p * Real.exp (δ * ∑ e ∈ S, a e) :=
          Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hbad S hS) hδ.le)) (hw S)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hB
          (fun S _ _ ↦ mul_nonneg (hw S) (Real.exp_pos _).le)
    _ ≤ Real.exp (-(δ * T)) * Real.exp ((δ + 4 * δ ^ 2) * μ) :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ ≤ Real.exp (-x) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hgap])
    _ ≤ _ := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hxt

private def star {ι α : Type*} [DecidableEq α] (edge : ι → Finset α)
    (E : Finset ι) (v : α) : Finset ι :=
  E.filter fun e ↦ v ∈ edge e

private def touches {ι α : Type*} [DecidableEq α] (edge : ι → Finset α)
    (T : Finset ι) (e : ι) : Finset ι :=
  T.filter fun f ↦ ¬ Disjoint (edge f) (edge e)

private def loadWeight {ι α : Type*} [DecidableEq α] (edge : ι → Finset α)
    (E : Finset ι) (v : α) (e : ι) : ℕ :=
  if v ∈ edge e then 0 else (touches edge (star edge E v) e).card

private theorem touches_card_le {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (edge : ι → Finset α) (T : Finset ι) (e : ι) :
    (touches edge T e).card ≤ ∑ u ∈ edge e, (star edge T u).card := by
  refine le_trans (Finset.card_le_card
    (show touches edge T e ⊆ (edge e).biUnion (star edge T) from ?_)) Finset.card_biUnion_le
  intro f hf
  obtain ⟨hfT, hfd⟩ := Finset.mem_filter.mp hf
  rw [Finset.not_disjoint_iff] at hfd
  obtain ⟨u, huf, hue⟩ := hfd
  exact Finset.mem_biUnion.mpr ⟨u, hue, Finset.mem_filter.mpr ⟨hfT, huf⟩⟩

private theorem loadWeight_le {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (edge : ι → Finset α) (E : Finset ι) (v : α) (e : ι)
    (hfour : (edge e).card = 4)
    (hlinear : ∀ f g : ι, ∀ u w : α, u ≠ w →
      u ∈ edge f → w ∈ edge f → u ∈ edge g → w ∈ edge g → f = g) :
    loadWeight edge E v e ≤ 4 := by
  unfold loadWeight
  split_ifs with hv
  · norm_num
  · refine (touches_card_le edge (star edge E v) e).trans ?_
    calc
      _ ≤ ∑ _u ∈ edge e, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro u hu
        refine Finset.card_le_one.mpr fun f hf g hg ↦ ?_
        obtain ⟨hf', hfu⟩ := Finset.mem_filter.mp hf
        obtain ⟨hg', hgu⟩ := Finset.mem_filter.mp hg
        exact hlinear f g v u (by rintro rfl; exact hv hu)
          (Finset.mem_filter.mp hf').2 hfu (Finset.mem_filter.mp hg').2 hgu
      _ = 4 := by simpa

private theorem sum_loadWeight {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (edge : ι → Finset α) (E : Finset ι) (v : α) (U : ℝ)
    (hfour : ∀ f ∈ E, (edge f).card = 4)
    (hdeg : ∀ f ∈ E, ∀ u ∈ edge f, ((star edge E u).card : ℝ) ≤ U) :
    ∑ e ∈ E, (loadWeight edge E v e : ℝ) ≤ 3 * (star edge E v).card * U := by
  classical
  let T := star edge E v
  let F := E.filter fun e ↦ v ∉ edge e
  have hswap : ∑ e ∈ F, ((touches edge T e).card : ℝ) =
      ∑ f ∈ T, ((touches edge F f).card : ℝ) := by
    simp only [touches, Finset.natCast_card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro e _
    by_cases hd : Disjoint (edge f) (edge e)
    · simp [hd, disjoint_comm.mp hd]
    · have hd' : ¬ Disjoint (edge e) (edge f) := fun h ↦ hd (disjoint_comm.mp h)
      simp [hd, hd']
  have hcover (f : ι) (hf : f ∈ T) :
      ((touches edge F f).card : ℝ) ≤ 3 * U := by
    have hvf := (Finset.mem_filter.mp hf).2
    have hfE := (Finset.mem_filter.mp hf).1
    have hsub : touches edge F f ⊆ ((edge f).erase v).biUnion (star edge E) := by
      intro e he
      obtain ⟨heF, hd⟩ := Finset.mem_filter.mp he
      obtain ⟨heE, hev⟩ := Finset.mem_filter.mp heF
      obtain ⟨u, hue, huf⟩ := Finset.not_disjoint_iff.mp hd
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr
        ⟨by rintro rfl; exact hev hue, huf⟩, Finset.mem_filter.mpr ⟨heE, hue⟩⟩
    have hcount : ((edge f).erase v).card = 3 := by
      rw [Finset.card_erase_of_mem hvf, hfour f hfE]
    calc
      _ ≤ ∑ u ∈ (edge f).erase v, ((star edge E u).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ (edge f).erase v, U :=
        Finset.sum_le_sum fun u hu ↦ hdeg f hfE u (Finset.mem_erase.mp hu).2
      _ = _ := by simp [hcount]
  calc
    _ = ∑ e ∈ F, ((touches edge T e).card : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : v ∈ edge e <;> simp [loadWeight, he, T]
    _ = _ := hswap
    _ ≤ ∑ _f ∈ T, 3 * U := Finset.sum_le_sum hcover
    _ = _ := by simp [T]; ring

-- A surviving vertex loses incident edges only to marked edges that avoid it.
private theorem loss_le {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (edge : ι → Finset α) (E S I : Finset ι) (hIS : I ⊆ S) (v : α)
    (hv : v ∉ I.biUnion edge) :
    (star edge E v).card ≤
      (star edge (E.filter fun e ↦ Disjoint (edge e) (I.biUnion edge)) v).card +
        ∑ e ∈ S, loadWeight edge E v e := by
  let T := star edge E v
  let T' := star edge (E.filter fun e ↦ Disjoint (edge e) (I.biUnion edge)) v
  have hsub : T' ⊆ T := fun f hf ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1,
      (Finset.mem_filter.mp hf).2⟩
  have hcov : T \ T' ⊆ (S.filter fun e ↦ v ∉ edge e).biUnion (touches edge T) := by
    intro f hf
    obtain ⟨hfT, hfT'⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨hfE, hfv⟩ := Finset.mem_filter.mp hfT
    have hd : ¬ Disjoint (edge f) (I.biUnion edge) := fun h ↦
      hfT' (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hfE, h⟩, hfv⟩)
    obtain ⟨u, huf, huI⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨e, heI, hue⟩ := Finset.mem_biUnion.mp huI
    have hev : v ∉ edge e := fun h ↦ hv (Finset.mem_biUnion.mpr ⟨e, heI, h⟩)
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨hIS heI, hev⟩,
      Finset.mem_filter.mpr ⟨hfT, Finset.not_disjoint_iff.mpr ⟨u, huf, hue⟩⟩⟩
  have hcard := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  rw [Finset.card_sdiff_of_subset hsub, Finset.sum_filter] at hcard
  have heq : ∑ e ∈ S, (if v ∉ edge e then (touches edge T e).card else 0) =
      ∑ e ∈ S, loadWeight edge E v e := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : v ∈ edge e <;> simp [loadWeight, he, T]
  rw [heq] at hcard
  change T.card ≤ T'.card + ∑ e ∈ S, loadWeight edge E v e
  omega

private theorem lowerDegree {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Fintype α]
    (edge : ι → Finset α) (E : Finset ι) (A : Finset α)
    (I : Finset ι → Finset ι) (hI : ∀ S, I S ⊆ S)
    (n : ℕ) (D Δ δ : ℝ) (hn : 0 < n) (hV : Fintype.card α = 4 * n)
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 10000) (hΔ : 0 ≤ Δ) (hDΔ : 10 * Δ ≤ D)
    (hscale : (10 : ℝ) ^ 12 * n ≤ δ ^ 6 * D ^ 2)
    (hfour : ∀ e, (edge e).card = 4) (hE : ∀ e ∈ E, edge e ⊆ A)
    (hlinear : ∀ f g : ι, ∀ u w : α, u ≠ w →
      u ∈ edge f → w ∈ edge f → u ∈ edge g → w ∈ edge g → f = g)
    (hdeg : ∀ v ∈ A, D - Δ ≤ ((star edge E v).card : ℝ) ∧
      ((star edge E v).card : ℝ) ≤ D + Δ)
    (B : Finset (Finset ι)) (hB : B ⊆ E.powerset)
    (hbad : ∀ S ∈ B, ∃ v ∈ A, v ∉ (I S).biUnion edge ∧
      ((star edge (E.filter fun e ↦ Disjoint (edge e) ((I S).biUnion edge)) v).card : ℝ) <
        D * (1 - 3 * δ) - (Δ * (1 + 3 * δ * (Δ / D)) + 2000 * δ ^ 2 * D)) :
    ∑ S ∈ B, weight E S (δ / D) ≤ 1 / 8 := by
  classical
  let p := δ / D
  let L := D * (1 - 3 * δ) - (Δ * (1 + 3 * δ * (Δ / D)) + 2000 * δ ^ 2 * D)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD0 : 0 ≤ D := by linarith only [hDΔ, hΔ]
  have hD1 : 1 ≤ D := by
    by_contra! hlt
    have hd : D ^ 2 ≤ 1 := pow_le_one₀ hD0 hlt.le
    have hδ' : δ ^ 6 ≤ 1 := pow_le_one₀ hδ.le (by linarith only [hδmax])
    have h := mul_le_mul hδ' hd (sq_nonneg D) (by norm_num : (0 : ℝ) ≤ 1)
    linarith only [hscale, hn1, h]
  have hD : 0 < D := by linarith only [hD1]
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp : p ≤ 1 := (div_le_one hD).mpr (by linarith only [hD1, hδmax])
  have hscale' : 64 * (n : ℝ) ≤ δ ^ 6 * D ^ 2 := by
    linarith only [hscale, hn']
  have hpD : p * D = δ := div_mul_cancel₀ δ hD.ne'
  have hpU : p * (D + Δ) ≤ (11 / 10 : ℝ) * δ := by
    have h := mul_le_mul_of_nonneg_left (show D + Δ ≤ (11 / 10 : ℝ) * D from by
      linarith only [hDΔ]) hp0
    calc
      _ ≤ p * ((11 / 10 : ℝ) * D) := h
      _ = _ := by rw [mul_left_comm, hpD]
  have hfactor : 0 ≤ 1 - 3 * p * (D + Δ) := by
    linarith only [show 3 * p * (D + Δ) = 3 * (p * (D + Δ)) from by ring, hpU, hδmax]
  let F (v : α) := B.filter fun S ↦ v ∈ A ∧ v ∉ (I S).biUnion edge ∧
    ((star edge (E.filter fun e ↦ Disjoint (edge e) ((I S).biUnion edge)) v).card : ℝ) < L
  have hbound (v : α) : ∑ S ∈ F v, weight E S p ≤ 1 / (32 * (n : ℝ)) := by
    by_cases hv : v ∈ A
    · let a := fun e ↦ (loadWeight edge E v e : ℝ)
      let d : ℝ := (star edge E v).card
      let μ := p * ∑ e ∈ E, a e
      have hμ : μ ≤ 3 * d * (p * (D + Δ)) := by
        have hsum := sum_loadWeight edge E v (D + Δ) (fun e _ ↦ hfour e)
          (fun e he u hu ↦ (hdeg u (hE e he hu)).2)
        calc
          _ ≤ p * (3 * d * (D + Δ)) := mul_le_mul_of_nonneg_left hsum hp0
          _ = _ := by ring
      have hmean : μ ≤ 4 * δ * D := by
        have hd0 : 0 ≤ d := by dsimp [d]; positivity
        have hd : d ≤ (11 / 10 : ℝ) * D := by linarith only [(hdeg v hv).2, hDΔ]
        have h := mul_le_mul hd hpU (mul_nonneg hp0 (by linarith only [hD0, hΔ]))
          (show 0 ≤ (11 / 10 : ℝ) * D from by positivity)
        nlinarith only [hμ, h, show 0 ≤ δ * D from by positivity,
          show (11 / 10 : ℝ) * D * (11 / 10 * δ) = 121 / 100 * (δ * D) from by ring]
      have hmargin : L + μ + 1000 * δ ^ 2 * D ≤ d := by
        have h := mul_le_mul_of_nonneg_right (hdeg v hv).1 hfactor
        have hid : (D - Δ) * (1 - 3 * p * (D + Δ)) =
            D * (1 - 3 * δ) - Δ + 3 * δ * Δ * (Δ / D) := by
          dsimp [p]
          field_simp
          <;> ring
        rw [hid] at h
        dsimp [L]
        nlinarith only [h, hμ, show 0 ≤ δ * Δ * (Δ / D) from by positivity,
          show 0 ≤ δ ^ 2 * D from by positivity]
      refine tail E a (F v) ((Finset.filter_subset _ _).trans hB) n D δ hn' hD hδ hδmax
        hp hscale' (fun e _ ↦ ⟨by dsimp [a]; positivity, ?_⟩) hmean ?_
      · dsimp only [a]
        exact_mod_cast loadWeight_le edge E v e (hfour e) hlinear
      · intro S hS
        have hs := (Finset.mem_filter.mp hS).2
        have hl := loss_le edge E S (I S) (hI S) v hs.2.1
        have hl' : d ≤ ((star edge (E.filter fun e ↦ Disjoint (edge e)
            ((I S).biUnion edge)) v).card : ℝ) + ∑ e ∈ S, a e := by
          dsimp only [d, a]
          exact_mod_cast hl
        linarith only [hl', hs.2.2, hmargin]
    · simp [F, hv]
  have hnonneg (S : Finset ι) : 0 ≤ weight E S p := by
    unfold weight
    exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp) _)
  calc
    _ ≤ ∑ S ∈ B, ∑ v : α, if S ∈ F v then weight E S p else 0 := by
      apply Finset.sum_le_sum
      intro S hS
      obtain ⟨v, hv, hI', hL⟩ := hbad S hS
      have hvF : S ∈ F v := Finset.mem_filter.mpr ⟨hS, hv, hI', hL⟩
      simpa only [if_pos hvF] using
        (Finset.single_le_sum (f := fun v ↦ if S ∈ F v then weight E S p else 0)
          (fun u _ ↦ by split_ifs <;> first | exact hnonneg S | exact le_rfl)
          (Finset.mem_univ v))
    _ = ∑ v : α, ∑ S ∈ F v, weight E S p := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S hS
      simp only [F, Finset.mem_filter, hS, true_and]
    _ ≤ ∑ _v : α, 1 / (32 * (n : ℝ)) := Finset.sum_le_sum fun v _ ↦ hbound v
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, hV, Nat.cast_mul, Nat.cast_ofNat, nsmul_eq_mul]
      field_simp
      <;> ring
private def castFin {n : ℕ} (r : Fin n) : ZMod n := (r.val : ZMod n)

private def dm {n : ℕ} (p : Fin n × Fin n) : ZMod n := castFin p.2 - castFin p.1

private def dp {n : ℕ} (p : Fin n × Fin n) : ZMod n := castFin p.2 + castFin p.1

private theorem castFin_inj {n : ℕ} {r s : Fin n} : castFin r = castFin s ↔ r = s := by
  refine ⟨?_, fun h ↦ congrArg castFin h⟩
  intro h
  apply Fin.ext
  simpa only [castFin, ZMod.val_natCast_of_lt r.isLt, ZMod.val_natCast_of_lt s.isLt]
    using congrArg ZMod.val h

private def coord {n : ℕ} (p : Fin n × Fin n) : Fin 4 → ZMod n :=
  ![castFin p.1, castFin p.2, dm p, dp p]

private def boardEdge {n : ℕ} (p : Fin n × Fin n) : Finset (Fin 4 × ZMod n) :=
  univ.image fun i ↦ (i, coord p i)

private theorem boardEdge_mem {n : ℕ} (p : Fin n × Fin n) (i : Fin 4) (x : ZMod n) :
    (i, x) ∈ boardEdge p ↔ coord p i = x := by
  simp [boardEdge, Prod.mk.injEq]

private theorem boardEdge_card {n : ℕ} (p : Fin n × Fin n) : (boardEdge p).card = 4 := by
  unfold boardEdge
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)]
  simp

private theorem boardEdge_linear {n : ℕ} (hn : Odd n) (f g : Fin n × Fin n)
    (u w : Fin 4 × ZMod n) (huw : u ≠ w)
    (huf : u ∈ boardEdge f) (hwf : w ∈ boardEdge f)
    (hug : u ∈ boardEdge g) (hwg : w ∈ boardEdge g) : f = g := by
  obtain ⟨i, x⟩ := u
  obtain ⟨j, y⟩ := w
  rw [boardEdge_mem] at huf hwf hug hwg
  have hij : i ≠ j := by
    rintro rfl
    exact huw (Prod.ext rfl (huf.symm.trans hwf))
  have hi := huf.trans hug.symm
  have hj := hwf.trans hwg.symm
  have htwice (a b : ZMod n) (h : a + a = b + b) : a = b := by
    have hab : (a - b) + (a - b) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((ZMod.add_self_eq_zero_iff_eq_zero hn).mp hab)
  have hcast :
      castFin f.1 = castFin g.1 ∧ castFin f.2 = castFin g.2 := by
    fin_cases i <;> fin_cases j <;> norm_num at hij <;>
      simp [coord, dm, dp] at hi hj <;>
      constructor <;>
      first
      | assumption
      | linear_combination hi + hj
      | linear_combination hi - hj
      | linear_combination hj - hi
      | linear_combination -hi + hj
      | apply htwice <;> first
        | linear_combination hi + hj
        | linear_combination hi - hj
        | linear_combination hj - hi
  exact Prod.ext (castFin_inj.mp hcast.1) (castFin_inj.mp hcast.2)

private def reserves {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n)) :
    Fin 4 → Finset (ZMod n) :=
  ![R.image castFin, C.image castFin, M, P]

private def active {n : ℕ} [NeZero n] (R C : Finset (Fin n)) (M P : Finset (ZMod n)) :
    Finset (Fin 4 × ZMod n) :=
  univ.filter fun v ↦ v.2 ∉ reserves R C M P v.1

private def av {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (p : Fin n × Fin n) : Prop :=
  p.1 ∉ R ∧ p.2 ∉ C ∧ dm p ∉ M ∧ dp p ∉ P

private instance {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (p : Fin n × Fin n) : Decidable (av R C M P p) := inferInstanceAs
  (Decidable (p.1 ∉ R ∧ p.2 ∉ C ∧ dm p ∉ M ∧ dp p ∉ P))

private def board {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n)) :
    Finset (Fin n × Fin n) :=
  univ.filter (av R C M P)

private theorem mem_cast_image {n : ℕ} (R : Finset (Fin n)) (r : Fin n) :
    castFin r ∈ R.image castFin ↔ r ∈ R := by
  simp [castFin_inj]

private theorem mem_active {n : ℕ} [NeZero n] (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (i : Fin 4) (x : ZMod n) :
    (i, x) ∈ active R C M P ↔ x ∉ reserves R C M P i := by
  simp [active]

private theorem mem_board {n : ℕ} [NeZero n] (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (p : Fin n × Fin n) : p ∈ board R C M P ↔ boardEdge p ⊆ active R C M P := by
  simp only [board, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp v hv
    obtain ⟨i, x⟩ := v
    rw [boardEdge_mem] at hv
    subst x
    rw [mem_active]
    fin_cases i
    · change castFin p.1 ∉ R.image castFin
      exact (not_congr (mem_cast_image R p.1)).mpr hp.1
    · change castFin p.2 ∉ C.image castFin
      exact (not_congr (mem_cast_image C p.2)).mpr hp.2.1
    · simpa [coord, reserves] using hp.2.2.1
    · simpa [coord, reserves] using hp.2.2.2
  · intro h
    have hh (i : Fin 4) : coord p i ∉ reserves R C M P i :=
      (mem_active R C M P i (coord p i)).mp (h ((boardEdge_mem p i _).mpr rfl))
    exact ⟨(not_congr (mem_cast_image R p.1)).mp (hh 0),
      (not_congr (mem_cast_image C p.2)).mp (hh 1),
      by simpa [coord, reserves] using hh 2, by simpa [coord, reserves] using hh 3⟩

private theorem active_after {n : ℕ} [NeZero n] (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (I : Finset (Fin n × Fin n)) (v : Fin 4 × ZMod n) :
    v ∈ active (R ∪ I.image Prod.fst) (C ∪ I.image Prod.snd)
        (M ∪ I.image dm) (P ∪ I.image dp) ↔
      v ∈ active R C M P ∧ v ∉ I.biUnion boardEdge := by
  obtain ⟨i, x⟩ := v
  simp only [mem_active, Finset.mem_biUnion, boardEdge_mem]
  have heq : reserves (R ∪ I.image Prod.fst) (C ∪ I.image Prod.snd)
      (M ∪ I.image dm) (P ∪ I.image dp) i =
      reserves R C M P i ∪ I.image (fun p ↦ coord p i) := by
    fin_cases i <;> simp [reserves, coord, Finset.image_union, Finset.image_image, Function.comp_def]
  rw [heq, Finset.mem_union, Finset.mem_image]
  exact not_or

private theorem board_after {n : ℕ} [NeZero n] (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (I : Finset (Fin n × Fin n)) :
    board (R ∪ I.image Prod.fst) (C ∪ I.image Prod.snd) (M ∪ I.image dm) (P ∪ I.image dp) =
      (board R C M P).filter fun e ↦ Disjoint (boardEdge e) (I.biUnion boardEdge) := by
  ext e
  simp only [Finset.mem_filter, mem_board, Finset.subset_iff, active_after, Finset.disjoint_left]
  constructor
  · intro h
    exact ⟨fun v hv ↦ (h hv).1, fun v hv ↦ (h hv).2⟩
  · rintro ⟨h, hd⟩ v hv
    exact ⟨h hv, hd hv⟩

private theorem star_row {n : ℕ} (E : Finset (Fin n × Fin n)) (r : Fin n) :
    (star boardEdge E (0, castFin r)).card = (univ.filter fun c ↦ (r, c) ∈ E).card := by
  have hi : Function.Injective (fun c : Fin n ↦ (r, c)) := fun _ _ h ↦ congrArg Prod.snd h
  rw [← Finset.card_image_of_injective _ hi]
  congr 1
  ext p
  rcases p with ⟨r', c⟩
  simp [star, boardEdge_mem, coord, castFin_inj, Prod.mk.injEq]
  aesop

private theorem star_col {n : ℕ} (E : Finset (Fin n × Fin n)) (c : Fin n) :
    (star boardEdge E (1, castFin c)).card = (univ.filter fun r ↦ (r, c) ∈ E).card := by
  have hi : Function.Injective (fun r : Fin n ↦ (r, c)) := fun _ _ h ↦ congrArg Prod.fst h
  rw [← Finset.card_image_of_injective _ hi]
  congr 1
  ext p
  rcases p with ⟨r, c'⟩
  simp [star, boardEdge_mem, coord, castFin_inj, Prod.mk.injEq]
  aesop

private theorem star_diag_minus {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (x : ZMod n) :
    star boardEdge (board R C M P) (2, x) =
      univ.filter fun p ↦ av R C M P p ∧ dm p = x := by
  ext p
  simp [star, board, boardEdge_mem, coord]

private theorem star_diag_plus {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (x : ZMod n) :
    star boardEdge (board R C M P) (3, x) =
      univ.filter fun p ↦ av R C M P p ∧ dp p = x := by
  ext p
  simp [star, board, boardEdge_mem, coord]

private def asFin {n : ℕ} [NeZero n] (x : ZMod n) : Fin n := ⟨x.val, ZMod.val_lt x⟩

private theorem cast_asFin {n : ℕ} [NeZero n] (x : ZMod n) : castFin (asFin x) = x :=
  ZMod.natCast_zmod_val x

private theorem star_le_n {n : ℕ} [NeZero n] (hodd : Odd n) (E : Finset (Fin n × Fin n))
    (v : Fin 4 × ZMod n) : (star boardEdge E v).card ≤ n := by
  obtain ⟨i, x⟩ := v
  obtain ⟨r, rfl⟩ : ∃ r, castFin r = x := ⟨asFin x, cast_asFin x⟩
  suffices (star boardEdge E (i, castFin r)).card ≤ (univ : Finset (Fin n)).card by
    simpa only [Finset.card_univ, Fintype.card_fin] using this
  fin_cases i
  · change (star boardEdge E (0, castFin r)).card ≤ _
    rw [star_row]
    exact Finset.card_filter_le _ _
  · change (star boardEdge E (1, castFin r)).card ≤ _
    rw [star_col]
    exact Finset.card_filter_le _ _
  · refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) ?_
    intro f hf g hg hfg
    exact boardEdge_linear hodd f g (0, castFin f.1) (2, castFin r)
      (fun h ↦ (by decide +kernel : (0 : Fin 4) ≠ 2) (congrArg Prod.fst h))
      ((boardEdge_mem _ _ _).mpr rfl) (Finset.mem_filter.mp hf).2
      ((boardEdge_mem _ _ _).mpr (congrArg castFin hfg.symm)) (Finset.mem_filter.mp hg).2
  · refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) ?_
    intro f hf g hg hfg
    exact boardEdge_linear hodd f g (0, castFin f.1) (3, castFin r)
      (fun h ↦ (by decide +kernel : (0 : Fin 4) ≠ 3) (congrArg Prod.fst h))
      ((boardEdge_mem _ _ _).mpr rfl) (Finset.mem_filter.mp hf).2
      ((boardEdge_mem _ _ _).mpr (congrArg castFin hfg.symm)) (Finset.mem_filter.mp hg).2

private def degreeBounds {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (lo hi : ℝ) : Prop :=
  (∀ r ∉ R, let d := ((univ.filter fun c : Fin n ↦ av R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
  (∀ c ∉ C, let d := ((univ.filter fun r : Fin n ↦ av R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
  (∀ x ∉ M, let d := ((univ.filter fun p : Fin n × Fin n ↦ av R C M P p ∧ dm p = x).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
  (∀ u ∉ P, let d := ((univ.filter fun p : Fin n × Fin n ↦ av R C M P p ∧ dp p = u).card : ℝ); lo ≤ d ∧ d ≤ hi)

private theorem degreeBounds_iff {n : ℕ} [NeZero n] (R C : Finset (Fin n))
    (M P : Finset (ZMod n)) (lo hi : ℝ) :
    degreeBounds R C M P lo hi ↔ ∀ v ∈ active R C M P,
      lo ≤ ((star boardEdge (board R C M P) v).card : ℝ) ∧
        ((star boardEdge (board R C M P) v).card : ℝ) ≤ hi := by
  have hr (r : Fin n) : (0, castFin r) ∈ active R C M P ↔ r ∉ R := by
    rw [mem_active]
    exact not_congr (mem_cast_image R r)
  have hc (c : Fin n) : (1, castFin c) ∈ active R C M P ↔ c ∉ C := by
    rw [mem_active]
    exact not_congr (mem_cast_image C c)
  have hm (x : ZMod n) : (2, x) ∈ active R C M P ↔ x ∉ M := by simp [mem_active, reserves]
  have hp (x : ZMod n) : (3, x) ∈ active R C M P ↔ x ∉ P := by simp [mem_active, reserves]
  have hrow (r : Fin n) :
      (star boardEdge (board R C M P) (0, castFin r)).card =
      (univ.filter fun c ↦ av R C M P (r, c)).card := by
    simp [star_row, board]
  have hcol (c : Fin n) :
      (star boardEdge (board R C M P) (1, castFin c)).card =
      (univ.filter fun r ↦ av R C M P (r, c)).card := by
    simp [star_col, board]
  constructor
  · rintro ⟨hR, hC, hM, hP⟩ ⟨i, x⟩ hv
    fin_cases i
    · rw [← cast_asFin x] at hv ⊢
      change lo ≤ ((star boardEdge (board R C M P) (0, castFin (asFin x))).card : ℝ) ∧
        ((star boardEdge (board R C M P) (0, castFin (asFin x))).card : ℝ) ≤ hi
      rw [hrow]
      exact hR _ ((hr _).mp hv)
    · rw [← cast_asFin x] at hv ⊢
      change lo ≤ ((star boardEdge (board R C M P) (1, castFin (asFin x))).card : ℝ) ∧
        ((star boardEdge (board R C M P) (1, castFin (asFin x))).card : ℝ) ≤ hi
      rw [hcol]
      exact hC _ ((hc _).mp hv)
    · change lo ≤ ((star boardEdge (board R C M P) (2, x)).card : ℝ) ∧
        ((star boardEdge (board R C M P) (2, x)).card : ℝ) ≤ hi
      rw [star_diag_minus]
      exact hM _ ((hm _).mp hv)
    · change lo ≤ ((star boardEdge (board R C M P) (3, x)).card : ℝ) ∧
        ((star boardEdge (board R C M P) (3, x)).card : ℝ) ≤ hi
      rw [star_diag_plus]
      exact hP _ ((hp _).mp hv)
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hv
      simpa only [hrow] using h (0, castFin r) ((hr r).mpr hv)
    · intro c hv
      simpa only [hcol] using h (1, castFin c) ((hc c).mpr hv)
    · intro x hv
      simpa only [star_diag_minus] using h (2, x) ((hm x).mpr hv)
    · intro x hv
      simpa only [star_diag_plus] using h (3, x) ((hp x).mpr hv)
end LowerTail

open Finset
open LowerTail

private theorem toroidalLowerDegree : Nibble.LowerDegree := by
  unfold Nibble.LowerDegree
  intro n m AR AC AM AP D Δ δ
  dsimp only
  intro hodd _ _ _ _ _ hδ hδmax hΔ hDΔ _ hscale hdeg B hB hbad
  have hn : 0 < n := hodd.pos
  have : NeZero n := ⟨hn.ne'⟩
  let I (S : Finset (Fin n × Fin n)) := S.filter fun p ↦
    ∀ q ∈ S, q ≠ p → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q
  have hI (S : Finset (Fin n × Fin n)) : I S ⊆ S := Finset.filter_subset _ _
  let E := board AR AC AM AP
  let A := active AR AC AM AP
  have hV : Fintype.card (Fin 4 × ZMod n) = 4 * n := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have hdeg' : degreeBounds AR AC AM AP (D - Δ) (D + Δ) := hdeg
  change B ⊆ E.powerset at hB
  change ∑ S ∈ B, weight E S (δ / D) ≤ 1 / 8
  refine lowerDegree boardEdge E A I hI n D Δ δ hn hV hδ hδmax hΔ hDΔ hscale
    boardEdge_card (fun e he ↦ (mem_board AR AC AM AP e).mp he) (boardEdge_linear hodd)
    ((degreeBounds_iff AR AC AM AP _ _).mp hdeg') B hB ?_
  intro S hS
  by_contra! hgood
  apply hbad S hS
  change degreeBounds (AR ∪ (I S).image Prod.fst) (AC ∪ (I S).image Prod.snd)
    (AM ∪ (I S).image dm) (AP ∪ (I S).image dp) _ _
  rw [degreeBounds_iff]
  intro v hv
  obtain ⟨hvA, hvI⟩ := (active_after AR AC AM AP (I S) v).mp hv
  rw [board_after]
  exact ⟨hgood v hvA hvI, by exact_mod_cast star_le_n hodd _ v⟩
end

section
-- Credit: @bigdegenenergy

/- The upper degree estimate from the expected loss of a star and a fourth moment bound.
We expose the edges that can hit the star first, then expose the outside edges that can
block a selected local attacker. This keeps both parts of the deviation estimate sparse. -/

namespace UpperTail

open Finset
open scoped BigOperators Classical
noncomputable section

private def star {α ι : Type} [DecidableEq α] [DecidableEq ι] (E : Finset α) (tags : α → Finset ι)
    (v : ι) : Finset α :=
  E.filter (fun e ↦ v ∈ tags e)

private def IsLinear {α ι : Type} [DecidableEq ι] (E : Finset α) (tags : α → Finset ι) : Prop :=
  (∀ e ∈ E, (tags e).card = 4) ∧
    ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ((tags e) ∩ (tags f)).card ≤ 1

private def Isolated {α ι : Type} (tags : α → Finset ι) (S : Finset α) (e : α) : Prop :=
  e ∈ S ∧ ∀ f ∈ S, f ≠ e → Disjoint (tags e) (tags f)

private def Hit {α ι : Type} [DecidableEq ι] (tags : α → Finset ι)
    (v : ι) (S : Finset α) (e : α) : Prop :=
  ∃ f, Isolated tags S f ∧ ¬ Disjoint ((tags e).erase v) (tags f)

private def loss {α ι : Type} [DecidableEq α] [DecidableEq ι] (E : Finset α)
    (tags : α → Finset ι) (v : ι) (S : Finset α) : ℝ :=
  ((star E tags v).filter (Hit tags v S)).card

private def weight {α : Type} (E S : Finset α) (p : ℝ) : ℝ :=
  p ^ S.card * (1 - p) ^ (E.card - S.card)

private def mean {α ι : Type} [DecidableEq α] [DecidableEq ι] (E : Finset α)
    (tags : α → Finset ι) (v : ι) (p : ℝ) : ℝ :=
  ∑ S ∈ E.powerset, weight E S p * loss E tags v S

private def Regular {α ι : Type} [DecidableEq α] [DecidableEq ι] (E : Finset α) (tags : α → Finset ι)
    (V : Finset ι) (D Δ : ℝ) : Prop :=
  (∀ e ∈ E, tags e ⊆ V) ∧
    ∀ v ∈ V, D - Δ ≤ ((star E tags v).card : ℝ) ∧
      ((star E tags v).card : ℝ) ≤ D + Δ

/-- Expected loss from a star, excluding coverage through its own center. -/
private def H1 : Prop :=
  ∀ {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (E : Finset α) (tags : α → Finset ι) (V : Finset ι) (v : ι) (D Δ δ : ℝ),
    IsLinear E tags → Regular E tags V D Δ → v ∈ V →
    0 < δ → δ ≤ 1 / 10000 → 1 ≤ δ * D → 0 ≤ Δ → 10 * Δ ≤ D →
    3 * δ * (1 - Δ / D) * ((star E tags v).card : ℝ) - 100 * δ ^ 2 * D ≤
      mean E tags v (δ / D)

/-- Fourth centered moment for the number of covered star edges. -/
private def H2 : Prop :=
  ∀ {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (E : Finset α) (tags : α → Finset ι) (V : Finset ι) (v : ι) (D Δ δ : ℝ),
    IsLinear E tags → Regular E tags V D Δ → v ∈ V →
    0 < δ → δ ≤ 1 / 10000 → 1 ≤ δ * D → 0 ≤ Δ → 10 * Δ ≤ D →
    ∑ S ∈ E.powerset, weight E S (δ / D) *
      (loss E tags v S - mean E tags v (δ / D)) ^ 4 ≤
        10 ^ 10 * δ ^ 2 * D ^ 2

section

private def upper (D Δ δ : ℝ) : ℝ :=
  D * (1 - 3 * δ) + (Δ * (1 + 3 * δ * (Δ / D)) + 2000 * δ ^ 2 * D)

private theorem concentrate {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (h₁ : H1) (h₂ : H2) (E : Finset α) (tags : α → Finset ι) (V : Finset ι)
    (D Δ δ : ℝ) (n : ℕ) (hlin : IsLinear E tags) (hreg : Regular E tags V D Δ)
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10000) (hlarge : 1 ≤ δ * D)
    (hΔ : 0 ≤ Δ) (hDΔ : 10 * Δ ≤ D)
    (hsize : (V.card : ℝ) ≤ 4 * n) (hscale : 10 ^ 12 * (n : ℝ) ≤ δ ^ 6 * D ^ 2)
    (B : Finset (Finset α)) (hB : B ⊆ E.powerset)
    (hbad : ∀ S ∈ B, ∃ v ∈ V,
      upper D Δ δ < ((star E tags v).card : ℝ) - loss E tags v S) :
    ∑ S ∈ B, weight E S (δ / D) ≤ 1 / 8 := by
  classical
  have hD : 0 < D := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hδ.le hn]
  have hp : 0 ≤ δ / D := by positivity
  have hD1 : 1 ≤ D := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_left hn.le hδ.le
    linarith
  have hp1 : δ / D ≤ 1 := (div_le_one hD).2 (by linarith)
  let t : ℝ := 1000 * δ ^ 2 * D
  have ht : 0 < t := by dsimp [t]; positivity
  have hw (S : Finset α) : 0 ≤ weight E S (δ / D) :=
    mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  let q := fun v S ↦ weight E S (δ / D) *
    (loss E tags v S - mean E tags v (δ / D)) ^ 4
  have hq (v : ι) (S : Finset α) : 0 ≤ q v S := by
    exact mul_nonneg (hw S) (by positivity)
  have hcoeff : 0 ≤ 1 - 3 * δ * (1 - Δ / D) := by
    have hdiv : 0 ≤ Δ / D := div_nonneg hΔ hD.le
    have := mul_nonneg (show 0 ≤ 3 * δ by positivity) hdiv
    linarith
  have hidentity : (D + Δ) * (1 - 3 * δ * (1 - Δ / D)) =
      D * (1 - 3 * δ) + Δ * (1 + 3 * δ * (Δ / D)) := by
    field_simp
    <;> ring
  have hone (S : Finset α) (hS : S ∈ B) : t ^ 4 * weight E S (δ / D) ≤
      ∑ v ∈ V, q v S := by
    obtain ⟨v, hv, hvbad⟩ := hbad S hS
    have hm := h₁ E tags V v D Δ δ hlin hreg hv hδ hδhi hlarge hΔ hDΔ
    have hd := mul_le_mul_of_nonneg_right (hreg.2 v hv).2 hcoeff
    rw [hidentity] at hd
    have hlose : t ≤ mean E tags v (δ / D) - loss E tags v S := by
      unfold upper at hvbad
      dsimp [t]
      linarith
    have hpow := pow_le_pow_left₀ ht.le hlose 4
    have hsign : (mean E tags v (δ / D) - loss E tags v S) ^ 4 =
        (loss E tags v S - mean E tags v (δ / D)) ^ 4 := by ring
    rw [hsign] at hpow
    calc
      _ ≤ q v S := by
        unfold q
        rw [mul_comm (t ^ 4)]
        exact mul_le_mul_of_nonneg_left hpow (hw S)
      _ ≤ ∑ v ∈ V, q v S := single_le_sum (fun u _ ↦ hq u S) hv
  have hsum : t ^ 4 * (∑ S ∈ B, weight E S (δ / D)) ≤
      (V.card : ℝ) * (10 ^ 10 * δ ^ 2 * D ^ 2) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ S ∈ B, ∑ v ∈ V, q v S := sum_le_sum hone
      _ = ∑ v ∈ V, ∑ S ∈ B, q v S := sum_comm
      _ ≤ ∑ _v ∈ V, 10 ^ 10 * δ ^ 2 * D ^ 2 := by
        refine sum_le_sum fun v hv ↦ ?_
        exact (sum_le_sum_of_subset_of_nonneg hB (fun S _ _ ↦ hq v S)).trans
          (h₂ E tags V v D Δ δ hlin hreg hv hδ hδhi hlarge hΔ hDΔ)
      _ = _ := by simp
  have hbound : (V.card : ℝ) * (10 ^ 10 * δ ^ 2 * D ^ 2) ≤ t ^ 4 * (1 / 8) := by
    have hsize' := mul_le_mul_of_nonneg_right hsize
      (show 0 ≤ 10 ^ 10 * δ ^ 2 * D ^ 2 by positivity)
    have hscale' := mul_le_mul_of_nonneg_right hscale
      (show 0 ≤ δ ^ 2 * D ^ 2 by positivity)
    dsimp [t]
    nlinarith only [hsize', hscale', show 0 ≤ δ ^ 8 * D ^ 4 by positivity]
  exact le_of_mul_le_mul_left (hsum.trans hbound) (by positivity : 0 < t ^ 4)

private abbrev Cell (n : ℕ) := Fin n × Fin n
private abbrev Vertex (n : ℕ) := Fin n ⊕ (Fin n ⊕ (ZMod n ⊕ ZMod n))

private def row {n : ℕ} (r : Fin n) : Vertex n := Sum.inl r
private def col {n : ℕ} (c : Fin n) : Vertex n := Sum.inr (Sum.inl c)
private def minus {n : ℕ} (d : ZMod n) : Vertex n := Sum.inr (Sum.inr (Sum.inl d))
private def plus {n : ℕ} (d : ZMod n) : Vertex n := Sum.inr (Sum.inr (Sum.inr d))

private abbrev dm {n : ℕ} (e : Cell n) : ZMod n := (e.2.val : ZMod n) - (e.1.val : ZMod n)
private abbrev dp {n : ℕ} (e : Cell n) : ZMod n := (e.2.val : ZMod n) + (e.1.val : ZMod n)

private def coord {n : ℕ} (e : Cell n) (i : Fin 4) : Vertex n :=
  ![row e.1, col e.2, minus (dm e), plus (dp e)] i

private def boardTags {n : ℕ} (e : Cell n) : Finset (Vertex n) :=
  {row e.1, col e.2, minus (dm e), plus (dp e)}

private theorem mem_boardTags {n : ℕ} {e : Cell n} {v : Vertex n} :
    v ∈ boardTags e ↔ ∃ i, coord e i = v := by
  constructor
  · intro hv
    simp only [boardTags, mem_insert, mem_singleton] at hv
    rcases hv with h | h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
    · exact ⟨3, h.symm⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [coord, boardTags]

private theorem coord_index {n : ℕ} {e f : Cell n} {i j : Fin 4}
    (h : coord e i = coord f j) : i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | simp [coord, row, col, minus, plus] at h

private theorem finCast_inj {n : ℕ} {x y : Fin n}
    (h : (x.val : ZMod n) = (y.val : ZMod n)) : x = y := by
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt]
    using congrArg ZMod.val h

private theorem coord_pair {n : ℕ} (hn : Odd n) {e f : Cell n}
    {i j : Fin 4} (hij : i ≠ j) (hi : coord e i = coord f i)
    (hj : coord e j = coord f j) : e = f := by
  have rc (hr : e.1 = f.1) (hc : e.2 = f.2) : e = f := Prod.ext hr hc
  have rm (hr : e.1 = f.1) (hm : dm e = dm f) : e = f := by
    apply rc hr
    apply finCast_inj
    simpa [dm, hr] using hm
  have rp (hr : e.1 = f.1) (hp : dp e = dp f) : e = f := by
    apply rc hr
    apply finCast_inj
    simpa [dp, hr] using hp
  have cm (hc : e.2 = f.2) (hm : dm e = dm f) : e = f := by
    apply rc ?_ hc
    apply finCast_inj
    simpa [dm, hc] using hm
  have cp (hc : e.2 = f.2) (hp : dp e = dp f) : e = f := by
    apply rc ?_ hc
    apply finCast_inj
    simpa [dp, hc] using hp
  have mp (hm : dm e = dm f) (hp : dp e = dp f) : e = f := by
    apply rm ?_ hm
    apply finCast_inj
    have htwo : IsUnit (2 : ZMod n) := by
      simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 2 n).2 hn.coprime_two_left
    apply htwo.mul_right_inj.mp
    unfold dm at hm
    unfold dp at hp
    linear_combination hp - hm
  fin_cases i <;> fin_cases j <;>
    first
    | exact (hij rfl).elim
    | simp [coord, row, col, minus, plus] at hi hj
      first | exact rc hi hj | exact rm hi hj | exact rp hi hj | exact cm hi hj |
        exact cp hi hj | exact mp hi hj | exact rc hj hi | exact rm hj hi |
        exact rp hj hi | exact cm hj hi | exact cp hj hi | exact mp hj hi

private theorem boardLinear {n : ℕ} (hn : Odd n) (E : Finset (Cell n)) :
    IsLinear E boardTags := by
  constructor
  · intro e _
    simp [boardTags, row, col, minus, plus, card_insert_of_notMem]
  · intro e _ f _ hef
    apply card_le_one_iff.mpr
    intro v w hv hw
    obtain ⟨i, hi⟩ := mem_boardTags.mp (mem_inter.mp hv).1
    obtain ⟨j, hj⟩ := mem_boardTags.mp (mem_inter.mp hv).2
    obtain ⟨k, hk⟩ := mem_boardTags.mp (mem_inter.mp hw).1
    obtain ⟨l, hl⟩ := mem_boardTags.mp (mem_inter.mp hw).2
    have hij := coord_index (hi.trans hj.symm)
    have hkl := coord_index (hk.trans hl.symm)
    subst j
    subst l
    have hik : i = k := by
      by_contra hne
      exact hef (coord_pair hn hne (hi.trans hj.symm) (hk.trans hl.symm))
    subst k
    exact hi.symm.trans hk

private abbrev avail {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (e : Cell n) : Prop :=
  e.1 ∉ R ∧ e.2 ∉ C ∧ dm e ∉ M ∧ dp e ∉ P

private def available {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n)) :
    Vertex n → Prop
  | .inl r => r ∉ R
  | .inr (.inl c) => c ∉ C
  | .inr (.inr (.inl d)) => d ∉ M
  | .inr (.inr (.inr d)) => d ∉ P

private def alive {n : ℕ} [NeZero n] (R C : Finset (Fin n)) (M P : Finset (ZMod n)) :
    Finset (Vertex n) :=
  univ.filter (available R C M P)

private def edges {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n)) :
    Finset (Cell n) :=
  univ.filter (avail R C M P)

private theorem mem_alive {n : ℕ} [NeZero n] {R C : Finset (Fin n)} {M P : Finset (ZMod n)}
    {v : Vertex n} : v ∈ alive R C M P ↔ available R C M P v := by
  simp [alive]

private theorem mem_edges {n : ℕ} {R C : Finset (Fin n)} {M P : Finset (ZMod n)}
    {e : Cell n} : e ∈ edges R C M P ↔ avail R C M P e := by
  simp [edges]

private theorem mem_edges_iff {n : ℕ} [NeZero n] {R C : Finset (Fin n)} {M P : Finset (ZMod n)}
    {e : Cell n} : e ∈ edges R C M P ↔ boardTags e ⊆ alive R C M P := by
  rw [mem_edges]
  simp [boardTags, insert_subset_iff, mem_alive, avail, available, row, col, minus, plus]

private theorem mem_star {α ι : Type} [DecidableEq α] [DecidableEq ι] {E : Finset α}
    {tags : α → Finset ι} {v : ι} {e : α} :
    e ∈ star E tags v ↔ e ∈ E ∧ v ∈ tags e := by
  simp [star]

private theorem card_row {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (r : Fin n) :
    (star (edges R C M P) boardTags (row r)).card =
      (univ.filter fun c : Fin n ↦ avail R C M P (r, c)).card := by
  classical
  refine card_bij (fun e _ ↦ e.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp [mem_star, mem_edges, boardTags, row, col, minus, plus] at h
    rcases h with ⟨h, rfl⟩
    simpa using h
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h' hd
    simp [mem_star, mem_edges, boardTags, row, col, minus, plus] at h h'
    exact Prod.ext (h.2.symm.trans h'.2) hd
  · intro c hc
    refine ⟨(r, c), ?_, rfl⟩
    simpa [mem_star, mem_edges, boardTags, row, col, minus, plus] using hc

private theorem card_col {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (c : Fin n) :
    (star (edges R C M P) boardTags (col c)).card =
      (univ.filter fun r : Fin n ↦ avail R C M P (r, c)).card := by
  classical
  refine card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp [mem_star, mem_edges, boardTags, row, col, minus, plus] at h
    rcases h with ⟨h, rfl⟩
    simpa using h
  · rintro ⟨a, b⟩ h ⟨r, d⟩ h' hd
    simp [mem_star, mem_edges, boardTags, row, col, minus, plus] at h h'
    exact Prod.ext hd (h.2.symm.trans h'.2)
  · intro r hr
    refine ⟨(r, c), ?_, rfl⟩
    simpa [mem_star, mem_edges, boardTags, row, col, minus, plus] using hr

private theorem card_minus {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (d : ZMod n) :
    (star (edges R C M P) boardTags (minus d)).card =
      (univ.filter fun e : Cell n ↦ avail R C M P e ∧ dm e = d).card := by
  classical
  congr 1
  ext e
  simp [mem_star, mem_edges, boardTags, row, col, minus, plus, eq_comm]

private theorem card_plus {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (d : ZMod n) :
    (star (edges R C M P) boardTags (plus d)).card =
      (univ.filter fun e : Cell n ↦ avail R C M P e ∧ dp e = d).card := by
  classical
  congr 1
  ext e
  simp [mem_star, mem_edges, boardTags, row, col, minus, plus, eq_comm]

private def Deg {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (lo hi : ℝ) : Prop :=
  open Classical in
  (∀ r ∉ R, let d := ((univ.filter fun c : Fin n ↦ avail R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
  (∀ c ∉ C, let d := ((univ.filter fun r : Fin n ↦ avail R C M P (r, c)).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
  (∀ x ∉ M, let d := ((univ.filter fun e : Cell n ↦ avail R C M P e ∧ dm e = x).card : ℝ); lo ≤ d ∧ d ≤ hi) ∧
  (∀ u ∉ P, let d := ((univ.filter fun e : Cell n ↦ avail R C M P e ∧ dp e = u).card : ℝ); lo ≤ d ∧ d ≤ hi)

private theorem deg_iff {n : ℕ} [NeZero n] (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (lo hi : ℝ) : Deg R C M P lo hi ↔
      ∀ v ∈ alive R C M P, lo ≤ ((star (edges R C M P) boardTags v).card : ℝ) ∧
        ((star (edges R C M P) boardTags v).card : ℝ) ≤ hi := by
  constructor
  · rintro ⟨hr, hc, hm, hp⟩ (r | c | d | d) hv
    · rw [show (Sum.inl r : Vertex n) = row r from rfl, card_row]
      exact hr r (mem_alive.mp hv)
    · rw [show (Sum.inr (Sum.inl c) : Vertex n) = col c from rfl, card_col]
      exact hc c (mem_alive.mp hv)
    · rw [show (Sum.inr (Sum.inr (Sum.inl d)) : Vertex n) = minus d from rfl, card_minus]
      exact hm d (mem_alive.mp hv)
    · rw [show (Sum.inr (Sum.inr (Sum.inr d)) : Vertex n) = plus d from rfl, card_plus]
      exact hp d (mem_alive.mp hv)
  · intro h
    exact ⟨fun r hr ↦ by simpa only [card_row] using h (row r) (mem_alive.mpr hr),
      fun c hc ↦ by simpa only [card_col] using h (col c) (mem_alive.mpr hc),
      fun d hd ↦ by simpa only [card_minus] using h (minus d) (mem_alive.mpr hd),
      fun d hd ↦ by simpa only [card_plus] using h (plus d) (mem_alive.mpr hd)⟩

private def isoQueens {n : ℕ} (S : Finset (Cell n)) : Finset (Cell n) :=
  S.filter fun e ↦ ∀ f ∈ S, f ≠ e →
    e.1 ≠ f.1 ∧ e.2 ≠ f.2 ∧ dm e ≠ dm f ∧ dp e ≠ dp f

private theorem mem_isoQueens {n : ℕ} {S : Finset (Cell n)} {e : Cell n} :
    e ∈ isoQueens S ↔ Isolated boardTags S e := by
  simp [isoQueens, Isolated, boardTags, row, col, minus, plus]
  grind

private theorem not_mem_image_iff {α β : Type} [DecidableEq β] {S : Finset α}
    {f : α → β} {x : β} :
    x ∉ S.image f ↔ ∀ e ∈ S, f e ≠ x := by
  simp [mem_image]

private theorem alive_update {n : ℕ} [NeZero n]
    (R C : Finset (Fin n)) (M P : Finset (ZMod n)) (S : Finset (Cell n))
    (v : Vertex n) :
    v ∈ alive (R ∪ (isoQueens S).image Prod.fst) (C ∪ (isoQueens S).image Prod.snd)
      (M ∪ (isoQueens S).image dm) (P ∪ (isoQueens S).image dp) ↔
        v ∈ alive R C M P ∧ ∀ e, Isolated boardTags S e → v ∉ boardTags e := by
  rcases v with r | c | d | d <;>
    simp only [mem_alive, available, mem_union, not_or, not_mem_image_iff, ← mem_isoQueens] <;>
      simp [boardTags, row, col, minus, plus, ne_comm]

private theorem edge_update {n : ℕ} [NeZero n]
    (R C : Finset (Fin n)) (M P : Finset (ZMod n)) (S : Finset (Cell n))
    (v : Vertex n)
    (hv : ∀ e, Isolated boardTags S e → v ∉ boardTags e) :
    star (edges (R ∪ (isoQueens S).image Prod.fst) (C ∪ (isoQueens S).image Prod.snd)
      (M ∪ (isoQueens S).image dm) (P ∪ (isoQueens S).image dp)) boardTags v =
        (star (edges R C M P) boardTags v).filter (fun e ↦ ¬ Hit boardTags v S e) := by
  ext e
  simp only [mem_filter, mem_star, mem_edges_iff, subset_iff, alive_update]
  constructor
  · rintro ⟨h, he⟩
    refine ⟨⟨fun x hx ↦ (h hx).1, he⟩, ?_⟩
    rintro ⟨f, hf, hd⟩
    exact hd (disjoint_left.mpr fun x hx hxf ↦
      (h (mem_erase.mp hx).2).2 f hf hxf)
  · rintro ⟨⟨h, he⟩, hn⟩
    refine ⟨fun x hx ↦ ⟨h hx, ?_⟩, he⟩
    intro f hf hxf
    by_cases hxv : x = v
    · exact hv f hf (hxv ▸ hxf)
    exact hn ⟨f, hf, fun hd ↦ (disjoint_left.mp hd) (mem_erase.mpr ⟨hxv, hx⟩) hxf⟩

private theorem loss_update {n : ℕ} [NeZero n]
    (R C : Finset (Fin n)) (M P : Finset (ZMod n)) (S : Finset (Cell n))
    (v : Vertex n)
    (hv : ∀ e, Isolated boardTags S e → v ∉ boardTags e) :
    ((star (edges (R ∪ (isoQueens S).image Prod.fst) (C ∪ (isoQueens S).image Prod.snd)
      (M ∪ (isoQueens S).image dm) (P ∪ (isoQueens S).image dp)) boardTags v).card : ℝ) =
      ((star (edges R C M P) boardTags v).card : ℝ) - loss (edges R C M P) boardTags v S := by
  rw [edge_update R C M P S v hv]
  unfold loss
  have h := card_filter_add_card_filter_not (s := star (edges R C M P) boardTags v)
    (Hit boardTags v S)
  have hcast := congrArg (fun k : ℕ ↦ (k : ℝ)) h
  push_cast at hcast
  linarith

private theorem combine : H1 → H2 → Nibble.UpperDegree := by
  intro h₁ h₂ n m R C M P D Δ δ
  dsimp only
  intro hn hm hR hC hM hP hδ hδhi hΔ hDΔ hDn hscale hdeg B hB hbad
  have hnpos : 0 < n := by omega
  letI : NeZero n := ⟨hnpos.ne'⟩
  have hD : 0 ≤ D := by linarith
  have hδ4 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ.le (by linarith)
  have hlarge : 1 ≤ δ * D := by
    have hpow : δ ^ 6 * D ^ 2 ≤ (δ * D) ^ 2 := by
      have hh := mul_le_mul_of_nonneg_right hδ4 (show 0 ≤ (δ * D) ^ 2 by positivity)
      nlinarith only [hh]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
    by_contra! hc
    have hsq := mul_le_mul_of_nonneg_right hc.le (mul_nonneg hδ.le hD)
    nlinarith only [hscale, hpow, hn1, hsq, hc]
  have hreg : Regular (edges R C M P) boardTags (alive R C M P) D Δ :=
    ⟨fun _ he ↦ mem_edges_iff.mp he, (deg_iff R C M P _ _).mp hdeg⟩
  have hsize : ((alive R C M P).card : ℝ) ≤ 4 * n := by
    have hcard : (alive R C M P).card ≤ (univ : Finset (Vertex n)).card :=
      card_le_card (subset_univ _)
    rw [card_univ] at hcard
    simp only [Vertex, Fintype.card_sum, Fintype.card_fin, ZMod.card] at hcard
    have hh : (alive R C M P).card ≤ 4 * n := by omega
    exact_mod_cast hh
  change ∑ S ∈ B, weight (edges R C M P) S (δ / D) ≤ 1 / 8
  refine concentrate h₁ h₂ (edges R C M P) boardTags (alive R C M P)
    D Δ δ n (boardLinear hn _) hreg hδ hδhi hlarge hΔ hDΔ hsize hscale B hB ?_
  intro S hS
  let R' := R ∪ (isoQueens S).image Prod.fst
  let C' := C ∪ (isoQueens S).image Prod.snd
  let M' := M ∪ (isoQueens S).image dm
  let P' := P ∪ (isoQueens S).image dp
  have hb : ¬ Deg R' C' M' P' 0 (upper D Δ δ) := hbad S hS
  rw [deg_iff] at hb
  push Not at hb
  obtain ⟨v, hv, hvbad⟩ := hb
  have hdeg' : upper D Δ δ <
      ((star (edges R' C' M' P') boardTags v).card : ℝ) := by
    have hnneg : 0 ≤ ((star (edges R' C' M' P') boardTags v).card : ℝ) := by positivity
    exact hvbad hnneg
  have hv' := (alive_update R C M P S v).mp hv
  exact ⟨v, hv'.1, loss_update R C M P S v hv'.2 ▸ hdeg'⟩

private def attackers {α ι : Type} [DecidableEq α] [DecidableEq ι] (E : Finset α)
    (tags : α → Finset ι) (v : ι) (f : α) : Finset α :=
  E.filter fun e ↦ ¬ Disjoint ((tags f).erase v) (tags e)

private def blockers {α ι : Type} [DecidableEq α] [DecidableEq ι] (E : Finset α)
    (tags : α → Finset ι) (e : α) : Finset α :=
  (E.erase e).filter (fun g ↦ ¬ Disjoint (tags e) (tags g))

private theorem blockers_size {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E : Finset α} {tags : α → Finset ι} {V : Finset ι} {D Δ : ℝ}
    (hlin : IsLinear E tags) (hreg : Regular E tags V D Δ) {e : α} (he : e ∈ E) :
    ((blockers E tags e).card : ℝ) ≤ 4 * (D + Δ) := by
  have hsub : blockers E tags e ⊆ (tags e).biUnion (star E tags) := by
    intro g hg
    obtain ⟨hg, h⟩ := mem_filter.mp hg
    obtain ⟨x, hx, hxg⟩ := not_disjoint_iff.mp h
    exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_of_mem_erase hg, hxg⟩⟩
  calc
    _ ≤ ∑ x ∈ tags e, ((star E tags x).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _x ∈ tags e, (D + Δ) :=
      sum_le_sum fun x hx ↦ (hreg.2 x (hreg.1 e he hx)).2
    _ = _ := by simp [hlin.1 e he] <;> ring

private theorem attackers_size {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E : Finset α} {tags : α → Finset ι} {V : Finset ι} {D Δ : ℝ}
    (hlin : IsLinear E tags) (hreg : Regular E tags V D Δ)
    {v : ι} {f : α} (hf : f ∈ star E tags v) :
    3 * (D - Δ) - 2 ≤ ((attackers E tags v f).card : ℝ) ∧
      ((attackers E tags v f).card : ℝ) ≤ 3 * (D + Δ) - 2 := by
  have hf' := mem_filter.mp hf
  let U := (tags f).erase v
  have hU : U.card = 3 := by
    dsimp [U]
    rw [card_erase_of_mem hf'.2, hlin.1 f hf'.1]
  let L := fun x ↦ (star E tags x).erase f
  have hdisj : (U : Set ι).PairwiseDisjoint L := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun e hxe hye ↦ ?_
    obtain ⟨hne, hxe⟩ := mem_erase.mp hxe
    have hye' := mem_filter.mp (mem_of_mem_erase hye)
    have hcl := hlin.2 f hf'.1 e hye'.1 (Ne.symm hne)
    exact hxy (card_le_one_iff.mp hcl
      (mem_inter.mpr ⟨mem_of_mem_erase hx, (mem_filter.mp hxe).2⟩)
      (mem_inter.mpr ⟨mem_of_mem_erase hy, hye'.2⟩))
  have hnot : f ∉ U.biUnion L := by
    intro h
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp h
    exact (mem_erase.mp hx).1 rfl
  have hA : attackers E tags v f = insert f (U.biUnion L) := by
    ext e
    simp only [attackers, mem_filter, not_disjoint_iff, mem_insert, mem_biUnion]
    constructor
    · rintro ⟨he, x, hx, hxe⟩
      by_cases h : e = f
      · exact Or.inl h
      · exact Or.inr ⟨x, hx, mem_erase.mpr ⟨h, mem_filter.mpr ⟨he, hxe⟩⟩⟩
    · rintro (rfl | ⟨x, hx, hxe⟩)
      · obtain ⟨x, hx⟩ : U.Nonempty := card_pos.mp (by omega)
        exact ⟨hf'.1, x, hx, mem_of_mem_erase hx⟩
      · exact ⟨(mem_filter.mp (mem_of_mem_erase hxe)).1, x, hx, (mem_filter.mp (mem_of_mem_erase hxe)).2⟩
  have hL (x : ι) (hx : x ∈ U) :
      ((L x).card : ℝ) + 1 = ((star E tags x).card : ℝ) := by
    have hfstar : f ∈ star E tags x := mem_filter.mpr ⟨hf'.1, mem_of_mem_erase hx⟩
    exact_mod_cast card_erase_add_one hfstar
  have hlo : ∑ _x ∈ U, (D - Δ - 1) ≤ ∑ x ∈ U, ((L x).card : ℝ) := by
    refine sum_le_sum fun x hx ↦ ?_
    have h := (hreg.2 x (hreg.1 f hf'.1 (mem_of_mem_erase hx))).1
    linarith [hL x hx]
  have hhi : ∑ x ∈ U, ((L x).card : ℝ) ≤ ∑ _x ∈ U, (D + Δ - 1) := by
    refine sum_le_sum fun x hx ↦ ?_
    have h := (hreg.2 x (hreg.1 f hf'.1 (mem_of_mem_erase hx))).2
    linarith [hL x hx]
  rw [hA, card_insert_of_notMem hnot, card_biUnion hdisj]
  push_cast
  simp only [sum_const, nsmul_eq_mul, hU, Nat.cast_ofNat] at hlo hhi
  constructor <;> linarith

private theorem forced_weight {α : Type} [DecidableEq α] {E F : Finset α}
    {e : α} (he : e ∈ E) (heF : e ∉ F) (hFE : F ⊆ E) (p : ℝ) :
    (∑ S ∈ E.powerset.filter (fun S ↦ e ∈ S ∧ Disjoint F S), weight E S p) =
      p * (1 - p) ^ F.card := by
  let Q := E \ insert e F
  have hins : insert e F ⊆ E := insert_subset_iff.mpr ⟨he, hFE⟩
  have hQC : Q.card + (F.card + 1) = E.card := by
    dsimp [Q]
    rw [card_sdiff_of_subset hins, ← card_insert_of_notMem heF]
    exact Nat.sub_add_cancel (card_le_card hins)
  have hnot {S : Finset α} (hS : S ∈ Q.powerset) : e ∉ S := by
    intro heS
    exact (mem_sdiff.mp (mem_powerset.mp hS heS)).2 (mem_insert_self _ _)
  have hsum : (∑ S ∈ Q.powerset,
      (p * (1 - p) ^ F.card) * weight Q S p) =
        ∑ S ∈ E.powerset.filter (fun S ↦ e ∈ S ∧ Disjoint F S), weight E S p := by
    refine sum_bij (fun S _ ↦ insert e S) ?_ ?_ ?_ ?_
    · intro S hS
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr
        ⟨he, (mem_powerset.mp hS).trans sdiff_subset⟩), mem_insert_self _ _, ?_⟩
      refine disjoint_left.mpr fun x hx hxS ↦ ?_
      rcases mem_insert.mp hxS with rfl | hxS
      · exact heF hx
      · exact (mem_sdiff.mp (mem_powerset.mp hS hxS)).2 (mem_insert_of_mem hx)
    · intro S hS T hT eq
      have h := congrArg (fun U : Finset α ↦ U.erase e) eq
      simpa only [erase_insert (hnot hS), erase_insert (hnot hT)] using h
    · intro T hT
      obtain ⟨hTE, heT, hFT⟩ := mem_filter.mp hT
      refine ⟨T.erase e, mem_powerset.mpr ?_, insert_erase heT⟩
      intro x hx
      obtain ⟨hne, hxT⟩ := mem_erase.mp hx
      exact mem_sdiff.mpr ⟨mem_powerset.mp hTE hxT, fun hi ↦
        (mem_insert.mp hi).elim hne (fun hF ↦ disjoint_left.mp hFT hF hxT)⟩
    · intro S hS
      have hle := card_le_card (mem_powerset.mp hS)
      have hexp : E.card - (S.card + 1) = F.card + (Q.card - S.card) := by omega
      rw [weight, weight, card_insert_of_notMem (hnot hS), hexp, pow_succ, pow_add]
      ring
  rw [← hsum, ← mul_sum]
  have htotal : ∑ S ∈ Q.powerset, weight Q S p = 1 := by
    simp only [weight, sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]
  rw [htotal, mul_one]

private theorem attack_prob {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E : Finset α} {tags : α → Finset ι} {V : Finset ι} {D Δ δ : ℝ}
    (hlin : IsLinear E tags) (hreg : Regular E tags V D Δ)
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10000) (hD : 1 ≤ D) (hDΔ : 10 * Δ ≤ D)
    {v : ι} {f : α} (hf : f ∈ star E tags v) :
    (δ / D) * (3 * (D - Δ) - 2) - 36 * δ ^ 2 ≤
      ∑ S ∈ E.powerset, weight E S (δ / D) * (if Hit tags v S f then 1 else 0) := by
  let p := δ / D
  have hDp : 0 < D := by linarith
  have hp : 0 ≤ p := div_nonneg hδ.le hDp.le
  have hp1 : p ≤ 1 := (div_le_one hDp).2 (by linarith)
  have hpD : p * D = δ := div_mul_cancel₀ δ hDp.ne'
  have hw (S : Finset α) : 0 ≤ weight E S p :=
    mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  let A := attackers E tags v f
  let F := fun e ↦ A.erase e ∪ blockers E tags e
  let good := fun e (S : Finset α) ↦ e ∈ S ∧ Disjoint (F e) S
  have hA (e : α) (he : e ∈ A) : e ∈ E := (mem_filter.mp he).1
  have hA4 : (A.card : ℝ) ≤ 4 * D := by
    have h := (attackers_size hlin hreg hf).2
    dsimp [A]
    linarith
  have hFsize (e : α) (he : e ∈ A) : ((F e).card : ℝ) ≤ 9 * D := by
    have hc : ((F e).card : ℝ) ≤ ((A.erase e).card : ℝ) + ((blockers E tags e).card : ℝ) := by
      exact_mod_cast card_union_le (A.erase e) (blockers E tags e)
    have hb := blockers_size hlin hreg (hA e he)
    have hd : ((A.erase e).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast card_le_card (erase_subset e A)
    linarith
  have hgoodHit (S : Finset α) (hS : S ∈ E.powerset) (e : α) (he : e ∈ A)
      (hg : good e S) : Hit tags v S f := by
    refine ⟨e, ⟨hg.1, ?_⟩, (mem_filter.mp he).2⟩
    intro g hgS hne
    by_contra hn
    have hblock : g ∈ blockers E tags e := mem_filter.mpr
      ⟨mem_erase.mpr ⟨hne, mem_powerset.mp hS hgS⟩, hn⟩
    exact (disjoint_left.mp hg.2) (mem_union_right _ hblock) hgS
  have hunique (S : Finset α) {e a : α} (he : good e S) (ha : a ∈ A) (hga : good a S) :
      a = e := by
    by_contra hne
    exact (disjoint_left.mp he.2) (mem_union_left _ (mem_erase.mpr ⟨hne, ha⟩)) hga.1
  have hind (S : Finset α) (hs : S ∈ E.powerset) :
      (∑ e ∈ A, if good e S then weight E S p else 0) ≤
        weight E S p * (if Hit tags v S f then 1 else 0) := by
    by_cases hex : ∃ e ∈ A, good e S
    · obtain ⟨e, he, hge⟩ := hex
      rw [sum_eq_single_of_mem e he, if_pos hge, if_pos (hgoodHit S hs e he hge), mul_one]
      intro a ha hne
      exact if_neg fun hga ↦ hne (hunique S hge ha hga)
    · push Not at hex
      rw [sum_eq_zero fun e he ↦ if_neg (hex e he)]
      split_ifs <;> simp [hw S]
  have hbound (e : α) (he : e ∈ A) :
      p * (1 - 9 * δ) ≤ ∑ S ∈ E.powerset, if good e S then weight E S p else 0 := by
    have hnot : e ∉ F e := by simp [F, blockers]
    have hsub : F e ⊆ E := by
      intro g hg
      rcases mem_union.mp hg with hg | hg
      · exact hA g (mem_of_mem_erase hg)
      · exact mem_of_mem_erase (mem_filter.mp hg).1
    rw [← sum_filter, forced_weight (hA e he) hnot hsub]
    apply mul_le_mul_of_nonneg_left _ hp
    have bern : 1 - ((F e).card : ℝ) * p ≤ (1 - p) ^ (F e).card := by
      simpa only [sub_eq_add_neg, mul_neg] using
        (one_add_mul_le_pow (a := -p) (show -2 ≤ -p by linarith) (F e).card)
    have hh := mul_le_mul_of_nonneg_right (hFsize e he) hp
    have hh' : (9 * D) * p = 9 * δ := by linarith [hpD]
    rw [hh'] at hh
    exact (by linarith : 1 - 9 * δ ≤ 1 - ((F e).card : ℝ) * p).trans bern
  have hpre : p * (3 * (D - Δ) - 2) - 36 * δ ^ 2 ≤
      (A.card : ℝ) * (p * (1 - 9 * δ)) := by
    have hlow := mul_le_mul_of_nonneg_left (attackers_size hlin hreg hf).1 hp
    have hhi := mul_le_mul_of_nonneg_right hA4 (show 0 ≤ p * (9 * δ) by positivity)
    have heq : (4 * D) * (p * (9 * δ)) = 36 * δ ^ 2 := by
      calc
        _ = 36 * δ * (p * D) := by ring
        _ = _ := by rw [hpD]; ring
    rw [heq] at hhi
    change p * (3 * (D - Δ) - 2) ≤ p * (A.card : ℝ) at hlow
    nlinarith only [hlow, hhi]
  calc
    _ ≤ (A.card : ℝ) * (p * (1 - 9 * δ)) := hpre
    _ = ∑ _e ∈ A, p * (1 - 9 * δ) := by simp
    _ ≤ ∑ e ∈ A, ∑ S ∈ E.powerset, if good e S then weight E S p else 0 :=
      sum_le_sum hbound
    _ = ∑ S ∈ E.powerset, ∑ e ∈ A, if good e S then weight E S p else 0 := sum_comm
    _ ≤ _ := sum_le_sum hind

private theorem expected_loss {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (E : Finset α) (tags : α → Finset ι) (V : Finset ι) (v : ι) (D Δ δ : ℝ)
    (hlin : IsLinear E tags) (hreg : Regular E tags V D Δ) (hv : v ∈ V)
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10000) (hlarge : 1 ≤ δ * D)
    (_hΔ : 0 ≤ Δ) (hDΔ : 10 * Δ ≤ D) :
    3 * δ * (1 - Δ / D) * ((star E tags v).card : ℝ) - 100 * δ ^ 2 * D ≤
      mean E tags v (δ / D) := by
  let p := δ / D
  have hD : 1 ≤ D := by
    by_contra! hc
    have := mul_le_mul_of_nonneg_left hc.le hδ.le
    linarith
  have hDp : 0 < D := by linarith
  have hpD : p * D = δ := div_mul_cancel₀ δ hDp.ne'
  have hp : 0 ≤ p := div_nonneg hδ.le hDp.le
  let T := star E tags v
  have hT : (T.card : ℝ) ≤ 2 * D := by
    have h := (hreg.2 v hv).2
    change ((star E tags v).card : ℝ) ≤ 2 * D
    linarith
  have hstep : (T.card : ℝ) * (p * (3 * (D - Δ) - 2) - 36 * δ ^ 2) ≤ mean E tags v p := by
    unfold mean
    rw [← nsmul_eq_mul, ← sum_const]
    calc
      _ ≤ ∑ f ∈ T, ∑ S ∈ E.powerset,
          weight E S p * (if Hit tags v S f then 1 else 0) :=
        sum_le_sum fun f hf ↦ attack_prob hlin hreg hδ hδhi hD hDΔ hf
      _ = ∑ S ∈ E.powerset, ∑ f ∈ T, weight E S p * (if Hit tags v S f then 1 else 0) :=
        sum_comm
      _ = _ := by
        refine sum_congr rfl fun S _ ↦ ?_
        rw [← mul_sum]
        congr 1
        simp only [loss, T, card_filter, Nat.cast_sum, apply_ite, Nat.cast_one, Nat.cast_zero]
  have hfirst : 3 * δ * (1 - Δ / D) = p * (3 * (D - Δ)) := by
    dsimp [p]
    field_simp
    <;> ring
  have hT1 := mul_le_mul_of_nonneg_left hT (show 0 ≤ 2 * p by positivity)
  have hT2 := mul_le_mul_of_nonneg_left hT (show 0 ≤ 36 * δ ^ 2 by positivity)
  have hδD := mul_le_mul_of_nonneg_left hlarge hδ.le
  rw [hfirst]
  change p * (3 * (D - Δ)) * (T.card : ℝ) - 100 * δ ^ 2 * D ≤ mean E tags v p
  nlinarith only [hstep, hT1, hT2, hδD, hpD, show 0 ≤ δ ^ 2 * D by positivity]

private def iso {α ι : Type} (tags : α → Finset ι) (S : Finset α) : Finset α :=
  S.filter (Isolated tags S)

private theorem mem_iso {α ι : Type} {tags : α → Finset ι} {S : Finset α} {e : α} :
    e ∈ iso tags S ↔ Isolated tags S e := by
  simp only [iso, mem_filter, Isolated, and_self_left]

private theorem iso_pair {α ι : Type} {tags : α → Finset ι} {S : Finset α} {e f : α}
    (he : e ∈ iso tags S) (hf : f ∈ iso tags S) (hne : f ≠ e) :
    Disjoint (tags e) (tags f) :=
  (mem_iso.mp he).2 f (mem_iso.mp hf).1 hne

private def hitsBy {α ι : Type} [DecidableEq α] [DecidableEq ι] (E : Finset α)
    (tags : α → Finset ι) (v : ι) (g : α) : Finset α :=
  (star E tags v).filter (fun f ↦ ¬ Disjoint ((tags f).erase v) (tags g))

private theorem hitsBy_card {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E : Finset α} {tags : α → Finset ι} (hlin : IsLinear E tags)
    (v : ι) {g : α} (hg : g ∈ E) : (hitsBy E tags v g).card ≤ 4 := by
  let F := fun x ↦ if x = v then (∅ : Finset α) else star (star E tags v) tags x
  have hsub : hitsBy E tags v g ⊆ (tags g).biUnion F := by
    intro f hf
    obtain ⟨hfv, hfd⟩ := mem_filter.mp hf
    obtain ⟨x, hx, hxg⟩ := not_disjoint_iff.mp hfd
    obtain ⟨hne, hxf⟩ := mem_erase.mp hx
    exact mem_biUnion.mpr ⟨x, hxg, by simp only [F, if_neg hne, mem_star, hfv, hxf, and_self]⟩
  have hF (x : ι) : (F x).card ≤ 1 := by
    by_cases hx : x = v
    · simp [F, hx]
    simp only [F, if_neg hx]
    apply card_le_one_iff.mpr
    intro e f he hf
    obtain ⟨heT, hex⟩ := mem_star.mp he
    obtain ⟨heE, hev⟩ := mem_star.mp heT
    obtain ⟨hfT, hfx⟩ := mem_star.mp hf
    obtain ⟨hfE, hfv⟩ := mem_star.mp hfT
    by_contra hne
    exact hx (card_le_one_iff.mp (hlin.2 e heE f hfE hne)
      (mem_inter.mpr ⟨hex, hfx⟩) (mem_inter.mpr ⟨hev, hfv⟩))
  have h := (card_le_card hsub).trans
    (card_biUnion_le_card_mul (tags g) F 1 (fun x _ ↦ hF x))
  simpa only [hlin.1 g hg, mul_one] using h

private theorem iso_insert_cases {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {tags : α → Finset ι} {S : Finset α} {a : α} (ha : a ∉ S) {g : α} :
    Isolated tags (insert a S) g ↔
      (g = a ∧ (∀ f ∈ S, Disjoint (tags a) (tags f))) ∨
        (Isolated tags S g ∧ Disjoint (tags g) (tags a)) := by
  constructor
  · intro hg
    rcases mem_insert.mp hg.1 with rfl | hgS
    · exact Or.inl ⟨rfl, fun f hf ↦ hg.2 f (mem_insert_of_mem hf)
        (fun hfa ↦ ha (hfa ▸ hf))⟩
    · exact Or.inr ⟨⟨hgS, fun f hf hne ↦ hg.2 f (mem_insert_of_mem hf) hne⟩,
        hg.2 a (mem_insert_self _ _) (fun h ↦ ha (h ▸ hgS))⟩
  · rintro (⟨rfl, h⟩ | ⟨hg, hga⟩)
    · refine ⟨mem_insert_self _ _, fun f hf hne ↦ ?_⟩
      exact h f ((mem_insert.mp hf).resolve_left hne)
    · refine ⟨mem_insert_of_mem hg.1, fun f hf hne ↦ ?_⟩
      rcases mem_insert.mp hf with rfl | hf
      · exact hga
      · exact hg.2 f hf hne

private theorem isolated_conflicts_card {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E : Finset α} {tags : α → Finset ι} (hlin : IsLinear E tags)
    (S : Finset α) {a : α} (ha : a ∈ E) :
    ((iso tags S).filter fun g ↦ ¬ Disjoint (tags g) (tags a)).card ≤ 4 := by
  let F := fun x ↦ star (iso tags S) tags x
  have hsub : (iso tags S).filter (fun g ↦ ¬ Disjoint (tags g) (tags a)) ⊆
      (tags a).biUnion F := by
    intro g hg
    obtain ⟨hgs, hg⟩ := mem_filter.mp hg
    obtain ⟨x, hxg, hxa⟩ := not_disjoint_iff.mp hg
    exact mem_biUnion.mpr ⟨x, hxa, mem_star.mpr ⟨hgs, hxg⟩⟩
  have hF (x : ι) : (F x).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro g f hg hf
    obtain ⟨hg, hxg⟩ := mem_star.mp hg
    obtain ⟨hf, hxf⟩ := mem_star.mp hf
    by_contra h
    exact disjoint_left.mp (iso_pair hg hf (Ne.symm h)) hxg hxf
  have h := (card_le_card hsub).trans
    (card_biUnion_le_card_mul (tags a) F 1 (fun x _ ↦ hF x))
  simpa only [hlin.1 a ha, mul_one] using h

private theorem loss_flip {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E : Finset α} {tags : α → Finset ι} (hlin : IsLinear E tags)
    (v : ι) (S : Finset α) (hS : S ⊆ E) (a : α) (haE : a ∈ E) (haS : a ∉ S) :
    |loss E tags v (insert a S) - loss E tags v S| ≤ 16 := by
  let T := star E tags v
  let W₀ := T.filter (Hit tags v S)
  let W₁ := T.filter (Hit tags v (insert a S))
  change |(W₁.card : ℝ) - (W₀.card : ℝ)| ≤ 16
  have h₁ : W₁ ⊆ W₀ ∪ hitsBy E tags v a := by
    intro f h
    obtain ⟨hf, g, hg, hc⟩ := mem_filter.mp h
    rcases (iso_insert_cases haS).mp hg with ⟨rfl, _⟩ | ⟨hg, _⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨hf, hc⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hf, g, hg, hc⟩)
  let K := (iso tags S).filter fun g ↦ ¬ Disjoint (tags g) (tags a)
  have h₂ : W₀ ⊆ W₁ ∪ K.biUnion (hitsBy E tags v) := by
    intro f h
    obtain ⟨hf, g, hg, hc⟩ := mem_filter.mp h
    by_cases hd : Disjoint (tags g) (tags a)
    · exact mem_union_left _ (mem_filter.mpr ⟨hf, g, (iso_insert_cases haS).mpr (Or.inr ⟨hg, hd⟩), hc⟩)
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨g, mem_filter.mpr ⟨mem_iso.mpr hg, hd⟩, mem_filter.mpr ⟨hf, hc⟩⟩)
  have hK : K.card ≤ 4 := isolated_conflicts_card hlin S haE
  have hKU : (K.biUnion (hitsBy E tags v)).card ≤ 16 :=
    (card_biUnion_le_card_mul K _ 4 fun g hg ↦
      hitsBy_card hlin v (hS (mem_iso.mp (mem_filter.mp hg).1).1)).trans
      (by omega)
  have hb₁ : W₁.card ≤ W₀.card + 4 := by
    have h := (card_le_card h₁).trans (card_union_le W₀ _)
    have hh := hitsBy_card hlin v haE
    omega
  have hb₀ : W₀.card ≤ W₁.card + 16 := by
    have h := (card_le_card h₂).trans (card_union_le W₁ _)
    omega
  have hc₁ : (W₁.card : ℝ) ≤ (W₀.card : ℝ) + 4 := by exact_mod_cast hb₁
  have hc₀ : (W₀.card : ℝ) ≤ (W₁.card : ℝ) + 16 := by exact_mod_cast hb₀
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def relevant {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (E : Finset α) (tags : α → Finset ι) (v : ι) : Finset α :=
  (star E tags v).biUnion (attackers E tags v)

private theorem relevant_subset {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (E : Finset α) (tags : α → Finset ι) (v : ι) :
    relevant E tags v ⊆ E := by
  intro e he
  obtain ⟨f, _, hef⟩ := mem_biUnion.mp he
  exact (mem_filter.mp hef).1

private theorem relevant_size {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E : Finset α} {tags : α → Finset ι} {V : Finset ι} {v : ι} {D Δ : ℝ}
    (hlin : IsLinear E tags) (hreg : Regular E tags V D Δ)
    (hv : v ∈ V) (hDΔ : 10 * Δ ≤ D) (hD : 0 ≤ D) :
    ((relevant E tags v).card : ℝ) ≤ 4 * D ^ 2 := by
  have hun : ((relevant E tags v).card : ℝ) ≤
      ∑ f ∈ star E tags v, ((attackers E tags v f).card : ℝ) := by
    exact_mod_cast (card_biUnion_le (s := star E tags v) (t := attackers E tags v))
  have hsum : (∑ f ∈ star E tags v, ((attackers E tags v f).card : ℝ)) ≤
      ((star E tags v).card : ℝ) * (33 / 10 * D) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun f hf ↦ ?_
    have h := (attackers_size hlin hreg hf).2
    linarith
  have hprod : ((star E tags v).card : ℝ) * (33 / 10 * D) ≤ 4 * D ^ 2 := by
    have h : ((star E tags v).card : ℝ) ≤ 11 / 10 * D := by linarith [(hreg.2 v hv).2]
    have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 33 / 10 * D by positivity)
    nlinarith only [hh, sq_nonneg D]
  exact hun.trans (hsum.trans hprod)

private def influence {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (B R : Finset α) (tags : α → Finset ι) : Finset α :=
  (iso tags R).biUnion fun e ↦ B.filter fun g ↦ ¬ Disjoint (tags e) (tags g)

private theorem influence_subset {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (B R : Finset α) (tags : α → Finset ι) : influence B R tags ⊆ B := by
  intro g hg
  obtain ⟨e, _, he⟩ := mem_biUnion.mp hg
  exact (mem_filter.mp he).1

private theorem influence_size {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E B R : Finset α} {tags : α → Finset ι} {V : Finset ι} {D Δ : ℝ}
    (hlin : IsLinear E tags) (hreg : Regular E tags V D Δ)
    (hB : B ⊆ E) (hR : R ⊆ E) (hDΔ : 10 * Δ ≤ D) (hD : 0 ≤ D) :
    ((influence B R tags).card : ℝ) ≤ 5 * D * (R.card : ℝ) := by
  have h₁ : ((influence B R tags).card : ℝ) ≤
      ∑ e ∈ iso tags R, ((B.filter fun g ↦ ¬ Disjoint (tags e) (tags g)).card : ℝ) := by
    exact_mod_cast (card_biUnion_le (s := iso tags R)
      (t := fun e ↦ B.filter fun g ↦ ¬ Disjoint (tags e) (tags g)))
  have h₂ : (∑ e ∈ iso tags R, ((B.filter fun g ↦ ¬ Disjoint (tags e) (tags g)).card : ℝ)) ≤
      ((iso tags R).card : ℝ) * (5 * D) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun e he ↦ ?_
    have heE := hR (mem_iso.mp he).1
    have hsub : (B.filter fun g ↦ ¬ Disjoint (tags e) (tags g)) ⊆
        (tags e).biUnion (star E tags) := by
      intro g hg
      obtain ⟨hg, hng⟩ := mem_filter.mp hg
      obtain ⟨x, hx, hxg⟩ := not_disjoint_iff.mp hng
      exact mem_biUnion.mpr ⟨x, hx, mem_star.mpr ⟨hB hg, hxg⟩⟩
    have hc : (((B.filter fun g ↦ ¬ Disjoint (tags e) (tags g)).card : ℕ) : ℝ) ≤
        ∑ x ∈ tags e, ((star E tags x).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    have hsum : (∑ x ∈ tags e, ((star E tags x).card : ℝ)) ≤ 4 * (D + Δ) := by
      calc
        _ ≤ ∑ _x ∈ tags e, (D + Δ) := sum_le_sum fun x hx ↦ (hreg.2 x (hreg.1 e heE hx)).2
        _ = _ := by simp [hlin.1 e heE]; ring
    linarith
  have h₃ : ((iso tags R).card : ℝ) ≤ (R.card : ℝ) := by
    exact_mod_cast card_filter_le R (Isolated tags R)
  calc
    _ ≤ ((iso tags R).card : ℝ) * (5 * D) := h₁.trans h₂
    _ ≤ (R.card : ℝ) * (5 * D) := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = _ := by ring

private theorem loss_restrict {α ι : Type} [DecidableEq α] [DecidableEq ι]
    {E R O : Finset α} {tags : α → Finset ι} {v : ι}
    (hR : R ⊆ relevant E tags v) (hO : O ⊆ E \ relevant E tags v) :
    loss E tags v (R ∪ O) =
      loss E tags v (R ∪ (O ∩ influence (E \ relevant E tags v) R tags)) := by
  let J := influence (E \ relevant E tags v) R tags
  have sub : R ∪ (O ∩ J) ⊆ R ∪ O := union_subset_union_right inter_subset_left
  have hOE : O ⊆ E := hO.trans sdiff_subset
  have hRE : R ⊆ E := hR.trans (relevant_subset E tags v)
  have hitIn (f e : α) (hf : f ∈ star E tags v) (he : e ∈ R ∪ O)
      (hc : ¬ Disjoint ((tags f).erase v) (tags e)) : e ∈ R := by
    rcases mem_union.mp he with he | he
    · exact he
    · have heA : e ∈ relevant E tags v :=
        mem_biUnion.mpr ⟨f, hf, mem_filter.mpr ⟨hOE he, hc⟩⟩
      exact ((mem_sdiff.mp (hO he)).2 heA).elim
  unfold loss
  congr 2
  ext f
  simp only [mem_filter]
  refine and_congr_right fun hf ↦ ?_
  constructor
  · rintro ⟨e, he, hc⟩
    have heR := hitIn f e hf he.1 hc
    exact ⟨e, ⟨mem_union_left _ heR, fun g hg hge ↦ he.2 g (sub hg) hge⟩, hc⟩
  · rintro ⟨e, he, hc⟩
    have heR := hitIn f e hf (sub he.1) hc
    refine ⟨e, ⟨mem_union_left _ heR, ?_⟩, hc⟩
    intro g hg hge
    by_contra hng
    have heIso : e ∈ iso tags R :=
      mem_iso.mpr ⟨heR, fun z hz hze ↦ he.2 z (mem_union_left _ hz) hze⟩
    rcases mem_union.mp hg with hg | hg
    · exact hng (he.2 g (mem_union_left _ hg) hge)
    · have hgJ : g ∈ J := mem_biUnion.mpr ⟨e, heIso, mem_filter.mpr ⟨hO hg, hng⟩⟩
      exact hng (he.2 g (mem_union_right _ (mem_inter.mpr ⟨hg, hgJ⟩)) hge)

private def w {α : Type} (E S : Finset α) (p : ℝ) : ℝ :=
  p ^ S.card * (1 - p) ^ (E.card - S.card)

private def avg {α : Type} (E : Finset α) (p : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ S ∈ E.powerset, w E S p * f S

private theorem avg_const {α : Type} (E : Finset α) (p c : ℝ) :
    avg E p (fun _ ↦ c) = c := by
  unfold avg w
  rw [← sum_mul, sum_pow_mul_eq_add_pow]
  simp

private theorem avg_mono {α : Type} {E : Finset α} {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) {f g : Finset α → ℝ}
    (h : ∀ S ⊆ E, f S ≤ g S) : avg E p f ≤ avg E p g := by
  exact sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left (h S (mem_powerset.mp hS))
    (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _))

private theorem avg_add {α : Type} (E : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    avg E p (fun S ↦ f S + g S) = avg E p f + avg E p g := by
  simp only [avg, mul_add, sum_add_distrib]

private theorem avg_insert {α : Type} [DecidableEq α] {E : Finset α} {a : α}
    (ha : a ∉ E) (p : ℝ) (f : Finset α → ℝ) :
    avg (insert a E) p f =
      (1 - p) * avg E p f + p * avg E p (fun S ↦ f (insert a S)) := by
  unfold avg
  rw [sum_powerset_insert ha, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun S hS ↦ ?_
    have hs := card_le_card (mem_powerset.mp hS)
    have hsub : E.card + 1 - S.card = E.card - S.card + 1 := by omega
    rw [w, w, card_insert_of_notMem ha, hsub, pow_succ]
    ring
  · refine sum_congr rfl fun S hS ↦ ?_
    have has : a ∉ S := fun h ↦ ha (mem_powerset.mp hS h)
    rw [w, w, card_insert_of_notMem ha, card_insert_of_notMem has,
      Nat.add_sub_add_right, pow_succ]
    ring

private def Flip {α : Type} [DecidableEq α] (E : Finset α)
    (f : Finset α → ℝ) (L : ℝ) : Prop :=
  ∀ S ⊆ E, ∀ a ∈ E, a ∉ S → |f (insert a S) - f S| ≤ L

private theorem step_bounds (p g a L : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hL : 0 ≤ L) (hg : |g| ≤ L) :
    let d₀ := -p * g
    let d₁ := (1 - p) * g
    (1 - p) * (a + d₀) ^ 2 + p * (a + d₁) ^ 2 ≤ a ^ 2 + p * L ^ 2 ∧
      (1 - p) * (a + d₀) ^ 4 + p * (a + d₁) ^ 4 ≤
        a ^ 4 + (8 * a ^ 2 + 3 * L ^ 2) * (p * L ^ 2) := by
  dsimp only
  let x := -p * g
  let y := (1 - p) * g
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hx : |x| ≤ L := by
    rw [show x = (-p) * g from rfl, abs_mul, abs_neg, abs_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left hg hp).trans (mul_le_of_le_one_left hL hp1)
  have hy : |y| ≤ L := by
    rw [show y = (1 - p) * g from rfl, abs_mul, abs_of_nonneg hq]
    exact (mul_le_mul_of_nonneg_left hg hq).trans (mul_le_of_le_one_left hL (by linarith))
  have hcenter : (1 - p) * x + p * y = 0 := by dsimp [x, y]; ring
  have hvar : (1 - p) * x ^ 2 + p * y ^ 2 ≤ p * L ^ 2 := by
    calc
      _ = p * (1 - p) * g ^ 2 := by dsimp [x, y]; ring
      _ ≤ p * (1 - p) * L ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp hq)
        rw [← sq_abs g]
        exact pow_le_pow_left₀ (abs_nonneg g) hg 2
      _ ≤ _ := by
        have h := mul_le_of_le_one_right (show 0 ≤ p * L ^ 2 by positivity)
          (show 1 - p ≤ 1 by linarith)
        nlinarith only [h]
  change (1 - p) * (a + x) ^ 2 + p * (a + y) ^ 2 ≤ a ^ 2 + p * L ^ 2 ∧
    (1 - p) * (a + x) ^ 4 + p * (a + y) ^ 4 ≤
      a ^ 4 + (8 * a ^ 2 + 3 * L ^ 2) * (p * L ^ 2)
  constructor
  · have h := congrArg (fun z : ℝ ↦ 2 * a * z) hcenter
    nlinarith only [h, hvar]
  · have shift (d : ℝ) (hd : |d| ≤ L) :
        (a + d) ^ 4 ≤ a ^ 4 + 4 * a ^ 3 * d + (8 * a ^ 2 + 3 * L ^ 2) * d ^ 2 := by
      have hds : d ^ 2 ≤ L ^ 2 := by
        rw [← sq_abs d]
        exact pow_le_pow_left₀ (abs_nonneg d) hd 2
      have h₁ := mul_le_mul_of_nonneg_right hds (sq_nonneg d)
      have h₂ : 0 ≤ d ^ 2 * (a - d) ^ 2 := by positivity
      nlinarith only [h₁, h₂]
    have h₀ := mul_le_mul_of_nonneg_left (shift x hx) hq
    have h₁ := mul_le_mul_of_nonneg_left (shift y hy) hp
    have h₂ := congrArg (fun z : ℝ ↦ 4 * a ^ 3 * z) hcenter
    have h₃ := mul_le_mul_of_nonneg_left hvar
      (show 0 ≤ 8 * a ^ 2 + 3 * L ^ 2 by positivity)
    nlinarith only [h₀, h₁, h₂, h₃]

private theorem offsetFourth {α : Type} [DecidableEq α] (E : Finset α) (p L : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hL : 0 ≤ L)
    (f : Finset α → ℝ) (hflip : Flip E f L) (a : ℝ) :
    avg E p (fun S ↦ (a + (f S - avg E p f)) ^ 4) ≤
      a ^ 4 + 8 * ((E.card : ℝ) * p) * L ^ 2 * a ^ 2 +
        (4 * ((E.card : ℝ) * p) ^ 2 + 3 * ((E.card : ℝ) * p)) * L ^ 4 := by
  induction E using Finset.induction_on generalizing f a with
  | empty =>
      simp [avg, w]
  | insert e E he ih =>
      let f₁ := fun S ↦ f (insert e S)
      let m₀ := avg E p f
      let m₁ := avg E p f₁
      let g := m₁ - m₀
      let x := -p * g
      let y := (1 - p) * g
      have hsub (S : Finset α) (hs : S ⊆ E) : S ⊆ insert e E :=
        hs.trans (subset_insert _ _)
      have hflip₀ : Flip E f L := fun S hs b hb hbs ↦
        hflip S (hsub S hs) b (mem_insert_of_mem hb) hbs
      have hflip₁ : Flip E f₁ L := by
        intro S hs b hb hbs
        have hbe : b ≠ e := fun eq ↦ he (eq ▸ hb)
        simpa only [f₁, insert_comm e b] using
          hflip (insert e S) (insert_subset_iff.mpr ⟨mem_insert_self _ _, hsub S hs⟩)
            b (mem_insert_of_mem hb) (by simp [hbe, hbs])
      have hg : |g| ≤ L := by
        have hdiff (S : Finset α) (hs : S ⊆ E) :
            |f₁ S - f S| ≤ L := hflip S (hsub S hs) e (mem_insert_self _ _) (fun h ↦ he (hs h))
        have h₁ : m₁ ≤ m₀ + L := by
          rw [show m₀ + L = avg E p (fun S ↦ f S + L) by rw [avg_add, avg_const]]
          exact avg_mono hp hp1 (fun S hs ↦ by linarith [(abs_le.mp (hdiff S hs)).2])
        have h₀ : m₀ ≤ m₁ + L := by
          rw [show m₁ + L = avg E p (fun S ↦ f₁ S + L) by rw [avg_add, avg_const]]
          exact avg_mono hp hp1 (fun S hs ↦ by linarith [(abs_le.mp (hdiff S hs)).1])
        exact abs_le.mpr ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
      have hmain := avg_insert he p f
      have h₀ : (fun S ↦ a + (f S - avg (insert e E) p f)) =
          fun S ↦ a + x + (f S - m₀) := by
        funext S
        rw [hmain]
        dsimp [x, g, m₀, m₁, f₁]
        ring
      have h₁ : (fun S ↦ a + (f (insert e S) - avg (insert e E) p f)) =
          fun S ↦ a + y + (f₁ S - m₁) := by
        funext S
        rw [hmain]
        dsimp [y, g, m₀, m₁, f₁]
        ring
      rw [avg_insert he, ← show
          (fun S ↦ (a + x + (f S - m₀)) ^ 4) =
            (fun S ↦ (a + (f S - avg (insert e E) p f)) ^ 4) from
          congrArg (fun φ : Finset α → ℝ ↦ fun S ↦ (φ S) ^ 4) h₀.symm,
        ← show (fun S ↦ (a + y + (f₁ S - m₁)) ^ 4) =
            (fun S ↦ (a + (f (insert e S) - avg (insert e E) p f)) ^ 4) from
          congrArg (fun φ : Finset α → ℝ ↦ fun S ↦ (φ S) ^ 4) h₁.symm,
        card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
      have h₀' := mul_le_mul_of_nonneg_left (ih f hflip₀ (a + x)) (sub_nonneg.mpr hp1)
      have h₁' := mul_le_mul_of_nonneg_left (ih f₁ hflip₁ (a + y)) hp
      have hb := step_bounds p g a L hp hp1 hL hg
      change (1 - p) * (a + x) ^ 2 + p * (a + y) ^ 2 ≤ _ ∧
        (1 - p) * (a + x) ^ 4 + p * (a + y) ^ 4 ≤ _ at hb
      have hb₂ := mul_le_mul_of_nonneg_left hb.1
        (show 0 ≤ 8 * ((E.card : ℝ) * p) * L ^ 2 by positivity)
      nlinarith only [h₀', h₁', hb₂, hb.2, show 0 ≤ p ^ 2 * L ^ 4 by positivity]

private theorem avg_mul {α : Type} (E : Finset α) (p c : ℝ) (f : Finset α → ℝ) :
    avg E p (fun S ↦ c * f S) = c * avg E p f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

private theorem avg_congr {α : Type} (E : Finset α) (p : ℝ) {f g : Finset α → ℝ}
    (h : ∀ S ⊆ E, f S = g S) : avg E p f = avg E p g := by
  exact sum_congr rfl fun S hs ↦ by rw [h S (mem_powerset.mp hs)]

private theorem avg_union {α : Type} [DecidableEq α] (A B : Finset α)
    (hAB : Disjoint A B) (p : ℝ) (f : Finset α → ℝ) :
    avg (A ∪ B) p f =
      avg A p (fun R ↦ avg B p (fun O ↦ f (R ∪ O))) := by
  induction A using Finset.induction_on generalizing f with
  | empty =>
      simp [avg, w]
  | insert a A ha ih =>
      have haB : a ∉ B := disjoint_left.mp hAB (mem_insert_self _ _)
      have hAB' : Disjoint A B := hAB.mono_left (subset_insert _ _)
      have haU : a ∉ A ∪ B := by simp [ha, haB]
      simp only [insert_union, avg_insert haU, avg_insert ha, ih hAB']

private theorem avg_restrict {α : Type} [DecidableEq α] {B J : Finset α}
    (hJ : J ⊆ B) (p : ℝ) (f : Finset α → ℝ)
    (hf : ∀ O ⊆ B, f O = f (O ∩ J)) :
    avg B p f = avg J p f := by
  have hB := union_sdiff_of_subset hJ
  have hdis : Disjoint J (B \ J) := disjoint_left.mpr fun x hx hj ↦ (mem_sdiff.mp hj).2 hx
  conv_lhs => rw [← hB, avg_union J (B \ J) hdis]
  refine avg_congr J p fun R hR ↦ ?_
  calc
    _ = avg (B \ J) p (fun _ ↦ f R) := by
      refine avg_congr (B \ J) p fun O hO ↦ ?_
      have hsub : R ∪ O ⊆ B := union_subset (hR.trans hJ) (hO.trans sdiff_subset)
      rw [hf _ hsub]
      congr 1
      ext e
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨he | he, hj⟩
        · exact he
        · exact ((mem_sdiff.mp (hO he)).2 hj).elim
      · exact fun he ↦ ⟨Or.inl he, hR he⟩
    _ = _ := avg_const _ _ _

private theorem avg_card {α : Type} [DecidableEq α] (E : Finset α) (p : ℝ) :
    avg E p (fun S ↦ (S.card : ℝ)) = (E.card : ℝ) * p := by
  induction E using Finset.induction_on with
  | empty => simp [avg, w]
  | insert e E he ih =>
      have h₁ : avg E p (fun S ↦ ((insert e S).card : ℝ)) =
          avg E p (fun S ↦ (S.card : ℝ) + 1) := by
        refine avg_congr E p fun S hs ↦ ?_
        rw [card_insert_of_notMem (fun h ↦ he (hs h)), Nat.cast_add, Nat.cast_one]
      rw [avg_insert he, h₁, avg_add, avg_const, ih, card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
      ring

private theorem avg_card_sq {α : Type} [DecidableEq α] (E : Finset α) (p : ℝ) :
    avg E p (fun S ↦ (S.card : ℝ) ^ 2) =
      ((E.card : ℝ) * p) ^ 2 + ((E.card : ℝ) * p) * (1 - p) := by
  induction E using Finset.induction_on with
  | empty => simp [avg, w]
  | insert e E he ih =>
      have h₁ : avg E p (fun S ↦ ((insert e S).card : ℝ) ^ 2) =
          avg E p (fun S ↦ (S.card : ℝ) ^ 2 + 2 * (S.card : ℝ) + 1) := by
        refine avg_congr E p fun S hs ↦ ?_
        rw [card_insert_of_notMem (fun h ↦ he (hs h)), Nat.cast_add, Nat.cast_one]
        ring
      rw [avg_insert he, h₁, avg_add, avg_add, avg_mul, avg_card, avg_const, ih,
        card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
      ring

private theorem fourth_add (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h : 0 ≤ (a - b) ^ 2 * (5 * (a + b) ^ 2 + 2 * a ^ 2 + 2 * b ^ 2) := by positivity
  nlinarith only [h]

private theorem avg_abs_bound {α : Type} (E : Finset α) (p L : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (f g : Finset α → ℝ)
    (h : ∀ S ⊆ E, |f S - g S| ≤ L) : |avg E p f - avg E p g| ≤ L := by
  have h₀ : avg E p f ≤ avg E p g + L := by
    rw [← avg_const E p L, ← avg_add]
    exact avg_mono hp hp1 fun S hs ↦ by linarith [(abs_le.mp (h S hs)).2]
  have h₁ : avg E p g ≤ avg E p f + L := by
    rw [← avg_const E p L, ← avg_add]
    exact avg_mono hp hp1 fun S hs ↦ by linarith [(abs_le.mp (h S hs)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem sparse_fourth {α : Type} [DecidableEq α] (E A : Finset α)
    (f : Finset α → ℝ) (p D δ : ℝ)
    (hA : A ⊆ E) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlarge : 1 ≤ δ * D) (hpD : p * D = δ)
    (hAsize : (A.card : ℝ) ≤ 4 * D ^ 2)
    (hflip : Flip E f 16)
    (hthin : ∀ R ⊆ A, ∃ J ⊆ E \ A, (J.card : ℝ) ≤ 5 * D * (R.card : ℝ) ∧
      ∀ O ⊆ E \ A, f (R ∪ O) = f (R ∪ (O ∩ J))) :
    avg E p (fun S ↦ (f S - avg E p f) ^ 4) ≤ 10 ^ 10 * δ ^ 2 * D ^ 2 := by
  let B := E \ A
  let F := fun R ↦ avg B p (fun O ↦ f (R ∪ O))
  let μ := avg E p f
  let z := δ * D
  have hz : 1 ≤ z := hlarge
  have hD : 0 < D := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hδ.le h
    linarith
  have hBE : B ⊆ E := sdiff_subset
  have hAB : Disjoint A B := disjoint_left.mpr fun _ ha hb ↦ (mem_sdiff.mp hb).2 ha
  have hU : A ∪ B = E := union_sdiff_of_subset hA
  have hμ : μ = avg A p F := by
    dsimp only [μ, F]
    conv_lhs => rw [← hU, avg_union _ _ hAB]
  have hflipF : Flip A F 16 := by
    intro R hR a ha hna
    apply avg_abs_bound B p 16 hp hp1
    intro O hO
    rw [insert_union]
    apply hflip (R ∪ O) (union_subset (hR.trans hA) (hO.trans hBE)) a (hA ha)
    exact fun h ↦ (mem_union.mp h).elim hna (fun ho ↦ (disjoint_left.mp hAB ha) (hO ho))
  have hAmean : 0 ≤ (A.card : ℝ) * p := by positivity
  have hAmean' : (A.card : ℝ) * p ≤ 4 * z := by
    have h := mul_le_mul_of_nonneg_right hAsize hp
    have heq : (4 * D ^ 2) * p = 4 * z := by
      calc
        _ = 4 * D * (p * D) := by ring
        _ = _ := by rw [hpD]; unfold z; ring
    exact h.trans_eq heq
  have hAmeanSq := pow_le_pow_left₀ hAmean hAmean' 2
  have hzSq : z ≤ z ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ z by linarith)]
  have hstage₁ : avg A p (fun R ↦ (F R - μ) ^ 4) ≤ 16 ^ 4 * (76 * z ^ 2) := by
    rw [hμ]
    have hm := offsetFourth A p 16 hp hp1 (by norm_num) F hflipF 0
    simp only [zero_add, zero_pow (by decide : 4 ≠ 0),
      zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add] at hm
    nlinarith only [hm, hAmean', hAmeanSq, hzSq]
  have hstage₂ (R : Finset α) (hR : R ⊆ A) :
      avg B p (fun O ↦ (f (R ∪ O) - F R) ^ 4) ≤
        16 ^ 4 * (100 * (R.card : ℝ) ^ 2 + 15 * (R.card : ℝ)) := by
    obtain ⟨J, hJ, hJsize, hJy⟩ := hthin R hR
    have hF : F R = avg J p (fun O ↦ f (R ∪ O)) := avg_restrict hJ p _ hJy
    have hrestr : ∀ O ⊆ B, (f (R ∪ O) - F R) ^ 4 = (f (R ∪ (O ∩ J)) - F R) ^ 4 := by
      intro O hO
      rw [hJy O hO]
    rw [avg_restrict hJ p _ hrestr, hF]
    have hflipJ : Flip J (fun O ↦ f (R ∪ O)) 16 := by
      intro O hO a ha hna
      calc
        _ = |f (insert a (R ∪ O)) - f (R ∪ O)| := by
          change |f (R ∪ insert a O) - f (R ∪ O)| = _
          rw [show R ∪ insert a O = insert a (R ∪ O) by ext x; simp [or_left_comm]]
        _ ≤ 16 := by
          apply hflip (R ∪ O) (union_subset (hR.trans hA) (hO.trans (hJ.trans hBE)))
            a (hBE (hJ ha))
          exact fun h ↦ (mem_union.mp h).elim
            (fun hr ↦ disjoint_left.mp hAB (hR hr) (hJ ha)) hna
    have hm := offsetFourth J p 16 hp hp1 (by norm_num) _ hflipJ 0
    simp only [zero_add, zero_pow (by decide : 4 ≠ 0),
      zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hm
    have hj : 0 ≤ (J.card : ℝ) * p := by positivity
    have hj' : (J.card : ℝ) * p ≤ 5 * (R.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hJsize hp
      calc
        _ ≤ (5 * D * (R.card : ℝ)) * p := h
        _ = 5 * δ * (R.card : ℝ) := by
          calc
            _ = 5 * (R.card : ℝ) * (p * D) := by ring
            _ = _ := by rw [hpD]; ring
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg R.card : (0 : ℝ) ≤ R.card)]
    have hjSq := pow_le_pow_left₀ hj hj' 2
    nlinarith only [hm, hj', hjSq]
  have hAcard : avg A p (fun R ↦ (R.card : ℝ)) ≤ 4 * z := by rwa [avg_card]
  have hAcardSq : avg A p (fun R ↦ (R.card : ℝ) ^ 2) ≤ 20 * z ^ 2 := by
    rw [avg_card_sq]
    have h := mul_le_of_le_one_right hAmean (show 1 - p ≤ 1 by linarith)
    nlinarith only [h, hAmeanSq, hAmean', hzSq]
  change avg E p (fun S ↦ (f S - μ) ^ 4) ≤ _
  conv_lhs => rw [← hU, avg_union A B hAB]
  have hin (R : Finset α) (hR : R ⊆ A) :
      avg B p (fun O ↦ (f (R ∪ O) - μ) ^ 4) ≤
        8 * (16 ^ 4 * (100 * (R.card : ℝ) ^ 2 + 15 * (R.card : ℝ)) + (F R - μ) ^ 4) := by
    calc
      _ ≤ avg B p (fun O ↦ 8 * ((f (R ∪ O) - F R) ^ 4 + (F R - μ) ^ 4)) := by
        refine avg_mono hp hp1 fun O _ ↦ ?_
        convert fourth_add (f (R ∪ O) - F R) (F R - μ) using 1 <;> ring
      _ ≤ _ := by
        rw [avg_mul, avg_add, avg_const]
        linarith [hstage₂ R hR]
  refine (avg_mono hp hp1 hin).trans ?_
  rw [avg_mul, avg_add, avg_mul, avg_add, avg_mul, avg_mul]
  dsimp only [z] at hzSq hAcard hAcardSq hstage₁
  nlinarith only [hAcard, hAcardSq, hstage₁, hzSq,
    show 0 ≤ δ ^ 2 * D ^ 2 by positivity]

private theorem fourth_loss {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (E : Finset α) (tags : α → Finset ι) (V : Finset ι) (v : ι) (D Δ δ : ℝ)
    (hlin : IsLinear E tags) (hreg : Regular E tags V D Δ) (hv : v ∈ V)
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10000) (hlarge : 1 ≤ δ * D)
    (_hΔ : 0 ≤ Δ) (hDΔ : 10 * Δ ≤ D) :
    ∑ S ∈ E.powerset, weight E S (δ / D) *
      (loss E tags v S - mean E tags v (δ / D)) ^ 4 ≤
        10 ^ 10 * δ ^ 2 * D ^ 2 := by
  let A := relevant E tags v
  let B := E \ A
  have hD : 1 ≤ D := by
    by_contra! hc
    have := mul_le_mul_of_nonneg_left hc.le hδ.le
    linarith
  have hDp : 0 < D := by linarith
  have hA : A ⊆ E := relevant_subset E tags v
  change avg E (δ / D) (fun S ↦ (loss E tags v S - avg E (δ / D) (loss E tags v)) ^ 4) ≤ _
  refine sparse_fourth E A (loss E tags v) (δ / D) D δ hA
    (div_nonneg hδ.le hDp.le) ((div_le_one hDp).2 (by linarith))
    hδ (by linarith) hlarge (div_mul_cancel₀ δ hDp.ne')
    (relevant_size hlin hreg hv hDΔ hDp.le) (loss_flip hlin v) ?_
  intro R hR
  exact ⟨influence B R tags, influence_subset B R tags,
    influence_size hlin hreg sdiff_subset (hR.trans hA) hDΔ hDp.le,
    fun O hO ↦ loss_restrict hR hO⟩

end
end

end UpperTail

private theorem upperDegree : Nibble.UpperDegree :=
  UpperTail.combine
    UpperTail.expected_loss
    UpperTail.fourth_loss
end

section
-- Credit: @bigdegenenergy

/-
Use the Bernoulli moments and the expected number of ordered conflicting pairs
to retain half the mass. Group the retained samples by isolated matching size.
Bound each fiber by the number of choices for its discarded edges.
-/

namespace Selection
open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

private def wt (p : ℝ) (E S : Finset α) : ℝ :=
  p ^ S.card * (1 - p) ^ (E.card - S.card)

private lemma wt_nn {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (E S : Finset α) :
    0 ≤ wt p E S := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

private lemma split_insert (p : ℝ) (E : Finset α) {a : α} (ha : a ∉ E)
    (f : Finset α → ℝ) :
    ∑ S ∈ (insert a E).powerset, wt p (insert a E) S * f S =
      (1 - p) * (∑ S ∈ E.powerset, wt p E S * f S) +
      p * (∑ S ∈ E.powerset, wt p E S * f (insert a S)) := by
  rw [Finset.sum_powerset_insert ha, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro S hS
    have hcard := card_le_card (mem_powerset.mp hS)
    rw [wt, wt, card_insert_of_notMem ha, Nat.succ_sub hcard, pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro S hS
    have haS : a ∉ S := fun h ↦ ha (mem_powerset.mp hS h)
    rw [wt, wt, card_insert_of_notMem ha, card_insert_of_notMem haS,
      Nat.succ_sub_succ_eq_sub, pow_succ]
    ring

private lemma wt_total (p : ℝ) (E : Finset α) :
    ∑ S ∈ E.powerset, wt p E S = 1 := by
  induction E using Finset.induction_on with
  | empty => simp [wt]
  | insert a E ha ih =>
    simpa [ih] using split_insert p E ha (fun _ ↦ 1)

private lemma wt_contains (p : ℝ) (E T : Finset α) (hT : T ⊆ E) :
    ∑ S ∈ E.powerset, wt p E S * (if T ⊆ S then 1 else 0) = p ^ T.card := by
  induction E using Finset.induction_on generalizing T with
  | empty =>
    have : T = ∅ := subset_empty.mp hT
    subst T
    simp [wt]
  | insert a E ha ih =>
    rw [split_insert p E ha]
    by_cases haT : a ∈ T
    · have hzero : (∑ S ∈ E.powerset, wt p E S * (if T ⊆ S then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro S hS
        have : ¬ T ⊆ S := fun h ↦ ha (mem_powerset.mp hS (h haT))
        simp [this]
      have hErase : T.erase a ⊆ E := by
        intro b hb
        have hb' := mem_erase.mp hb
        exact (mem_insert.mp (hT hb'.2)).resolve_left hb'.1
      have hterm : (∑ S ∈ E.powerset, wt p E S * (if T ⊆ insert a S then 1 else 0)) =
          ∑ S ∈ E.powerset, wt p E S * (if T.erase a ⊆ S then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro S hS
        have hiff : T ⊆ insert a S ↔ T.erase a ⊆ S := by
          constructor
          · intro h b hb
            have hb' := mem_erase.mp hb
            exact (mem_insert.mp (h hb'.2)).resolve_left hb'.1
          · intro h b hb
            by_cases hba : b = a
            · simp [hba]
            · exact mem_insert_of_mem (h (mem_erase.mpr ⟨hba, hb⟩))
        by_cases h : T ⊆ insert a S
        · simp only [if_pos h, if_pos (hiff.mp h)]
        · simp only [if_neg h, if_neg (fun hh ↦ h (hiff.mpr hh))]
      rw [hzero, hterm, ih _ hErase, mul_zero, zero_add, ← pow_succ']
      congr 1
      have hpos : 0 < T.card := Finset.card_pos.mpr ⟨a, haT⟩
      rw [card_erase_of_mem haT]
      omega
    · have hTE : T ⊆ E := by
        intro b hb
        exact (mem_insert.mp (hT hb)).resolve_left (fun h ↦ haT (h ▸ hb))
      have hterm : (∑ S ∈ E.powerset, wt p E S * (if T ⊆ insert a S then 1 else 0)) =
          ∑ S ∈ E.powerset, wt p E S * (if T ⊆ S then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro S hS
        have hiff : T ⊆ insert a S ↔ T ⊆ S := by
          constructor
          · intro h b hb
            exact (mem_insert.mp (h hb)).resolve_left (fun hba ↦ haT (hba ▸ hb))
          · exact fun h ↦ h.trans (subset_insert _ _)
        by_cases h : T ⊆ insert a S
        · simp only [if_pos h, if_pos (hiff.mp h)]
        · simp only [if_neg h, if_neg (fun hh ↦ h (hiff.mpr hh))]
      rw [hterm, ih _ hTE]
      ring

private lemma wt_moments (p : ℝ) (E : Finset α) :
    (∑ S ∈ E.powerset, wt p E S * ((S.card : ℝ) - p * E.card)) = 0 ∧
    (∑ S ∈ E.powerset, wt p E S * ((S.card : ℝ) - p * E.card) ^ 2) =
      p * (1 - p) * E.card := by
  induction E using Finset.induction_on with
  | empty => simp [wt]
  | insert a E ha ih =>
    have hshift (b : ℝ) :
        (∑ S ∈ E.powerset, wt p E S * (((S.card : ℝ) - p * E.card) + b)) = b := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ih.1, wt_total, one_mul,
        zero_add]
    have hshiftSq (b : ℝ) :
        (∑ S ∈ E.powerset, wt p E S * (((S.card : ℝ) - p * E.card) + b) ^ 2) =
          p * (1 - p) * E.card + b ^ 2 := by
      calc
        _ = ∑ S ∈ E.powerset, (wt p E S * ((S.card : ℝ) - p * E.card)^2 +
            wt p E S * ((S.card : ℝ) - p * E.card) * (2*b) + wt p E S * b^2) := by
          apply sum_congr rfl
          intro S _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.sum_mul, ih.1, ih.2, wt_total]
          ring
    have hcard0 (S : Finset α) :
        (S.card : ℝ) - p * (insert a E).card = ((S.card : ℝ) - p * E.card) + (-p) := by
      rw [card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      ring
    have hcard1 (S : Finset α) (hS : S ∈ E.powerset) :
        ((insert a S).card : ℝ) - p * (insert a E).card =
          ((S.card : ℝ) - p * E.card) + (1-p) := by
      rw [card_insert_of_notMem (fun h ↦ ha (mem_powerset.mp hS h)),
        card_insert_of_notMem ha, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      ring
    have hconvert (j : ℕ) :
        (∑ S ∈ (insert a E).powerset, wt p (insert a E) S *
          ((S.card : ℝ) - p * (insert a E).card)^j) =
          (1-p) * (∑ S ∈ E.powerset, wt p E S * (((S.card : ℝ) - p * E.card) + (-p))^j) +
          p * (∑ S ∈ E.powerset, wt p E S * (((S.card : ℝ) - p * E.card) + (1-p))^j) := by
      rw [split_insert p E ha]
      congr 1
      · congr 1
        exact sum_congr rfl fun S _ ↦ by rw [hcard0 S]
      · congr 1
        exact sum_congr rfl fun S hS ↦ by rw [hcard1 S hS]
    constructor
    · simpa only [pow_one, hshift, show (1-p)*(-p)+p*(1-p) = 0 by ring] using hconvert 1
    · rw [hconvert, hshiftSq, hshiftSq, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      ring

private def isolated (adj : α → α → Prop) [DecidableRel adj] (S : Finset α) : Finset α :=
  S.filter fun x ↦ ∀ y ∈ S, y ≠ x → ¬ adj x y

private lemma loss_le_pairs (adj : α → α → Prop) [DecidableRel adj]
    (S E : Finset α) (hSE : S ⊆ E) :
    ((S.card - (isolated adj S).card : ℕ) : ℝ) ≤
      ∑ x ∈ E, ∑ y ∈ (E.erase x).filter (adj x),
        (if ({x, y} : Finset α) ⊆ S then 1 else 0) := by
  let bad := S.filter fun x ↦ ¬ ∀ y ∈ S, y ≠ x → ¬ adj x y
  let pairs := fun x ↦ ∑ y ∈ (E.erase x).filter (adj x),
    (if ({x, y} : Finset α) ⊆ S then (1 : ℝ) else 0)
  have hiso : isolated adj S ⊆ S := by
    intro x hx
    simp only [isolated, mem_filter] at hx
    exact hx.1
  have hbad : S \ isolated adj S = bad := by
    ext x
    simp only [bad, mem_sdiff, isolated, mem_filter]
    tauto
  calc
    _ = (bad.card : ℝ) := by rw [← card_sdiff_of_subset hiso, hbad]
    _ = ∑ x ∈ bad, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ bad, pairs x := by
      apply sum_le_sum
      intro x hx
      have hxS := (mem_filter.mp hx).1
      have hxBad := (mem_filter.mp hx).2
      push Not at hxBad
      obtain ⟨y, hy, hyx, hadj⟩ := hxBad
      have hyF : y ∈ (E.erase x).filter (adj x) := mem_filter.mpr ⟨mem_erase.mpr ⟨hyx, hSE hy⟩, hadj⟩
      have hyS : ({x,y} : Finset α) ⊆ S := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hxS
        · simpa only [mem_singleton.mp hz] using hy
      simpa only [pairs, if_pos hyS] using
        (single_le_sum (f := fun y ↦ if ({x,y} : Finset α) ⊆ S then (1 : ℝ) else 0)
          (fun y _ ↦ by split <;> norm_num) hyF)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hSE)
      fun x _ _ ↦ sum_nonneg fun y _ ↦ by split <;> norm_num

private lemma mean_loss_le {p B : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (adj : α → α → Prop) [DecidableRel adj] (E : Finset α)
    (hB : ∀ x ∈ E, (((E.erase x).filter (adj x)).card : ℝ) ≤ B) :
    ∑ S ∈ E.powerset, wt p E S * ((S.card - (isolated adj S).card : ℕ) : ℝ) ≤
      E.card * B * p^2 := by
  calc
    _ ≤ ∑ S ∈ E.powerset, wt p E S *
        (∑ x ∈ E, ∑ y ∈ (E.erase x).filter (adj x),
          (if ({x,y} : Finset α) ⊆ S then 1 else 0)) :=
      sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left
        (loss_le_pairs adj S E (mem_powerset.mp hS)) (wt_nn hp hp' E S)
    _ = ∑ x ∈ E, ∑ y ∈ (E.erase x).filter (adj x), p^2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro y hy
      have hy' := mem_erase.mp (mem_filter.mp hy).1
      have hxy : ({x,y} : Finset α) ⊆ E := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hx
        · exact mem_singleton.mp hz ▸ hy'.2
      rw [wt_contains p E _ hxy, card_insert_of_notMem, card_singleton]
      simpa using hy'.1.symm
    _ ≤ ∑ x ∈ E, B * p^2 := by
      apply sum_le_sum
      intro x hx
      simpa using mul_le_mul_of_nonneg_right (hB x hx) (sq_nonneg p)
    _ = _ := by simp; ring

private lemma filtered_mass_bound {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (E : Finset α) (f : Finset α → ℝ) (hf : ∀ S, 0 ≤ f S) {a b : ℝ}
    (ha : 0 < a) (hb : (∑ S ∈ E.powerset, wt p E S * f S) ≤ a*b) :
    (∑ S ∈ E.powerset.filter (fun S ↦ a < f S), wt p E S) ≤ b := by
  apply le_of_mul_le_mul_left _ ha
  calc
    a * (∑ S ∈ E.powerset.filter (fun S ↦ a < f S), wt p E S) =
        ∑ S ∈ E.powerset.filter (fun S ↦ a < f S), wt p E S * a := by rw [mul_comm, sum_mul]
    _ ≤ ∑ S ∈ E.powerset.filter (fun S ↦ a < f S), wt p E S * f S :=
      sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left (mem_filter.mp hS).2.le (wt_nn hp hp' E S)
    _ ≤ ∑ S ∈ E.powerset, wt p E S * f S :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ ↦ mul_nonneg (wt_nn hp hp' E S) (hf S)
    _ ≤ _ := hb

private lemma trim_good {a b : ℝ}
    (E G : Finset (Finset α))
    (hGE : G ⊆ E)
    (f g : Finset α → ℝ) (w : Finset α → ℝ) (hw : ∀ S, 0 ≤ w S)
    (hG : (3/4 : ℝ) ≤ ∑ S ∈ G, w S)
    (hf : (∑ S ∈ E.filter (fun S ↦ a < f S), w S) ≤ 1/8)
    (hg : (∑ S ∈ E.filter (fun S ↦ b < g S), w S) ≤ 1/8) :
    (1/2 : ℝ) ≤ ∑ S ∈ G.filter (fun S ↦ f S ≤ a ∧ g S ≤ b), w S := by
  have hsplit := sum_filter_add_sum_filter_not G (fun S ↦ f S ≤ a ∧ g S ≤ b) w
  have hsub : G.filter (fun S ↦ ¬ (f S ≤ a ∧ g S ≤ b)) ⊆
      E.filter (fun S ↦ a < f S) ∪ E.filter (fun S ↦ b < g S) := by
    intro S hS
    have hSE := hGE (mem_filter.mp hS).1
    have hb := (mem_filter.mp hS).2
    simp only [mem_union, mem_filter, hSE, true_and]
    push Not at hb
    by_cases h : a < f S
    · exact Or.inl h
    · exact Or.inr (hb (le_of_not_gt h))
  have hbad := sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ ↦ hw S)
  have hu := sum_union_inter (s₁ := E.filter (fun S ↦ a < f S))
    (s₂ := E.filter (fun S ↦ b < g S)) (f := w)
  have hi : 0 ≤ ∑ S ∈ E.filter (fun S ↦ a < f S) ∩ E.filter (fun S ↦ b < g S), w S :=
    sum_nonneg fun S _ ↦ hw S
  linarith only [hsplit, hbad, hu, hi, hG, hf, hg]

omit [DecidableEq α] in
private lemma wt_le_exp {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (E S : Finset α) {r : ℕ} (hr : r ≤ S.card) (hSE : S ⊆ E) :
    wt p E S ≤ p^r * Real.exp (-(p * E.card - p * r)) := by
  have hcard := card_le_card hSE
  have hpow : p ^ (S.card - r) ≤ (1-p) ^ (S.card - r) :=
    pow_le_pow_left₀ hp (by linarith) _
  calc
    wt p E S = p^r * (p^(S.card-r) * (1-p)^(E.card-S.card)) := by
      rw [wt, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hr]
    _ ≤ p^r * ((1-p)^(S.card-r) * (1-p)^(E.card-S.card)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow (pow_nonneg (by linarith only [hp']) _))
        (pow_nonneg hp _)
    _ = p^r * (1-p)^(E.card-r) := by
      rw [← pow_add, show S.card-r+(E.card-S.card) = E.card-r by omega]
    _ ≤ p^r * Real.exp (-(p * E.card - p * r)) := by
      have hexp : 1-p ≤ Real.exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
      have hre : ((E.card-r : ℕ) : ℝ) * (-p) = -(p * E.card - p * r) := by
        rw [Nat.cast_sub (hr.trans hcard)]
        ring
      rw [← hre, Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) hexp _) (pow_nonneg hp _)

private lemma small_sets_card (E : Finset α) {t n : ℕ} (ht : t < n)
    (hE : E.card ≤ n^2) :
    (E.powerset.filter fun S ↦ S.card ≤ t).card ≤ n * n^(2*t) := by
  have hn : 1 ≤ n := by omega
  have heq : E.powerset.filter (fun S ↦ S.card ≤ t) =
      (range (t+1)).biUnion (fun k ↦ E.powersetCard k) := by
    ext S
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · intro h
      exact ⟨S.card, by omega, h.1, rfl⟩
    · rintro ⟨k, hk, hSE, rfl⟩
      exact ⟨hSE, by omega⟩
  rw [heq]
  calc
    _ ≤ ∑ k ∈ range (t+1), (E.powersetCard k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ range (t+1), n^(2*t) := by
      apply sum_le_sum
      intro k hk
      rw [card_powersetCard, pow_mul]
      exact (Nat.choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left hE _).trans (Nat.pow_le_pow_right (by positivity) (by
          have := mem_range.mp hk
          omega)))
    _ ≤ _ := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)

private lemma extract_images {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (E : Finset α) (K : Finset (Finset α)) (imageOf : Finset α → Finset α)
    {n t : ℕ} (ht : t < n) (hE : E.card ≤ n^2)
    (hK : K ⊆ E.powerset) (hmass : (1/2 : ℝ) ≤ ∑ S ∈ K, wt p E S)
    (hsub : ∀ S ∈ K, imageOf S ⊆ S)
    (hsize : ∀ S ∈ K, 1 ≤ (imageOf S).card ∧ (imageOf S).card ≤ n)
    (hloss : ∀ S ∈ K, S.card - (imageOf S).card ≤ t) :
    ∃ r : ℕ, ∃ F : Finset (Finset α),
      0 < F.card ∧ (∀ M ∈ F, ∃ S ∈ K, imageOf S = M) ∧
      (∀ M ∈ F, M.card = r) ∧
      -(r : ℝ) * Real.log p + p * E.card - p * r -
        (2*(t : ℝ)+2) * Real.log (n : ℝ) - 1 ≤ Real.log (F.card : ℝ) := by
  have hn : 0 < n := by omega
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let sizeOf := fun S : Finset α ↦ (imageOf S).card
  let sizes := Icc 1 n
  let mass := fun r ↦ ∑ S ∈ K.filter (fun S ↦ sizeOf S = r), wt p E S
  have hmap : (K : Set (Finset α)).MapsTo sizeOf sizes := by
    intro S hS
    exact mem_Icc.mpr (hsize S hS)
  have htotal : ∑ r ∈ sizes, mass r = ∑ S ∈ K, wt p E S :=
    sum_fiberwise_of_maps_to hmap _
  have havg : (∑ _r ∈ sizes, (1 / (2*(n : ℝ)))) ≤ ∑ r ∈ sizes, mass r := by
    rw [htotal]
    simpa only [sizes, Nat.card_Icc, Nat.add_sub_cancel, sum_const, nsmul_eq_mul,
      show (n : ℝ) * (1 / (2*(n : ℝ))) = 1/2 by field_simp] using hmass
  have hsizes : sizes.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  obtain ⟨r, hr, hrmass⟩ := exists_le_of_sum_le hsizes havg
  let L := K.filter fun S ↦ sizeOf S = r
  let F := L.image imageOf
  have hLm : (1 / (2*(n : ℝ))) ≤ ∑ S ∈ L, wt p E S := hrmass
  have hLne : L.Nonempty := by
    by_contra h
    have h₀ := not_nonempty_iff_eq_empty.mp h
    rw [h₀, sum_empty] at hLm
    exact (not_le_of_gt (by positivity)) hLm
  have hFpos : 0 < F.card := card_pos.mpr (hLne.image _)
  refine ⟨r, F, hFpos, ?_, ?_, ?_⟩
  · intro M hM
    obtain ⟨S, hS, hSM⟩ := mem_image.mp hM
    exact ⟨S, (mem_filter.mp hS).1, hSM⟩
  · intro M hM
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hM
    exact (mem_filter.mp hS).2
  have hLc : L.card ≤ F.card * (n * n^(2*t)) := by
    rw [card_eq_sum_card_image imageOf L]
    calc
      _ ≤ ∑ _M ∈ F, n * n^(2*t) := by
        apply sum_le_sum
        intro M _hM
        apply le_trans _ (small_sets_card E ht hE)
        apply card_le_card_of_injOn (fun S ↦ S \ M)
        · intro S hS
          obtain ⟨hSL, hEq⟩ := mem_filter.mp hS
          have hSK := (mem_filter.mp hSL).1
          refine mem_filter.mpr ⟨mem_powerset.mpr ((sdiff_subset).trans
            (mem_powerset.mp (hK hSK))), ?_⟩
          rw [← hEq, card_sdiff_of_subset (hsub S hSK)]
          exact hloss S hSK
        · intro A hA B hB hAB
          have hRA := mem_filter.mp hA
          have hRB := mem_filter.mp hB
          have hMA : M ⊆ A := hRA.2 ▸ hsub A (mem_filter.mp hRA.1).1
          have hMB : M ⊆ B := hRB.2 ▸ hsub B (mem_filter.mp hRB.1).1
          calc
            A = A \ M ∪ M := (sdiff_union_of_subset hMA).symm
            _ = B \ M ∪ M := by exact congrArg (fun T : Finset α ↦ T ∪ M) hAB
            _ = B := sdiff_union_of_subset hMB
      _ = _ := by simp [F]
  let w := p^r * Real.exp (-(p * E.card - p * r))
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hmassUB : ∑ S ∈ L, wt p E S ≤ (F.card : ℝ) * ((n : ℝ) * (n : ℝ)^(2*t)) * w := by
    calc
      _ ≤ ∑ _S ∈ L, w := by
        apply sum_le_sum
        intro S hS
        obtain ⟨hSK, hSr⟩ := mem_filter.mp hS
        apply wt_le_exp hp.le hp' E S _ (mem_powerset.mp (hK hSK))
        exact hSr ▸ card_le_card (hsub S hSK)
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hw
        exact_mod_cast hLc
  have hlarge : 1 ≤ 2*(n : ℝ) * ((F.card : ℝ) * ((n : ℝ) * (n : ℝ)^(2*t)) * w) :=
    (div_le_iff₀ (by positivity : 0 < 2*(n : ℝ))).mp (hLm.trans hmassUB) |>.trans_eq (mul_comm _ _)
  have hl := Real.log_le_log (by norm_num) hlarge
  have hFr : (0 : ℝ) < F.card := Nat.cast_pos.mpr hFpos
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hnPow : (n : ℝ)^(2*t) ≠ 0 := pow_ne_zero _ hnr.ne'
  have hC₀ := mul_ne_zero hnr.ne' hnPow
  have hC₁ := mul_ne_zero hFr.ne' hC₀
  have hw₀ : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne') (Real.exp_ne_zero _)
  rw [Real.log_one, Real.log_mul (mul_ne_zero htwo hnr.ne') (mul_ne_zero hC₁ hw₀),
    Real.log_mul htwo hnr.ne', Real.log_mul hC₁ hw₀, Real.log_mul hFr.ne' hC₀,
    Real.log_mul hnr.ne' hnPow] at hl
  dsimp only [w] at hl
  rw [Real.log_mul (pow_ne_zero _ hp.ne') (Real.exp_ne_zero _),
    Real.log_pow, Real.log_pow, Real.log_exp, Nat.cast_mul, Nat.cast_ofNat] at hl
  linarith only [hl, hlog2]

private abbrev dm {n : ℕ} (x : Fin n × Fin n) : ZMod n :=
  (x.2.val : ZMod n) - (x.1.val : ZMod n)

private abbrev dp {n : ℕ} (x : Fin n × Fin n) : ZMod n :=
  (x.2.val : ZMod n) + (x.1.val : ZMod n)

private def adjacent {n : ℕ} (x y : Fin n × Fin n) : Prop :=
  x.1 = y.1 ∨ x.2 = y.2 ∨ dm x = dm y ∨ dp x = dp y

private instance {n : ℕ} : DecidableRel (@adjacent n) := fun x y ↦ by
  unfold adjacent
  infer_instance

private abbrev avail {n : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    (x : Fin n × Fin n) : Prop :=
  x.1 ∉ R ∧ x.2 ∉ C ∧ dm x ∉ M ∧ dp x ∉ P

private lemma torus_degrees {n m : ℕ} (R C : Finset (Fin n)) (M P : Finset (ZMod n))
    {D Δ : ℝ} (hr : R.card + m = n) (hc : C.card + m = n) (hm : 1 ≤ m)
    (hR : ∀ r ∉ R, D-Δ ≤ ((univ.filter fun c ↦ avail R C M P (r,c)).card : ℝ) ∧
      ((univ.filter fun c ↦ avail R C M P (r,c)).card : ℝ) ≤ D+Δ)
    (hC : ∀ c ∉ C, ((univ.filter fun r ↦ avail R C M P (r,c)).card : ℝ) ≤ D+Δ)
    (hM : ∀ a ∉ M, ((univ.filter fun x ↦ avail R C M P x ∧ dm x = a).card : ℝ) ≤ D+Δ)
    (hP : ∀ a ∉ P, ((univ.filter fun x ↦ avail R C M P x ∧ dp x = a).card : ℝ) ≤ D+Δ) :
    let E := univ.filter (avail R C M P)
    D-Δ ≤ (m : ℝ) ∧ (m : ℝ)*(D-Δ) ≤ (E.card : ℝ) ∧
      (E.card : ℝ) ≤ (m : ℝ)*(D+Δ) ∧
      ∀ x ∈ E, (((E.erase x).filter (adjacent x)).card : ℝ) ≤ 4*(D+Δ) := by
  classical
  dsimp only
  let E := univ.filter (avail R C M P)
  let rows := univ \ R
  let cols := univ \ C
  have hrows : rows.card = m := by simp [rows, card_sdiff_of_subset (subset_univ R)]; omega
  have hcols : cols.card = m := by simp [cols, card_sdiff_of_subset (subset_univ C)]; omega
  have hrow (r : Fin n) :
      (E.filter (fun x ↦ x.1 = r)).card = (univ.filter (fun c ↦ avail R C M P (r,c))).card := by
    symm
    apply card_bij (fun c _ ↦ (r,c))
    · intro c hc'
      simpa only [E, mem_filter, mem_univ, true_and, Prod.fst, and_true] using hc'
    · intro a ha b hb h
      exact congrArg Prod.snd h
    · rintro ⟨r',c⟩ hc'
      have hh : avail R C M P (r',c) ∧ r' = r := by simpa [E] using hc'
      rcases hh with ⟨hh,rfl⟩
      exact ⟨c, by simpa, rfl⟩
  have hcol (c : Fin n) :
      (E.filter (fun x ↦ x.2 = c)).card = (univ.filter (fun r ↦ avail R C M P (r,c))).card := by
    symm
    apply card_bij (fun r _ ↦ (r,c))
    · intro r hr'
      simpa only [E, mem_filter, mem_univ, true_and, Prod.snd, and_true] using hr'
    · intro a ha b hb h
      exact congrArg Prod.fst h
    · rintro ⟨r,c'⟩ hr'
      have hh : avail R C M P (r,c') ∧ c' = c := by simpa [E] using hr'
      rcases hh with ⟨hh,rfl⟩
      exact ⟨r, by simpa, rfl⟩
  have hE (x : Fin n × Fin n) (hx : x ∈ E) : avail R C M P x := (mem_filter.mp hx).2
  have hsum : (E.card : ℝ) = ∑ r ∈ rows, ((E.filter (fun x ↦ x.1 = r)).card : ℝ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f := Prod.fst) (s := E) (t := rows)
      fun x hx ↦ mem_sdiff.mpr ⟨mem_univ _, (hE x hx).1⟩)
  have hrowBounds (r : Fin n) (h : r ∈ rows) :
      D-Δ ≤ ((E.filter (fun x ↦ x.1 = r)).card : ℝ) ∧
      ((E.filter (fun x ↦ x.1 = r)).card : ℝ) ≤ D+Δ := by
    simpa only [hrow] using hR r (mem_sdiff.mp h).2
  have h1 : D-Δ ≤ (m : ℝ) := by
    obtain ⟨r, hr'⟩ := card_pos.mp (by omega : 0 < rows.card)
    refine (hrowBounds r hr').1.trans ?_
    rw [hrow, ← hcols, Nat.cast_le]
    exact card_le_card fun c hc' ↦ mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hc').2.2.1⟩
  have h2 : (m : ℝ)*(D-Δ) ≤ (E.card : ℝ) := by
    rw [hsum, ← hrows]
    simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum (s := rows) fun r h ↦ (hrowBounds r h).1)
  have h3 : (E.card : ℝ) ≤ (m : ℝ)*(D+Δ) := by
    rw [hsum, ← hrows]
    simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum (s := rows) fun r h ↦ (hrowBounds r h).2)
  refine ⟨h1, h2, h3, ?_⟩
  intro x hx
  let ER := E.filter fun y ↦ y.1 = x.1
  let EC := E.filter fun y ↦ y.2 = x.2
  let EM := E.filter fun y ↦ dm y = dm x
  let EP := E.filter fun y ↦ dp y = dp x
  have hs : (E.erase x).filter (adjacent x) ⊆ ((ER ∪ EC) ∪ EM) ∪ EP := by
    intro y hy
    have hyE := mem_of_mem_erase (mem_filter.mp hy).1
    have hadj : adjacent x y := (mem_filter.mp hy).2
    simpa [ER, EC, EM, EP, hyE, adjacent, eq_comm, or_assoc] using hadj
  have hdegs : (((E.erase x).filter (adjacent x)).card : ℝ) ≤
      (ER.card : ℝ)+(EC.card : ℝ)+(EM.card : ℝ)+(EP.card : ℝ) := by
    exact_mod_cast (card_le_card hs).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have hhR : (ER.card : ℝ) ≤ D+Δ := by
    dsimp only [ER]
    rw [hrow]
    exact (hR _ (hE x hx).1).2
  have hhC : (EC.card : ℝ) ≤ D+Δ := by
    dsimp only [EC]
    rw [hcol]
    exact hC _ (hE x hx).2.1
  have hhM : (EM.card : ℝ) ≤ D+Δ := by
    simpa only [EM, E, filter_filter, and_comm] using hM _ (hE x hx).2.2.1
  have hhP : (EP.card : ℝ) ≤ D+Δ := by
    simpa only [EP, E, filter_filter, and_comm] using hP _ (hE x hx).2.2.2
  linarith only [hdegs, hhR, hhC, hhM, hhP]

private lemma average_matching {n m : ℕ} {D Δ δ : ℝ}
    (E : Finset (Fin n × Fin n)) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/10000) (hΔ : 0 ≤ Δ) (hΔ' : 10*Δ ≤ D) (hDn : D ≤ n)
    (hscale : (10 : ℝ)^12 * n ≤ δ^6 * D^2)
    (hDm : D-Δ ≤ m) (hlo : (m : ℝ)*(D-Δ) ≤ E.card) (hhi : (E.card : ℝ) ≤ (m : ℝ)*(D+Δ))
    (hdeg : ∀ x ∈ E, (((E.erase x).filter (adjacent x)).card : ℝ) ≤ 4*(D+Δ))
    (G : Finset (Finset (Fin n × Fin n))) (hGE : G ⊆ E.powerset)
    (hG : (3/4 : ℝ) ≤ ∑ S ∈ G, wt (δ/D) E S) :
    ∃ (r : ℕ) (F : Finset (Finset (Fin n × Fin n))),
      0 < F.card ∧ (∀ M ∈ F, ∃ S ∈ G, isolated adjacent S = M) ∧
      (∀ M ∈ F, M.card = r) ∧
      δ*(1-1000*δ-2*(Δ/D))*(m : ℝ) ≤ r ∧
      (r : ℝ) ≤ δ*(1+1000*δ+2*(Δ/D))*(m : ℝ) ∧
      (r : ℝ)*(Real.log D-Real.log δ+1-2048*δ*Real.log (n : ℝ)-4*(Δ/D)-4*δ) -
        3*Real.log (n : ℝ)-5 ≤ Real.log (F.card : ℝ) := by
  classical
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans hmn)
  have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  have hD : 0 < D := by
    have hDn₀ : 0 ≤ D := by linarith only [hΔ, hΔ']
    by_contra! h
    have hh : D = 0 := le_antisymm h hDn₀
    rw [hh] at hscale
    linarith only [hscale, hn0]
  have hδ1 : δ ≤ 1 := by linarith only [hδ']
  have hpow : δ^6 * D ≤ D := by
    have hp := pow_le_pow_left₀ hδ.le hδ1 6
    exact mul_le_of_le_one_left hD.le (by simpa using hp)
  have hbig : (10 : ℝ)^12 ≤ δ^6 * D := by
    apply le_of_mul_le_mul_right _ hD
    calc
      _ ≤ (10 : ℝ)^12 * (n : ℝ) := mul_le_mul_of_nonneg_left hDn (by norm_num)
      _ ≤ _ := by nlinarith only [hscale]
  have hD1 : 1 ≤ D := by linarith only [hbig, hpow]
  have hδ3m : 16 ≤ δ^3 * (m : ℝ) := by
    have h3 : δ^6 ≤ δ^3 := by
      have h3' : δ^3 ≤ 1 := by simpa using pow_le_pow_left₀ hδ.le hδ1 3
      nlinarith only [mul_le_of_le_one_left (pow_nonneg hδ.le 3) h3']
    have hD' : (9/10 : ℝ)*D ≤ (m : ℝ) := by linarith only [hΔ', hDm]
    have hx := mul_le_mul_of_nonneg_right hD' (pow_nonneg hδ.le 3)
    have hy := mul_le_mul_of_nonneg_right h3 hD.le
    nlinarith only [hbig, hx, hy]
  let p := δ/D
  let η := Δ/D
  let μ := p*(E.card : ℝ)
  let a := δ^2*(m : ℝ)
  let b := 64*a
  let loss := fun S : Finset (Fin n × Fin n) ↦ ((S.card - (isolated adjacent S).card : ℕ) : ℝ)
  let sqdev := fun S : Finset (Fin n × Fin n) ↦ ((S.card : ℝ)-μ)^2
  let K := G.filter fun S ↦ sqdev S ≤ a^2 ∧ loss S ≤ b
  have hp : 0 < p := div_pos hδ hD
  have hpδ : p ≤ δ := div_le_self hδ.le hD1
  have hp' : p ≤ 1/2 := by linarith only [hpδ, hδ']
  have hp1 : p ≤ 1 := by linarith only [hp']
  have hη : 0 ≤ η := div_nonneg hΔ hD.le
  have hη' : η ≤ 1/10 := (div_le_iff₀ hD).mpr (by linarith only [hΔ'])
  have ha : 0 < a := mul_pos (pow_pos hδ _) hm0
  have hb : 0 < b := mul_pos (by norm_num) ha
  have hμlo : δ*(m : ℝ)*(1-η) ≤ μ := by
    have heq : δ*(m : ℝ)*(1-η) = p*((m : ℝ)*(D-Δ)) := by
      dsimp only [p, η]
      field_simp [hD.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hlo hp.le
  have hμhi : μ ≤ δ*(m : ℝ)*(1+η) := by
    have heq : δ*(m : ℝ)*(1+η) = p*((m : ℝ)*(D+Δ)) := by
      dsimp only [p, η]
      field_simp [hD.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hhi hp.le
  have hμ' : μ ≤ 2*δ*(m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (by linarith only [hη'] : 1+η ≤ 2)
      (mul_nonneg hδ.le hm0.le)
    linarith only [hμhi, h]
  have hvar : (∑ S ∈ E.powerset, wt p E S * sqdev S) ≤ a^2*(1/8) := by
    simp only [sqdev, μ, (wt_moments p E).2]
    have h := mul_le_of_le_one_left (show 0 ≤ μ by dsimp [μ]; positivity)
      (show 1-p ≤ 1 by linarith only [hp])
    have hh := mul_le_mul_of_nonneg_left hδ3m (show 0 ≤ δ*(m : ℝ) by positivity)
    dsimp only [a, μ] at *
    nlinarith only [h, hμ', hh]
  have hloss : (∑ S ∈ E.powerset, wt p E S * loss S) ≤ b*(1/8) := by
    apply (mean_loss_le hp.le hp1 adjacent E hdeg).trans
    have hbound : p*(D+Δ) ≤ 11/10*δ := by
      have heq : p*(D+Δ) = δ*(1+η) := by
        dsimp only [p, η]
        field_simp
      rw [heq]
      have := mul_le_mul_of_nonneg_left hη' hδ.le
      linarith only [this]
    have hμtight : μ ≤ 11/10*δ*(m : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hη' (mul_nonneg hδ.le hm0.le)
      linarith only [hμhi, h]
    have h1 := mul_le_mul hμtight hbound (by positivity : 0 ≤ p*(D+Δ))
      (by positivity : 0 ≤ 11/10*δ*(m : ℝ))
    dsimp only [μ, b, a] at *
    nlinarith only [h1, show 0 ≤ δ^2*(m : ℝ) by positivity]
  have hK : K ⊆ E.powerset := (filter_subset _ _).trans hGE
  have hmass : (1/2 : ℝ) ≤ ∑ S ∈ K, wt p E S :=
    trim_good E.powerset G hGE sqdev loss (wt p E) (wt_nn hp.le hp1 E) hG
      (filtered_mass_bound hp.le hp1 E sqdev (fun _ ↦ sq_nonneg _) (sq_pos_of_pos ha) hvar)
      (filtered_mass_bound hp.le hp1 E loss (fun _ ↦ Nat.cast_nonneg _) hb hloss)
  have hsub (S : Finset (Fin n × Fin n)) : isolated adjacent S ⊆ S := by
    intro x hx
    simp only [isolated, mem_filter] at hx
    exact hx.1
  have hsz (S : Finset (Fin n × Fin n)) (hS : S ∈ K) :
      |(S.card : ℝ)-μ| ≤ a ∧ loss S ≤ b := by
    obtain ⟨_, hs, hl⟩ := mem_filter.mp hS
    have ht : |(S.card : ℝ)-μ| ≤ a := by
      simpa only [abs_of_pos ha] using (sq_le_sq.mp hs)
    exact ⟨ht, hl⟩
  have hsc (S : Finset (Fin n × Fin n)) (hS : S ∈ K) :
      (3/4 : ℝ)*δ*(m : ℝ) ≤ ((isolated adjacent S).card : ℝ) ∧
      ((isolated adjacent S).card : ℝ) ≤ μ+a ∧
      δ*(1-1000*δ-2*η)*(m : ℝ) ≤ ((isolated adjacent S).card : ℝ) ∧
      ((isolated adjacent S).card : ℝ) ≤ δ*(1+1000*δ+2*η)*(m : ℝ) := by
    obtain ⟨hs, hl⟩ := hsz S hS
    obtain ⟨hslo, hshi⟩ := abs_le.mp hs
    have hle := card_le_card (hsub S)
    have hle' : ((isolated adjacent S).card : ℝ) ≤ S.card := Nat.cast_le.mpr hle
    dsimp only [loss] at hl
    rw [Nat.cast_sub hle] at hl
    have hd := mul_le_mul_of_nonneg_left hδ' (mul_nonneg hδ.le hm0.le)
    have he := mul_le_mul_of_nonneg_left hη' (mul_nonneg hδ.le hm0.le)
    have he0 : 0 ≤ δ*(m : ℝ)*η := by positivity
    have ha0 : 0 ≤ δ^2*(m : ℝ) := by positivity
    dsimp only [a, b] at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith only [hslo,hshi,hl,hle',hμlo,hμhi,hd,he,he0,ha0]
  have hsize (S : Finset (Fin n × Fin n)) (hS : S ∈ K) :
      1 ≤ (isolated adjacent S).card ∧ (isolated adjacent S).card ≤ n := by
    constructor
    · have hh := (hsc S hS).1
      exact Nat.one_le_iff_ne_zero.mpr fun h ↦ by rw [h, Nat.cast_zero] at hh; exact
        (not_le_of_gt (by positivity : 0 < (3/4 : ℝ)*δ*(m : ℝ))) hh
    · apply le_trans _ (le_of_eq (Finset.card_fin n))
      apply card_le_card_of_injOn Prod.fst (t := (univ : Finset (Fin n))) (fun _ _ ↦ mem_univ _)
      intro x hx y hy h
      by_contra! hxy
      change x ∈ isolated adjacent S at hx
      change y ∈ isolated adjacent S at hy
      simp only [isolated, mem_filter] at hx hy
      exact hx.2 y hy.1 hxy.symm (Or.inl h)
  let t := ⌊b⌋₊
  have ht' : (t : ℝ) ≤ b := Nat.floor_le hb.le
  have htn : t < n := by
    rw [← Nat.cast_lt (α := ℝ)]
    have hd : δ^2 ≤ (1/10000 : ℝ)^2 := pow_le_pow_left₀ hδ.le hδ' 2
    have hh := mul_le_mul_of_nonneg_right hd hm0.le
    dsimp only [b,a] at ht'
    nlinarith only [ht', hh, hmn', hn0]
  have hE : E.card ≤ n^2 := by
    simpa [pow_two] using card_le_card (subset_univ E)
  have htS (S : Finset (Fin n × Fin n)) (hS : S ∈ K) :
      S.card - (isolated adjacent S).card ≤ t := Nat.le_floor (hsz S hS).2
  obtain ⟨r,F,hF,himage,huniform,hlog⟩ :=
    extract_images hp hp' E K (isolated adjacent) htn hE hK hmass (fun S _ ↦ hsub S) hsize htS
  obtain ⟨M,hM⟩ := card_pos.mp hF
  obtain ⟨S,hSK,hSM⟩ := himage M hM
  have hSr : (isolated adjacent S).card = r := hSM ▸ huniform M hM
  obtain ⟨hrlo,hrμ,hrlo',hrhi⟩ := hsc S hSK
  rw [hSr] at hrlo hrμ hrlo' hrhi
  refine ⟨r,F,hF,fun M hM ↦ ?_,huniform,hrlo',hrhi,?_⟩
  · obtain ⟨V,hV,hVM⟩ := himage M hM
    exact ⟨V,(mem_filter.mp hV).1,hVM⟩
  have hlogp : Real.log p = Real.log δ - Real.log D := Real.log_div hδ.ne' hD.ne'
  have hr1 : μ-p*(r : ℝ) ≥ (r : ℝ)*(1-4*η-4*δ) := by
    have h1 := mul_le_mul_of_nonneg_right hpδ (Nat.cast_nonneg r)
    have h2 := mul_le_mul_of_nonneg_left hrlo hδ.le
    have h3 : 0 ≤ η*(r : ℝ) := by positivity
    dsimp only [a] at hrμ
    nlinarith only [hrμ, h1, h2, h3]
  have hrt : 2*(t : ℝ) ≤ 2048*δ*(r : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hrlo hδ.le
    dsimp only [a,b] at ht'
    nlinarith only [ht', h, show 0 ≤ δ^2*(m : ℝ) by positivity]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hm.trans hmn
  have hlogn := Real.log_nonneg hn1
  have hrt' := mul_le_mul_of_nonneg_right hrt hlogn
  rw [hlogp] at hlog
  change -(r : ℝ) * (Real.log δ - Real.log D) + μ - p * r -
    (2*(t : ℝ)+2) * Real.log (n : ℝ) - 1 ≤ Real.log (F.card : ℝ) at hlog
  nlinarith only [hlog, hr1, hrt', hlogn]

private theorem solution_aux :
    Nibble.Extract := by
  classical
  unfold Nibble.Extract
  dsimp only
  intro n m R C M P D Δ δ _hmOdd hm hr hc _hM _hP hδ hδ' hΔ hΔ' hDn hscale hdeg G hGE hG
  obtain ⟨hDm,hlo,hhi,hdegree⟩ := torus_degrees R C M P hr hc hm hdeg.1
    (fun c hc ↦ (hdeg.2.1 c hc).2)
    (fun a ha ↦ (hdeg.2.2.1 a ha).2)
    (fun a ha ↦ (hdeg.2.2.2 a ha).2)
  obtain ⟨r,F,hF,him,hsize,hlo',hhi',hlog⟩ :=
    average_matching _ hm (by omega) hδ hδ' hΔ hΔ' hDn hscale hDm hlo hhi hdegree G hGE hG
  refine ⟨r,F,hF,?_,hsize,hlo',hhi',hlog⟩
  intro A hA
  obtain ⟨S,hS,hSA⟩ := him A hA
  refine ⟨S,hS,?_⟩
  rw [← hSA]
  ext x
  simp only [isolated, Finset.mem_filter, adjacent, not_or]

end Selection

private theorem extractRound :
    Nibble.Extract :=
  Selection.solution_aux
end

open Filter Topology Finset Green97
open scoped BigOperators

lemma card_large_subsets_le {α : Type*} [DecidableEq α] (S : Finset α) (r : ℕ)
    (hS : 1 ≤ S.card) :
    (S.powerset.filter fun M ↦ S.card ≤ M.card + r).card ≤ (r + 1) * S.card ^ r := by
  let f : Finset α → Finset α := fun M ↦ S \ M
  have hinj : Set.InjOn f (S.powerset.filter fun M ↦ S.card ≤ M.card + r) := by
    intro M₁ hM₁ M₂ hM₂ hEq
    have h1 : M₁ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hM₁).1
    have h2 : M₂ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hM₂).1
    dsimp only [f] at hEq
    calc M₁ = S \ (S \ M₁) := (Finset.sdiff_sdiff_eq_self h1).symm
      _ = S \ (S \ M₂) := by rw [hEq]
      _ = M₂ := Finset.sdiff_sdiff_eq_self h2
  have hsub : (S.powerset.filter fun M ↦ S.card ≤ M.card + r).image f ⊆
      (Finset.range (r + 1)).biUnion fun j ↦ S.powersetCard j := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨M, hM, rfl⟩
    have hMS : M ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1
    have hcard : S.card ≤ M.card + r := (Finset.mem_filter.mp hM).2
    have hdiff : (S \ M).card ≤ r := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hMS]
      omega
    exact Finset.mem_biUnion.mpr ⟨(S \ M).card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, rfl⟩⟩
  calc
    (S.powerset.filter fun M ↦ S.card ≤ M.card + r).card
      = ((S.powerset.filter fun M ↦ S.card ≤ M.card + r).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.range (r + 1)).biUnion fun j ↦ S.powersetCard j).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (r + 1), (S.powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (r + 1), S.card.choose j := by
        simp only [Finset.card_powersetCard]
    _ ≤ ∑ _j ∈ Finset.range (r + 1), S.card ^ r := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc S.card.choose j
            = S.card.descFactorial j / j.factorial := Nat.choose_eq_descFactorial_div_factorial _ _
          _ ≤ S.card.descFactorial j := Nat.div_le_self _ _
          _ ≤ S.card ^ j := Nat.descFactorial_le_pow _ _
          _ ≤ S.card ^ r := Nat.pow_le_pow_right hS hjr
    _ = (r + 1) * S.card ^ r := by
        simp [Finset.sum_const]

lemma log_le_natLog_add_one (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlt_r : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h := Real.log_le_log (by norm_num) h2e
    rwa [Real.log_exp] at h
  calc
    Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
      Real.log_le_log hpos hlt_r.le
    _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (Nat.log 2 n + 1)
    _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * 1 := by gcongr
    _ = (Nat.log 2 n : ℝ) + 1 := by push_cast; ring

lemma overhead_eventually_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let s := n / (Nat.log 2 n) ^ 2
      let k := n / (Nat.log 2 n) ^ 8
      (Real.log ((s + k + 1 : ℕ) : ℝ) + ((s + k : ℕ) : ℝ) * Real.log (n : ℝ)) / (n : ℝ) ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / ε)
  let N := max 16 (2 ^ (M + 1))
  filter_upwards [eventually_ge_atTop N] with n hn
  dsimp only
  set L : ℕ := Nat.log 2 n
  set s : ℕ := n / L ^ 2
  set k : ℕ := n / L ^ 8
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn2M : 2 ^ (M + 1) ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge : M + 1 ≤ L := by
    have h1 := Nat.log_mono_right (b := 2) hn2M
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h1
  have hL4 : 4 ≤ L := by
    have h1 := Nat.log_mono_right (b := 2) (show 2 ^ 4 ≤ n by omega)
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le_s : k ≤ s := by
    refine Nat.div_le_div_left ?_ (by positivity)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hs_le_real : (s : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 2 := by
    have hmul : s * L ^ 2 ≤ n := Nat.div_mul_le_self n (L ^ 2)
    have hmul_r : (s : ℝ) * (L : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hmul
    exact (le_div_iff₀ (by positivity)).mpr hmul_r
  have hsk_le_real : ((s + k : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (L : ℝ) ^ 2 := by
    have h1 : (s + k : ℕ) ≤ 2 * s := by omega
    have h2 : ((s + k : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast h1
    linarith [mul_le_mul_of_nonneg_left hs_le_real (by norm_num : (0 : ℝ) ≤ 2),
      show 2 * ((n : ℝ) / (L : ℝ) ^ 2) = 2 * (n : ℝ) / (L : ℝ) ^ 2 by ring]
  have hs_le_n : s ≤ n / 16 := Nat.div_le_div_left (by nlinarith) (by norm_num)
  have hsk1_le_n : s + k + 1 ≤ n := by omega
  have hlog_n : Real.log (n : ℝ) ≤ (L : ℝ) + 1 := log_le_natLog_add_one n (by omega)
  have hlog_n_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hlog_sk1 : Real.log ((s + k + 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by
    calc Real.log ((s + k + 1 : ℕ) : ℝ)
        ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hsk1_le_n)
      _ ≤ (L : ℝ) + 1 := hlog_n
  have hL_le_n : (L : ℝ) ^ 2 ≤ (n : ℝ) := by
    have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hsq : L ^ 2 ≤ 2 ^ L := by
      have aux : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have h1 : 2 * m + 1 ≤ m ^ 2 := by nlinarith
          calc (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
            _ ≤ m ^ 2 + m ^ 2 := by omega
            _ = 2 * m ^ 2 := by ring
            _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
      exact aux L hL4
    exact_mod_cast le_trans hsq h2L
  have hterm1 : Real.log ((s + k + 1 : ℕ) : ℝ) / (n : ℝ) ≤ ((L : ℝ) + 1) / (L : ℝ) ^ 2 := by
    calc Real.log ((s + k + 1 : ℕ) : ℝ) / (n : ℝ)
        ≤ ((L : ℝ) + 1) / (n : ℝ) := div_le_div_of_nonneg_right hlog_sk1 hn_pos.le
      _ ≤ ((L : ℝ) + 1) / (L : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hL_le_n
  have hterm2 : (((s + k : ℕ) : ℝ) * Real.log (n : ℝ)) / (n : ℝ) ≤
      2 * ((L : ℝ) + 1) / (L : ℝ) ^ 2 := by
    have hprod : ((s + k : ℕ) : ℝ) * Real.log (n : ℝ) ≤
        (2 * (n : ℝ) / (L : ℝ) ^ 2) * ((L : ℝ) + 1) :=
      mul_le_mul hsk_le_real hlog_n hlog_n_nonneg (by positivity)
    calc (((s + k : ℕ) : ℝ) * Real.log (n : ℝ)) / (n : ℝ)
        ≤ ((2 * (n : ℝ) / (L : ℝ) ^ 2) * ((L : ℝ) + 1)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hprod hn_pos.le
      _ = 2 * ((L : ℝ) + 1) / (L : ℝ) ^ 2 := by field_simp [hn_pos.ne']
  have hL_gt : 8 / ε < (L : ℝ) := by
    have hM_le : (M : ℝ) < (L : ℝ) := by exact_mod_cast (show M < L by omega)
    linarith
  have hL_bound : 3 * ((L : ℝ) + 1) / (L : ℝ) ^ 2 ≤ ε := by
    have hL1 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
      linarith
    have hstep1 : 3 * ((L : ℝ) + 1) / (L : ℝ) ^ 2 ≤ 6 / (L : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      nlinarith
    have hstep2 : 6 / (L : ℝ) ≤ ε := by
      rw [div_le_iff₀ hL_pos]
      have h8 : 8 < (L : ℝ) * ε := (div_lt_iff₀ hε).mp hL_gt
      linarith
    exact le_trans hstep1 hstep2
  have hsum : ((L : ℝ) + 1) / (L : ℝ) ^ 2 + 2 * ((L : ℝ) + 1) / (L : ℝ) ^ 2 =
      3 * ((L : ℝ) + 1) / (L : ℝ) ^ 2 := by ring
  rw [add_div]
  linarith

/-- 只对实际出现的行集取最大纤维。至多漏掉 r 行时，行集数至多为 (r+1)n^r。 -/
private lemma fixed_rows {n r : ℕ} (hn : 1 ≤ n)
    (G : Finset (Finset (Fin n × Fin n))) (hpos : 0 < G.card)
    (hlarge : ∀ M ∈ G, n ≤ (M.image Prod.fst).card + r) :
    ∃ (R : Finset (Fin n)) (F : Finset (Finset (Fin n × Fin n))),
      0 < F.card ∧ G.card ≤ F.card * ((r + 1) * n ^ r) ∧
      ∀ M ∈ F, M.image Prod.fst = R ∧ M ∈ G := by
  let rows (M : Finset (Fin n × Fin n)) := M.image Prod.fst
  let fiber (R : Finset (Fin n)) := G.filter (fun M ↦ rows M = R)
  have hsub : G.image rows ⊆
      (univ : Finset (Fin n)).powerset.filter fun R ↦ (univ : Finset (Fin n)).card ≤ R.card + r := by
    intro R hR
    obtain ⟨M, hM, rfl⟩ := mem_image.mp hR
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩
    rw [card_univ, Fintype.card_fin]
    exact hlarge M hM
  have hsize : (G.image rows).card ≤ (r + 1) * n ^ r := by
    have h := card_large_subsets_le (univ : Finset (Fin n)) r (by simpa using hn)
    apply (card_le_card hsub).trans
    simpa only [card_univ, Fintype.card_fin] using h
  obtain ⟨R, hR, hmax⟩ := exists_max_image (G.image rows) (fun S ↦ (fiber S).card)
    ((card_pos.mp hpos).image rows)
  refine ⟨R, fiber R, ?_, ?_, ?_⟩
  · obtain ⟨M, hM, hm⟩ := mem_image.mp hR
    exact card_pos.mpr ⟨M, mem_filter.mpr ⟨hM, hm⟩⟩
  · calc
      G.card = ∑ S ∈ G.image rows, (fiber S).card := card_eq_sum_card_image rows G
      _ ≤ ∑ _S ∈ G.image rows, (fiber R).card := sum_le_sum hmax
      _ = (fiber R).card * (G.image rows).card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hsize
  · intro M hM
    exact ⟨(mem_filter.mp hM).2, (mem_filter.mp hM).1⟩

private theorem count : OMA.R_Green97_green_97_variants_bowtell_keevash_R2.H3 := by
  intro ε hε
  have raw := Nibble.iterate toroidalLowerDegree upperDegree extractRound
  have hε2 : 0 < ε / 2 := half_pos hε
  have hge1 : ∀ᶠ n : ℕ in toroidalDegrees, 1 ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (eventually_ge_atTop 1)
  have hov : ∀ᶠ n : ℕ in toroidalDegrees,
      let s := n / (Nat.log 2 n) ^ 2
      let k := n / (Nat.log 2 n) ^ 8
      (Real.log ((s + k + 1 : ℕ) : ℝ) + ((s + k : ℕ) : ℝ) * Real.log (n : ℝ)) / (n : ℝ) ≤ ε / 2 :=
    Filter.Eventually.filter_mono inf_le_left (overhead_eventually_small (ε / 2) hε2)
  filter_upwards [raw (ε / 2) hε2, hge1, hov] with n hn hn1 hovn
  dsimp only at hn hovn ⊢
  set s := n / (Nat.log 2 n) ^ 2
  set k := n / (Nat.log 2 n) ^ 8
  set Δ := n / (Nat.log 2 n) ^ 40
  let dm : Fin n × Fin n → ZMod n := fun p ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp : Fin n × Fin n → ZMod n := fun p ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
  intro AR AC AM AP D hreg
  obtain ⟨hMpos, hMlog⟩ := hn AR AC AM AP D hreg
  classical
  let G : Finset (Finset (Fin n × Fin n)) := univ.filter fun M ↦
    (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
    (∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP) ∧
    n ≤ M.card + s + k
  have hGcard : Nat.card { M : Finset (Fin n × Fin n) //
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
      (∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP) ∧
      n ≤ M.card + s + k } = G.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hGcard] at hMpos hMlog
  have hlarge : ∀ M ∈ G, n ≤ (M.image Prod.fst).card + (s + k) := by
    intro M hM
    obtain ⟨hm, _, hc⟩ := (mem_filter.mp hM).2
    have hinj : Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) := by
      intro p hp q hq he
      by_contra hne
      exact (hm p hp q hq hne).1 he
    rw [card_image_of_injOn hinj, ← add_assoc]
    exact hc
  obtain ⟨R, F, hFpos, hdc, hF⟩ := fixed_rows hn1 G hMpos hlarge
  refine ⟨R, F, hFpos, ?_, ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hF : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFpos
    have hsk : (0 : ℝ) < ((s + k + 1 : ℕ) : ℝ) := by positivity
    have hdcR : (G.card : ℝ) ≤ (F.card : ℝ) *
        (((s + k + 1 : ℕ) : ℝ) * (n : ℝ) ^ (s + k)) := by exact_mod_cast hdc
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hMpos) hdcR
    rw [Real.log_mul hF.ne' (by positivity), Real.log_mul hsk.ne' (by positivity),
      Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
    rw [add_div] at hdiv
    linarith only [hdiv, hovn, hMlog]
  · intro M hM
    obtain ⟨hr, hmem⟩ := hF M hM
    exact ⟨hr, (mem_filter.mp hmem).2⟩

end ToroidalCounting

theorem OMA.solution : OMA.R_Green97_green_97_variants_bowtell_keevash_R2.H3 :=
  ToroidalCounting.count
