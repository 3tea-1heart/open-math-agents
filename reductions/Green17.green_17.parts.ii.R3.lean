import FormalConjectures.GreensOpenProblems.«17»
import Mathlib
-- Adapted from Asad Shahab, Apache-2.0, https://github.com/Asad-Shahab/math-results/tree/6c50b9b112f7836a7ce1d2883a181dec80e10609
namespace OMA.R_Green17_green_17_parts_ii_R3
open Classical Filter
-- 随机限制下的单位相位见证
def H1 : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ l d μ : ℝ, 0<l ∧ l<1 ∧ 0<d ∧ 0<μ ∧
  ∀ {I : Type} [Fintype I] [DecidableEq I] (f g h : (I → Fin 3) → ℂ),
  (∀ x, ‖f x‖≤1) → (∀ x, ‖g x‖≤1) → (∀ x, ‖h x‖≤1) →
  ε ≤ ‖∑ x, ∑ z, ∑ y, ((∏ i, if (y i=x i ∧ z i=x i) ∨ (y i=x i+1 ∧ z i=x i+2)
    then 1/6 else 0 : ℝ) : ℂ) * (g y * f x * h z)‖ →
  μ ≤ ∑ b : Σ k : I → Bool, {i : I // ¬ k i=true} → Fin 3,
    let J := {i : I // b.1 i=true}
    if ∃ q : J → Fin 3 → ℂ, (∀ i a, ‖q i a‖=1) ∧
      d ≤ ‖∑ x : J → Fin 3, ((∏ _i : J, 1/3 : ℝ) : ℂ) *
        (f (fun i => if hi : b.1 i=true then x ⟨i,hi⟩ else b.2 ⟨i,hi⟩) * star (∏ i, q i (x i)))‖
    then (∏ i, if b.1 i then l else 1-l) * (∏ _i : {i : I // ¬ b.1 i=true}, (1/3:ℝ)) else 0
-- 从局部见证得到全局低次数相关性
def H2 : Prop :=
  (∀ε:ℝ,0<ε→∃l d μ:ℝ,0<l∧l<1∧0<d∧0<μ∧
∀{I:Type} [Fintype I] [DecidableEq I] (f g h:(I→Fin 3)→ℂ),
  (∀x,‖f x‖≤1)→(∀x,‖g x‖≤1)→(∀x,‖h x‖≤1)→
  ε≤‖∑ x,∑ z,∑ y,((∏ i,if (y i=x i∧z i=x i) ∨ (y i=x i+1∧z i=x i+2)
    then 1/6 else 0:ℝ):ℂ) * (g y * f x * h z)‖→
  μ≤∑ b:Σ k:I→Bool,{i:I // ¬ k i=true}→Fin 3,
    let J:={i:I // b.1 i=true}
    if∃q:J→Fin 3→ℂ,(∀i a,‖q i a‖=1)∧
      d≤‖∑ x:J→Fin 3,((∏ _i:J,1/3:ℝ):ℂ) *
        (f (fun i=> if hi:b.1 i=true then x ⟨i,hi⟩ else b.2 ⟨i,hi⟩) * star (∏ i,q i (x i)))‖
    then (∏ i,if b.1 i then l else 1-l) * (∏ _i:{i:I // ¬ b.1 i=true},(1/3:ℝ)) else 0)→
  let a:=Real.sqrt (3/2)
  let b:=Real.sqrt (1/2)
  let s (k x:Fin 3):=if k=0 then (1:ℝ) else if k=1 then
    (if x=0 then a else if x=1 then -a else 0) else (if x=2 then -2*b else b)
∀ε:ℝ,0<ε→∃D:ℕ,∃δ:ℝ,0<δ∧
∀(n:ℕ) (f g h:(Fin n→Fin 3)→ℂ),
  (∀x,‖f x‖≤1)→(∀x,‖g x‖≤1)→(∀x,‖h x‖≤1)→
  ε≤‖∑ x,∑ z,∑ y,((∏ i,if (y i=x i∧z i=x i) ∨ (y i=x i+1∧z i=x i+2)
    then 1/6 else 0:ℝ):ℂ) * (g y * f x * h z)‖→
  let w:=(∏ _i:Fin n,1/3:ℝ)
∃P:{p:Fin n→Fin 3→ℂ //∀i x,‖p i x‖=1},∃L:(Fin n→Fin 3)→ℂ,
    (∀i,P.val i 0=1)∧
    (∀k:Fin n→Fin 3,D < (Finset.univ.filter fun i=> k i ≠ 0).card→
       ∑ x,(w:ℂ) * (L x * star ((∏ i,s (k i) (x i):ℝ):ℂ))=0)∧
    (∑ x,w * ‖L x‖^2)≤1∧
    δ≤‖∑ x,(w:ℂ) * (f x * star (L x * ∏ i,P.val i (x i)))‖
-- 利用全局相关性估计含对角线的计数
def H3 : Prop :=
  (let a := Real.sqrt (3/2)
  let b := Real.sqrt (1/2)
  let s (k x : Fin 3) := if k=0 then (1:ℝ) else if k=1 then
    (if x=0 then a else if x=1 then -a else 0) else (if x=2 then -2*b else b)
  ∀ ε : ℝ, 0<ε → ∃ D : ℕ, ∃ δ : ℝ, 0<δ ∧
  ∀ (n : ℕ) (f g h : (Fin n → Fin 3) → ℂ),
  (∀ x, ‖f x‖≤1) → (∀ x, ‖g x‖≤1) → (∀ x, ‖h x‖≤1) →
  ε ≤ ‖∑ x, ∑ z, ∑ y, ((∏ i, if (y i=x i ∧ z i=x i) ∨ (y i=x i+1 ∧ z i=x i+2)
    then 1/6 else 0 : ℝ) : ℂ) * (g y * f x * h z)‖ →
  let w := (∏ _i : Fin n, 1/3 : ℝ)
  ∃ P : {p : Fin n → Fin 3 → ℂ // ∀ i x, ‖p i x‖=1}, ∃ L : (Fin n → Fin 3) → ℂ,
    (∀ i, P.val i 0=1) ∧
    (∀ k : Fin n → Fin 3, D < (Finset.univ.filter fun i => k i ≠ 0).card →
       ∑ x, (w:ℂ) * (L x * star ((∏ i, s (k i) (x i) : ℝ) : ℂ)) = 0) ∧
    (∑ x, w * ‖L x‖^2) ≤ 1 ∧
    δ ≤ ‖∑ x, (w:ℂ) * (f x * star (L x * ∏ i, P.val i (x i)))‖) →
  ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
  ∀ A : Finset (Fin n → ZMod 3), α * 3 ^ n ≤ (A.card : ℝ) →
    c * 6 ^ n ≤ ((Green17.numRestrictedAPs A + A.card : ℕ) : ℝ)
private theorem diag_eventually_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (3 : ℝ) ^ n ≤ (c / 2) * 6 ^ n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / c)
  refine eventually_atTop.2 ⟨N, ?_⟩
  intro n hn
  have hNn : (2 / c : ℝ) < (n : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
  have hnp : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n * c :=
    (div_lt_iff₀ hc).mp (hNn.trans_le hnp) |>.le
  have hpow : (1 : ℝ) ≤ (c / 2) * (2 : ℝ) ^ n := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    simpa [mul_comm] using h2
  calc
    (3 : ℝ) ^ n = 1 * (3 : ℝ) ^ n := (one_mul _).symm
    _ ≤ (c / 2 * 2 ^ n) * 3 ^ n := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (c / 2) * 6 ^ n := by rw [mul_assoc, ← mul_pow]; norm_num
theorem main : H1 → H2 → H3 → type_of% @Green17.green_17.parts.ii := by
  intro h₁ h₂ h₃
  have h := h₃ (h₂ h₁)
  intro α hα
  obtain ⟨c, hc, hC⟩ := h α hα
  have hc2 : (0 : ℝ) < c / 2 := div_pos hc (by norm_num)
  refine ⟨c / 2, hc2, ?_⟩
  filter_upwards [hC, diag_eventually_le c hc] with n hall hdiag
  intro A hd
  have hcard : (A.card : ℝ) ≤ (3 : ℝ) ^ n := by
    exact_mod_cast (by rw [← show Fintype.card (Fin n → ZMod 3) = 3 ^ n by simp]; exact Finset.card_le_univ A :
      A.card ≤ 3 ^ n)
  have hcount := hall A hd
  rw [Nat.cast_add] at hcount
  have hsum : ((c / 2) * (6 : ℝ) ^ n) + ((c / 2) * (6 : ℝ) ^ n) =
      c * (6 : ℝ) ^ n := by rw [← add_mul, add_halves]
  apply le_of_add_le_add_right (b := (c / 2) * (6 : ℝ) ^ n)
  rw [hsum]
  exact hcount.trans (add_le_add (le_refl _) (hcard.trans hdiag))
end OMA.R_Green17_green_17_parts_ii_R3
