import OMAReductions.R_mo_168426_R1

namespace OMA.R_mo_168426_R1_H2_R1
open Finset

/-- Reflection-invariant cuts, with either side allowed to be small. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], p % 3 = 2 →
    ∀ b : ZMod p → ℝ, (∀ x, b (-x) = b x) → (∀ x, b x = 0 ∨ b x = 1) →
    min (∑ x, b x) (∑ x, (1 - b x)) ≤
      C * ∑ x, ((b (x+1)-b x)^2 + (b (x^3)-b x)^2)

/-- Choose one orientation on every two-point orbit. -/
def H2 : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ (p : ℕ) [Fact p.Prime], p % 3 = 2 →
    ∀ t : ZMod p → ℝ, (∀ x, t (-x) = -t x) → (∀ x, x ≠ -x → t x = -1 ∨ t x = 1) →
      (∑ x, t x ^ 2) ≤ D * ∑ x, ((t (x+1)-t x)^2 + (t (x^3)-t x)^2)

lemma fill {p : ℕ} [Fact p.Prime] (s : ZMod p → ℝ)
    (odd : ∀ x, s (-x) = -s x) (vals : ∀ x, s x = -1 ∨ s x = 0 ∨ s x = 1) :
    ∃ t : ZMod p → ℝ, (∀ x, t (-x) = -t x) ∧ (∀ x, x ≠ -x → t x = -1 ∨ t x = 1) ∧
      (∀ x, s x ^ 2 ≤ t x ^ 2) ∧ (∀ x, (t x - s x)^2 ≤ 1 - s x ^ 2) := by
  let d := fun x : ZMod p => (x.val : ℝ) - ((-x).val : ℝ)
  let t := fun x => if s x = 0 then (d x).sign else s x
  refine ⟨t,?_,?_,?_,?_⟩
  · intro x
    have h : d (-x) = -d x := by simp [d]
    simp only [t,odd,h,Real.sign_neg,neg_eq_zero]
    split <;> rfl
  · intro x ne
    by_cases hz : s x = 0
    · simp only [t,if_pos hz]
      rcases lt_trichotomy (d x) 0 with l|e|g
      · exact .inl (Real.sign_of_neg l)
      · have eq := sub_eq_zero.mp e
        apply False.elim
        exact ne (ZMod.val_injective p (by exact_mod_cast eq))
      · exact .inr (Real.sign_of_pos g)
    · simp only [t,if_neg hz]
      rcases vals x with h|h|h
      · exact .inl h
      · exact (hz h).elim
      · exact .inr h
  · intro x
    by_cases h : s x = 0
    · simpa only [h,zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (t x)
    · simp [t,h]
  · intro x
    by_cases h : s x = 0
    · rcases lt_trichotomy (d x) 0 with l|e|g
      · norm_num [t,h,Real.sign_of_neg l]
      · norm_num [t,h,e]
      · norm_num [t,h,Real.sign_of_pos g]
    · rw [show t x = s x from if_neg h]
      rcases vals x with v|v|v <;> norm_num [v]

lemma transport {p : ℕ} [Fact p.Prime] (s t : ZMod p → ℝ)
    (cost : ∀ x, (t x - s x)^2 ≤ 1 - s x ^ 2)
    (T : ZMod p → ZMod p) (bij : Function.Bijective T) :
    (∑ x, (t (T x) - t x)^2) ≤
      3 * (∑ x, (s (T x) - s x)^2) + 6 * ∑ x, (1 - s x ^ 2) := by
  have point (x y) : (t x - t y)^2 ≤
      3 * (s x - s y)^2 + 3 * (1 - s x ^ 2) + 3 * (1 - s y ^ 2) := by
    linarith only [cost x,cost y,sq_nonneg ((s x - s y) - (t x - s x)),
      sq_nonneg ((s x - s y) + (t y - s y)),sq_nonneg ((t x - s x) + (t y - s y))]
  have h := sum_le_sum (s := univ) fun x _ => point (T x) x
  have eq : (∑ x, (1 - s (T x)^2)) = ∑ x, (1 - s x ^ 2) :=
    Equiv.sum_comp (Equiv.ofBijective T bij) (fun x => 1 - s x ^ 2)
  simp only [sum_add_distrib,← mul_sum,eq] at h
  linarith only [h]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_mo_168426_R1.H2 := by
  rintro ⟨C,hC,cuts⟩ ⟨D,hD,orient⟩
  refine ⟨C + D*(3+12*C),by positivity,?_⟩
  intro p inst hp s odd vals
  let E := fun f : ZMod p → ℝ => ∑ x, ((f (x+1)-f x)^2 + (f (x^3)-f x)^2)
  have enn : 0 ≤ E s := sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  let b := fun x => s x ^ 2
  have ab (x) : b x = |s x| := by
    rcases vals x with h|h|h <;> norm_num [b,h]
  have bc (x y) : (b x - b y)^2 ≤ (s x - s y)^2 := by
    rw [ab,ab]
    exact sq_le_sq.mpr (abs_abs_sub_abs_le _ _)
  have eb : E b ≤ E s := sum_le_sum fun _ _ => add_le_add (bc _ _) (bc _ _)
  have cut := cuts p hp b (fun x => by simp [b,odd])
    (fun x => by rcases vals x with h|h|h <;> norm_num [b,h])
  have small := cut.trans (mul_le_mul_of_nonneg_left eb hC.le)
  change (∑ x, s x ^ 2) ≤ (C + D*(3+12*C)) * E s
  rcases min_le_iff.mp small with left|right
  · exact left.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) enn)
  · obtain ⟨t,ot,vt,mt,ct⟩ := fill s odd vals
    have et : E t ≤ 3 * E s + 12 * ∑ x, (1 - s x ^ 2) := by
      have h := transport s t ct (fun x => x+1) (Equiv.addRight (1:ZMod p)).bijective
      have k := transport s t ct (fun x => x^3) (OMA.R_mo_168426_R1.cubePerm hp)
      simp only [E,sum_add_distrib]
      linarith only [h,k]
    have aux : E t ≤ (3+12*C) * E s := by
      unfold b at right
      linarith only [et,right]
    have tt : (∑ x, t x ^ 2) ≤ D * E t := orient p hp t ot vt
    refine (sum_le_sum (s := univ) (fun x _ => mt x)).trans (tt.trans ?_)
    linarith only [mul_le_mul_of_nonneg_left aux hD.le, mul_nonneg hC.le enn]

end OMA.R_mo_168426_R1_H2_R1
