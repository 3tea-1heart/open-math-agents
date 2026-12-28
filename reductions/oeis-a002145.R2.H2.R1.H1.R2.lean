import OMAReductions.R_oeis_a002145_R2_H2_R1
import Mathlib

-- Reduction oeis-a002145.R2.H2.R1.H1.R2
-- Credit: @TheBeems
-- Normalize by an interpolated binary logarithm and remove the
-- odd-prime local factors before comparing two moments.

namespace OMA.R_oeis_a002145_R2_H2_R1_H1_R2

open Finset

theorem support_bound (A E : Finset ℕ) (w : ℕ → ℝ) (b : ℕ)
    (sub : E ⊆ A) (zero : ∀ x ∈ E, w x = 0)
    (pos : 0 < ∑ x ∈ A, (w x)^2)
    (mom : ((A.card : ℝ) - b) * (∑ x ∈ A, (w x)^2) ≤ (∑ x ∈ A, w x)^2) :
    E.card ≤ b := by
  let s := ∑ x ∈ A, w x
  let q := ∑ x ∈ A, (w x)^2
  have hq : 0 < q := pos
  have hl : (E.card : ℝ) * q^2 ≤ ∑ x ∈ A, (q - s*w x)^2 := by
    have h := sum_le_sum_of_subset_of_nonneg sub
      (f := fun x => (q - s*w x)^2) (fun x _ _ => sq_nonneg _)
    have he : ∑ x ∈ E, (q - s*w x)^2 = (E.card : ℝ) * q^2 := by
      calc
        _ = ∑ _x ∈ E, q^2 := sum_congr rfl fun x hx => by rw [zero x hx, mul_zero, sub_zero]
        _ = _ := by simp
    rw [← he]
    exact h
  have hu : (∑ x ∈ A, (q - s*w x)^2) = (A.card : ℝ)*q^2 - 2*q*s*s + s^2*q := by
    calc
      _ = ∑ x ∈ A, (q^2 - 2*q*s*w x + s^2*(w x)^2) :=
        sum_congr rfl fun x _ => by ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [hu] at hl
  change ((A.card : ℝ) - b) * q ≤ s^2 at mom
  have h : (E.card : ℝ) ≤ b := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hq)
    linarith only [hl, mul_le_mul_of_nonneg_right mom hq.le]
  exact_mod_cast h

def H1 : Prop :=
  ∀ e : ℕ, 512 < e → e ≤ 1406 → e % 4 = 2 →
    ∃ r ∈ range (e+1), r.Prime ∧ r % 4 = 1 ∧ (e-r).Prime

def H2 : Prop :=
  let w := fun e : ℕ =>
    let r := ((range (e+1)).filter (fun x => x.Prime ∧ x % 4 = 1 ∧ (e-x).Prime)).card
    let l := (e.log2 : ℝ) - 1 + (e : ℝ) / 2^e.log2
    (r : ℝ) * l^2 / e * ∏ p ∈ e.primeFactors.erase 2, (((p : ℝ)-2)/(p-1 : ℝ))
  ∀ t : ℕ, 1406 < t → t % 4 = 2 →
    let A := (Icc 66 t).filter (fun e => e % 4 = 2)
    0 < (∑ e ∈ A, (w e)^2) ∧
      ((A.card : ℝ) - ((t / (8*(t.log2+1)) : ℕ) : ℝ)) * (∑ e ∈ A, (w e)^2) ≤
        (∑ e ∈ A, w e)^2

theorem main : H1 → H2 → OMA.R_oeis_a002145_R2_H2_R1.H1 := by
  intro small large t ht he
  by_cases h : t ≤ 1406
  · obtain ⟨r, hr, hp, hm, hq⟩ := small t ht h he.1
    exact (he.2 r hr hp hm hq).elim
  let w := fun e : ℕ =>
    let r := ((range (e+1)).filter (fun x => x.Prime ∧ x % 4 = 1 ∧ (e-x).Prime)).card
    let l := (e.log2 : ℝ) - 1 + (e : ℝ) / 2^e.log2
    (r : ℝ) * l^2 / e * ∏ p ∈ e.primeFactors.erase 2, (((p : ℝ)-2)/(p-1 : ℝ))
  have hm := large t (lt_of_not_ge h) he.1
  refine support_bound ((Icc 66 t).filter (fun e => e % 4 = 2)) _ w _ ?_ ?_ hm.1 hm.2
  · intro e hmem
    obtain ⟨hi, hx⟩ := mem_filter.mp hmem
    exact mem_filter.mpr ⟨hi, hx.1⟩
  · intro e hmem
    obtain ⟨_, hx⟩ := mem_filter.mp hmem
    have hn : ((range (e+1)).filter (fun x => x.Prime ∧ x % 4 = 1 ∧ (e-x).Prime)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hmem'
      obtain ⟨hr, hp, hm', hq⟩ := mem_filter.mp hmem'
      exact hx.2 x hr hp hm' hq
    simp [w, hn]

end OMA.R_oeis_a002145_R2_H2_R1_H1_R2
