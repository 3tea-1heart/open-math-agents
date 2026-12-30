import OMAReductions.R_oeis_a256775_R1
import Mathlib

namespace OMA.R_oeis_a256775_R1_H2_R1

open scoped Classical
open Finset

private theorem transpose (S T : Finset ℕ) (w : ℕ → ℕ) (P : ℕ → ℕ → Prop) :
    (∑ i ∈ S, w i * (T.filter (P i)).card) =
    ∑ n ∈ T, ∑ i ∈ S, if P i n then w i else 0 := by
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

private theorem pay (X n p q : ℕ) (hx : 0 < X) (hn : X < n)
    (he : n^2 + 81 = p*q) :
    2 * Nat.log 2 X ≤ Nat.log 2 p + (Nat.log 2 q + 1) := by
  have ht : 2 ^ (Nat.log 2 X + Nat.log 2 X) <
      2 ^ ((Nat.log 2 p).succ + (Nat.log 2 q).succ) := by
    rw [pow_add, pow_add]
    have hl := Nat.pow_log_le_self 2 hx.ne'
    have hu := Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) p).le
      (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) q).le
    exact (Nat.mul_le_mul hl hl).trans_lt (lt_of_lt_of_le (by nlinarith : X*X < p*q) hu)
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp ht
  omega

-- The smaller prime only needs a linear summation range. The larger
-- one exceeds X; the extra unit in its weight pays for dyadic rounding.
def H1 : Prop := ∃ A : ℕ, ∀ X ≥ A,
    12 * (∑ p ∈ Icc 2 (2*X), Nat.log 2 p *
      ((Ioc X (2*X)).filter fun n => ∃ q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧
        n^2 + 81 = p*q ∧ p*q < p^3).card) ≤ 7*X

def H2 : Prop := ∃ B : ℕ, ∀ X ≥ B,
    12 * (∑ q ∈ Ioc X ((2*X)^2 + 81), (Nat.log 2 q + 1) *
      ((Ioc X (2*X)).filter fun n => ∃ p : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧
        n^2 + 81 = p*q ∧ p*q < p^3).card) ≤ 9*X

theorem main : H1 → H2 → OMA.R_oeis_a256775_R1.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max 41 (max A B), fun X hx => ?_⟩
  let T := Ioc X (2*X)
  let P := Icc 2 (2*X)
  let Q := Ioc X ((2*X)^2 + 81)
  let R (n p q : ℕ) := p.Prime ∧ q.Prime ∧ p ≤ q ∧ n^2 + 81 = p*q ∧ p*q < p^3
  let C := T.filter (fun n => ∃ p q, R n p q)
  let f (n : ℕ) := ∑ p ∈ P, if ∃ q, R n p q then Nat.log 2 p else 0
  let g (n : ℕ) := ∑ q ∈ Q, if ∃ p, R n p q then Nat.log 2 q + 1 else 0
  have hf : 12 * (∑ n ∈ T, f n) ≤ 7*X := by
    unfold f
    rw [← transpose P T (fun p => Nat.log 2 p) (fun p n => ∃ q, R n p q)]
    exact ha X (by omega)
  have hg : 12 * (∑ n ∈ T, g n) ≤ 9*X := by
    unfold g
    rw [← transpose Q T (fun q => Nat.log 2 q + 1) (fun q n => ∃ p, R n p q)]
    exact hb X (by omega)
  have cost : C.card * (2 * Nat.log 2 X) ≤ (∑ n ∈ T, f n) + ∑ n ∈ T, g n := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _n ∈ C, 2 * Nat.log 2 X := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ n ∈ C, (f n + g n) := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨ht, p, q, hr⟩ := Finset.mem_filter.mp hn
        obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp ht
        have hr' := hr
        unfold R at hr'
        obtain ⟨hp,hq,hpq,he,_⟩ := hr'
        have pm : p ∈ P := by
          refine Finset.mem_Icc.mpr ⟨hp.two_le, ?_⟩
          by_contra! h
          have hbnd : 41 ≤ X := by omega
          have hstep : 2*X+1 ≤ p := h
          have hs := Nat.mul_le_mul hstep (hstep.trans hpq)
          have hn2 := Nat.mul_le_mul hi hi
          nlinarith
        have qm : q ∈ Q := by
          apply Finset.mem_Ioc.mpr
          constructor
          · by_contra! h
            have := Nat.mul_le_mul (hpq.trans h) h
            nlinarith
          · have := hp.two_le
            nlinarith
        apply (pay X n p q (by omega) lo he).trans
        apply Nat.add_le_add
        · unfold f
          rw [← Finset.sum_filter]
          exact Finset.single_le_sum (f := fun i => Nat.log 2 i)
            (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨pm, q, hr⟩)
        · unfold g
          rw [← Finset.sum_filter]
          exact Finset.single_le_sum (f := fun i => Nat.log 2 i + 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨qm, p, hr⟩)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  change 3 * Nat.log 2 X * C.card ≤ 2 * X
  nlinarith only [cost, hf, hg]

end OMA.R_oeis_a256775_R1_H2_R1
