import OMAStatements.S_ltf_degree1_weight_bks
import Mathlib

-- Reduction ltf-degree1-weight-bks.R3
-- Credit: @TheBeems
-- Only slabs with nonzero first moments and insufficient
-- mean energy need a bound. Separate thresholds straddling zero
-- from thresholds strictly on the same side.

namespace OMA.R_ltf_degree1_weight_bks_R3

open OMA.S_ltf_degree1_weight_bks

theorem parallelogram_sum {n : ℕ} (u v : Fin n → ℝ) :
    (∑ i, (u i + v i)^2) + (∑ i, (u i - v i)^2) =
      2 * (∑ i, (u i)^2) + 2 * (∑ i, (v i)^2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem cubeSum (n : ℕ) (f : Bits (n + 1) → ℝ) :
    (∑ x, f x) =
      (∑ x : Bits n, f (Fin.cons (α := fun _ => Bool) true x)) +
        ∑ x : Bits n, f (Fin.cons (α := fun _ => Bool) false x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) f,
    Fintype.sum_prod_type, Fintype.sum_bool] <;> rfl

theorem out_cons {n : ℕ} (w : Fin (n + 1) → ℝ) (b : ℝ) (d : Bool) (x : Bits n) :
    out w b (Fin.cons (α := fun _ => Bool) d x) =
      out (fun i => w i.succ) (b + w 0 * OMA.S_ltf_degree1_weight_bks.sign d) x := by
  simp only [out, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_assoc]

def H1 : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℝ) (p q : ℝ), p*q ≤ 0 →
    let a := ∑ x : Bits n, out w p x
    let b := ∑ x : Bits n, out w q x
    let u := fun i => ∑ x : Bits n, out w p x * OMA.S_ltf_degree1_weight_bks.sign (x i)
    let v := fun i => ∑ x : Bits n, out w q x * OMA.S_ltf_degree1_weight_bks.sign (x i)
    let K := (2 / Real.pi) * ((2 : ℝ)^n)^2
    let A := a^2 + ∑ i, (u i)^2
    let B := b^2 + ∑ i, (v i)^2
    K ≤ A → K ≤ B → a^2 + b^2 < 2*K →
    0 < ∑ i, (u i - v i)^2 →
    (∑ i, (u i - v i)^2) ≤ 2*((A-K)+(B-K))

def H2 : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℝ) (p q : ℝ), 0 < p*q →
    let a := ∑ x : Bits n, out w p x
    let b := ∑ x : Bits n, out w q x
    let u := fun i => ∑ x : Bits n, out w p x * OMA.S_ltf_degree1_weight_bks.sign (x i)
    let v := fun i => ∑ x : Bits n, out w q x * OMA.S_ltf_degree1_weight_bks.sign (x i)
    let K := (2 / Real.pi) * ((2 : ℝ)^n)^2
    let A := a^2 + ∑ i, (u i)^2
    let B := b^2 + ∑ i, (v i)^2
    K ≤ A → K ≤ B → a^2 + b^2 < 2*K →
    0 < ∑ i, (u i - v i)^2 →
    (∑ i, (u i - v i)^2) ≤ 2*((A-K)+(B-K))

theorem main : H1 → H2 → type_of% @OMA.S_ltf_degree1_weight_bks.main := by
  intro h1 h2 n
  induction n with
  | zero =>
    intro w b
    have hpi : (2 : ℝ) / Real.pi ≤ 1 := (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three])
    have hbase : (∑ x : Bits 0, out w b x)^2 = 1 := by
      rw [Fintype.sum_unique]
      unfold out
      split <;> norm_num
    rw [hbase]
    simpa using hpi
  | succ n ih =>
    intro w c
    let z : Fin n → ℝ := fun i => w i.succ
    let p := c + w 0 * OMA.S_ltf_degree1_weight_bks.sign true
    let q := c + w 0 * OMA.S_ltf_degree1_weight_bks.sign false
    let a := ∑ x : Bits n, out z p x
    let b := ∑ x : Bits n, out z q x
    let u := fun i => ∑ x : Bits n, out z p x * OMA.S_ltf_degree1_weight_bks.sign (x i)
    let v := fun i => ∑ x : Bits n, out z q x * OMA.S_ltf_degree1_weight_bks.sign (x i)
    let K := (2 / Real.pi) * ((2 : ℝ)^n)^2
    have ha : K ≤ a^2 + ∑ i, (u i)^2 := ih z p
    have hb : K ≤ b^2 + ∑ i, (v i)^2 := ih z q
    have hm : (∑ x : Bits (n+1), out w c x) = a + b := by
      rw [cubeSum n (out w c)]
      simp only [out_cons]
      <;> rfl
    have h0 : (∑ x : Bits (n+1), out w c x * OMA.S_ltf_degree1_weight_bks.sign (x 0)) = a - b := by
      rw [cubeSum n (fun x => out w c x * OMA.S_ltf_degree1_weight_bks.sign (x 0))]
      simp only [a, b, z, p, q, out_cons, Fin.cons_zero, show OMA.S_ltf_degree1_weight_bks.sign true = 1 by rfl,
        show OMA.S_ltf_degree1_weight_bks.sign false = -1 by rfl, mul_one, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
      <;> rfl
    have ht (i : Fin n) : (∑ x : Bits (n+1), out w c x * OMA.S_ltf_degree1_weight_bks.sign (x i.succ)) = u i + v i := by
      rw [cubeSum n (fun x => out w c x * OMA.S_ltf_degree1_weight_bks.sign (x i.succ))]
      simp only [out_cons, Fin.cons_succ]
      <;> rfl
    have scale : (2 / Real.pi) * ((2 : ℝ)^(n+1))^2 = 4*K := by
      dsimp [K]
      rw [pow_succ]
      ring
    rw [scale, hm, Fin.sum_univ_succ, h0]
    simp_rw [ht]
    by_cases he : a^2 + b^2 < 2*K
    · have hp := parallelogram_sum u v
      by_cases hd : 0 < ∑ i, (u i - v i)^2
      · have hc : (∑ i, (u i - v i)^2) ≤
            2*((a^2 + (∑ i, (u i)^2) - K) + (b^2 + (∑ i, (v i)^2) - K)) := by
          rcases le_or_gt (p*q) 0 with h | h
          · exact h1 n z p q h ha hb he hd
          · exact h2 n z p q h ha hb he hd
        linarith only [hc, hp]
      · linarith only [ha, hb, hp, not_lt.mp hd]
    · have hn : 0 ≤ ∑ i, (u i + v i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith only [not_lt.mp he, hn]

end OMA.R_ltf_degree1_weight_bks_R3
