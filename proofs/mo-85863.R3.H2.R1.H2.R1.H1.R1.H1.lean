import OMAReductions.R_mo_85863_R3_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_85863_R3_H2_R1_H2_R1_H1_R1_H1
open Polynomial Finset OMA.S_mo_85863 OMA.R_mo_85863_R3_H2_R1

private noncomputable def layer (d s : ℕ) : ℤ[X] :=
  ∑ m ∈ range (s/2+1), X^((s-m)^2 + m^2) *
    qbinom (2*d+s) (s-2*m) * qbinom (d+m) m *
    (qbinom (d+m) m * qPoch m)

private theorem low (d s i : ℕ) (hi : 2*i < s^2+2*(d+1)) :
    0 ≤ (layer d s).coeff i := by
  unfold layer
  rw [finsetSum_coeff]
  apply sum_nonneg
  intro m hm
  rw [signed_tail, mul_sum, finsetSum_coeff]
  apply sum_nonneg
  intro b hb
  by_cases hz : b = 0
  · subst b
    simpa [qbinom] using pos_mul
      (pos_mul (pos_x ((s-m)^2+m^2)) (pos_q (2*d+s) (s-2*m)))
      (pos_q (d+m) m) i
  · let e := (s-m)^2+m^2+(d*b+(b+1).choose 2)
    have he : i < e := by
      have hm' : s-m+m = s := by simp only [mem_range] at hm; omega
      have ha : d ≤ d*b := Nat.le_mul_of_pos_right _ (by omega)
      have hb' : 1 ≤ (b+1).choose 2 := by
        simpa using Nat.choose_le_choose 2 (show 2 ≤ b+1 by omega)
      have hs : s^2 = (s-m+m)^2 := congrArg (· ^ 2) hm'.symm
      unfold e
      nlinarith only [hi, hs, ha, hb', sq_nonneg ((s-m : ℕ) - (m : ℤ))]
    have hw : X^((s-m)^2+m^2) * qbinom (2*d+s) (s-2*m) * qbinom (d+m) m *
        ((-1 : ℤ[X])^b * X^(d*b+(b+1).choose 2) * qbinom m b) =
        X^e * (qbinom (2*d+s) (s-2*m) * qbinom (d+m) m *
          ((-1)^b * qbinom m b)) := by
      unfold e
      rw [pow_add]
      ring
    rw [hw, coeff_X_pow_mul', if_neg (by omega)]


private theorem poch_degree (m : ℕ) : (qPoch m).natDegree ≤ (m+1).choose 2 := by
  induction m with
  | zero => simp [qPoch]
  | succ m ih =>
    rw [poch_end, Nat.choose_succ_succ (m+1) 1, Nat.choose_one_right, Nat.add_comm (m+1)]
    refine natDegree_mul_le.trans (add_le_add ih ?_)
    exact (natDegree_sub_le _ _).trans (by simp)

private theorem high (d s i : ℕ) (hi : s^2+2*d*s ≤ i+2*d) :
    0 ≤ (layer d s).coeff i := by
  unfold layer
  rw [finsetSum_coeff]
  apply sum_nonneg
  intro m hm
  by_cases hz : m = 0
  · subst m
    simpa [qbinom, qPoch] using pos_mul (pos_x (s^2)) (pos_q (2*d+s) s) i
  · have hm' : 2*m ≤ s := by simp only [mem_range] at hm; omega
    have hq := (q_monic (a:=2*d+s) (b:=s-2*m) (by omega)).natDegree_eq
    have hp := (q_monic (a:=d+m) (b:=m) (by omega)).natDegree_eq
    rw [show 2*d+s-(s-2*m)=2*d+2*m by omega] at hq
    rw [show d+m-m=d by omega] at hp
    apply le_of_eq
    symm
    apply coeff_eq_zero_of_natDegree_lt
    let D := ((s-m)^2+m^2+(s-2*m)*(2*d+2*m)+m*d)+(m*d+(m+1).choose 2)
    refine lt_of_le_of_lt (b := D) (natDegree_mul_le.trans (add_le_add ?_ ?_)) ?_
    · exact natDegree_mul_le.trans (add_le_add
        (natDegree_mul_le.trans (by rw [natDegree_X_pow, hq])) (le_of_eq hp))
    · exact natDegree_mul_le.trans (add_le_add (le_of_eq hp) (poch_degree m))
    · have hs : s = (s-2*m)+2*m := by omega
      unfold D
      have hsm : s-m = (s-2*m)+m := by omega
      have hd : d ≤ m*d := by simpa [Nat.mul_comm] using
        Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hz)
      have hm2 : m ≤ m*m := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)
      have hc := choose_twice (m+1)
      generalize s-2*m = t at *
      rw [hs] at hi
      rw [hsm]
      nlinarith only [hi, hd, hm2, hc, Nat.pos_of_ne_zero hz]

end OMA.P_mo_85863_R3_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_85863_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro d s i hi
  rcases hi with lo | hi
  · exact OMA.P_mo_85863_R3_H2_R1_H2_R1_H1_R1_H1.low d s i lo
  · exact OMA.P_mo_85863_R3_H2_R1_H2_R1_H1_R1_H1.high d s i hi
