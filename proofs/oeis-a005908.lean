import OMAStatements.S_oeis_a005908
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_oeis_a005908 PowerSeries Real
noncomputable section

def b (n) := ⌊goldenRatio * (a n : ℝ)⌋
def e (n : ℕ) : ℝ := goldenRatio * a n - b n
lemma gen (n) : a (n+2) = b (n+1)+b n := by rw [a] <;> rfl

lemma start : b 1 = 1 := by
  simp only [b,a,Int.cast_one,mul_one,Int.floor_eq_iff]
  constructor <;> linarith [one_lt_goldenRatio,goldenRatio_lt_two]

-- A pair of adjacent fractional parts has sum in (0,3/2). This
-- determines the carry in the next floor without a closed form.
lemma carry (n : ℕ) : b (n+2) = a (n+2)+a (n+1)+a n-1 := by
  have step (j : ℕ) (l : 0 < e j+e (j+1)) (h : e j+e (j+1) < 3/2) :
      b (j+2) = a (j+2)+a (j+1)+a j-1 ∧
      0 < e (j+1)+e (j+2) ∧ e (j+1)+e (j+2) < 3/2 := by
    let m := a (j+2)+a (j+1)+a j-1
    have eq : goldenRatio * a (j+2) - (m:ℝ) = 1-(goldenRatio-1)*(e j+e (j+1)) := by
      unfold e m
      rw [gen j]
      push_cast
      linear_combination ((a j : ℝ)+a (j+1))*goldenRatio_sq
    have lo : 3/2 < goldenRatio := by nlinarith [goldenRatio_sq,one_lt_goldenRatio]
    have hi : goldenRatio < 5/3 := by nlinarith [goldenRatio_sq,one_lt_goldenRatio]
    have u : 0 < (goldenRatio-1)*(e j+e (j+1)) := mul_pos (by linarith) l
    have v : (goldenRatio-1)*(e j+e (j+1)) < 1 := by nlinarith
    have t : b (j+2) = m := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
    have w (i) : 0 ≤ e i ∧ e i < 1 := by
      unfold e b
      constructor <;> linarith [Int.floor_le (goldenRatio*(a i:ℝ)),Int.lt_floor_add_one (goldenRatio*(a i:ℝ))]
    refine ⟨t,?_⟩
    rw [show e (j+2) = 1-(goldenRatio-1)*(e j+e (j+1)) by unfold e; rw [t];exact eq]
    have r := mul_lt_mul_of_pos_right (show 1/2 < goldenRatio-1 by linarith) l
    constructor <;> linarith [w j,w (j+1)]
  suffices 0 < e n+e (n+1) ∧ e n+e (n+1) < 3/2 from (step n this.1 this.2).1
  induction n with
  | zero =>
    simp only [zero_add,e,start,show b 0 = 0 by simp [b,a],a,Int.cast_zero,Int.cast_one]
    constructor <;> linarith [one_lt_goldenRatio,goldenRatio_lt_two]
  | succ n ih => exact (step n ih.1 ih.2).2

lemma rec5 (n) : a (n+5) = 2*a (n+4)+a (n+3)-a (n+1)-a n := by
  have h (j) : a (j+4) = a (j+3)+2*a (j+2)+2*a (j+1)+a j-2 := by
    rw [gen (j+2),carry (j+1),carry j]
    simp only [Nat.add_assoc,Nat.reduceAdd]; omega
  have u := h n
  have v := h (n+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at v
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a005908.main := by
  refine ⟨fun n hn => ?_,?_⟩
  · obtain ⟨j,rfl⟩ : ∃ j, n = j+5 := ⟨n-5,by omega⟩
    simpa using rec5 j
  have z : a 0 = 0 := by rw [a]
  have o : a 1 = 1 := by rw [a]
  have t : a 2 = 1 := by rw [gen 0];simp [start,show b 0 = 0 by simp [b,z]]
  have u : a 3 = 2 := by rw [gen 1,carry 0];simp [start,t,o,z]
  have v : a 4 = 4 := by rw [gen 2,carry 1,carry 0];simp [u,t,o,z]
  rw [show (X^5+X^4-X^2-2*X+1)*mk a =
        X^5*mk a+X^4*mk a-X^2*mk a-X^1*mk a-X^1*mk a+mk a by ring,
    show (X*(-X^3-X^2-X+1) : PowerSeries ℤ) = -X^4-X^3-X^2+X by ring]
  ext n
  simp only [map_add,map_sub,map_neg,coeff_X_pow_mul',coeff_X_pow,coeff_X,coeff_mk]
  obtain _|_|_|_|_|j := n
  all_goals first | norm_num [z,o,t,u,v]; done | have := rec5 j; simp [Nat.add_assoc] <;> omega
