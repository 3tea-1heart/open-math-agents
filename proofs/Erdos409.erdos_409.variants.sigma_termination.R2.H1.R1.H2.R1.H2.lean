import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R1_H2_R1
import Mathlib

/- The reduction by @kumagi already includes H2_holds. Here we use its
   parallel lemma and strengthen the result: only the initial product
   modulo 3 is needed, and either direction of strict change is allowed. -/

open OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R1_H2_R1

private lemma sum_zero {a b : ℤ} (h : a*b % 3 = 2) : (a+b) % 3 = 0 := by
  rw [Int.mul_emod] at h
  rw [Int.add_emod]
  have ha := Int.emod_nonneg a (by decide : (3:ℤ) ≠ 0)
  have hb := Int.emod_nonneg b (by decide : (3:ℤ) ≠ 0)
  have ha' := Int.emod_lt_of_pos a (by decide : (0:ℤ) < 3)
  have hb' := Int.emod_lt_of_pos b (by decide : (0:ℤ) < 3)
  interval_cases a % 3 <;> interval_cases b % 3 <;> norm_num at *

private lemma nonparallel_mod_three {a b x y c d : ℤ}
    (changeProd : a*b ≠ x*y) (initial : a*b % 3 = 2)
    (f : x*y+1 = (a+1)*(b+1)) (g : c*d+1 = (x+1)*(y+1)) :
    (x-a-1)*(d-y-1) - (y-b-1)*(c-x-1) ≠ 0 := by
  intro det
  have e : x*y = a*b + (a+b) := by linear_combination f
  have e' : c*d = x*y + (x+y) := by linear_combination g
  have h : y*(x-a-1)+(a+1)*(y-b-1) = -1 := by linear_combination f
  have k : (y+1)*(c-x-1)+c*(d-y-1) = -1 := by linear_combination g
  rcases parallel h k det with ⟨r,s⟩ | ⟨r,s⟩
  · rw [show c = 2*x-a by omega, show d = 2*y-b by omega] at g
    have unit : (2*(x-a)-1)*(2*(y-b)-1) = 1 := by linear_combination 2*g - 2*f
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp unit with z | z
    · rw [show x-a-1 = 0 by omega, show y-b-1 = 0 by omega] at h
      norm_num at h
    · exact changeProd (by rw [show x = a by omega, show y = b by omega])
  · have ab := sum_zero initial
    have xy := sum_zero (show x*y % 3 = 2 by omega)
    rw [show c = a+2 by omega, show d = b+2 by omega] at e'
    have drift : x+y = a+b+4 := by linear_combination -e' - e
    omega

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R1_H2_R1.H2 := by
  intro a b x y c d inc hab _ _ f g
  exact nonparallel_mod_three inc.ne (by omega) f g
