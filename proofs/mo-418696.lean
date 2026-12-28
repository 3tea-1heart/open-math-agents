import OMAStatements.S_mo_418696
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_418696.solution_aux {R : Type*} [Ring R] [StarRing R] [Nontrivial R] (s t : R)
    (hs : star s * s = 1) (ht : star t * t = 1) (hst : star s * t = 0) :
    (∃ Q : R, star Q = Q ∧ Q * Q = 1 ∧ s*t - Q*(t*s) = 0) ∧
    ¬ ∃ q : R, (∀ x : R, q*x = x*q) ∧ s*t - q*(t*s) = 0 := by
  have hts : star t * s = 0 := by
    have := congrArg star hst
    simpa using this
  have h1 : ∀ x : R, star s * (s * x) = x := fun x => by rw [← mul_assoc, hs, one_mul]
  have h2 : ∀ x : R, star s * (t * x) = 0 := fun x => by rw [← mul_assoc, hst, zero_mul]
  have h3 : ∀ x : R, star t * (t * x) = x := fun x => by rw [← mul_assoc, ht, one_mul]
  have h4 : ∀ x : R, star t * (s * x) = 0 := fun x => by rw [← mul_assoc, hts, zero_mul]
  refine ⟨⟨s * t * (star s * star t) + t * s * (star t * star s) + 1
      - s * t * (star t * star s) - t * s * (star s * star t), ?_, ?_, ?_⟩, ?_⟩
  · simp only [star_add, star_sub, star_mul, star_star, star_one, mul_assoc]
    abel
  · simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, h1, h2, h3, h4,
      hs, ht, hst, hts, mul_zero, zero_mul]
    abel
  · simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, h1, h2, h3, h4,
      hs, ht, hst, hts, mul_zero, zero_mul]
    abel
  · rintro ⟨q, hq, h⟩
    have e : star s * (s * t - q * (t * s)) = 0 := by rw [h, mul_zero]
    rw [mul_sub, h1, ← mul_assoc, ← hq, mul_assoc, h2, mul_zero, sub_zero] at e
    rw [e, mul_zero] at ht
    exact zero_ne_one ht

theorem OMA.solution : type_of% @OMA.S_mo_418696.main :=
  fun s t hs ht hst => OMA.S_mo_418696.solution_aux s t hs ht hst
