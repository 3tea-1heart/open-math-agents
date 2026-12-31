import OMAStatements.S_shear_relation_all_rationals
import Mathlib

/-
Doubling letters realizes parameter doubling without inserting inverses.
The explicit boundary pair evaluates to the symmetric matrix with
rows (4,3) and (3,5/2), so repeated lifting also covers inverse powers of two.
-/

namespace OMA.R_shear_relation_all_rationals_R1
open OMA.S_shear_relation_all_rationals

private theorem two (a b c d e f g h : ℚ) :
    !![a,b;c,d] * !![e,f;g,h] = !![a*e+b*g,a*f+b*h;c*e+d*g,c*f+d*h] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

private theorem half :
    ∃ u v : List Bool, u ≠ v ∧ word (1/2) u = word (1/2) v := by
  refine ⟨[true,true,false,false,false,false,false,false,true],
    [false,true,true,true,true,true,true,false,false], by decide, ?_⟩
  norm_num [word,A,B,two]

private theorem headWord (l : ℚ) (x : Bool) (w : List Bool) :
    word l (x :: w) = (if x then A l else B l) * word l w := by
  simp [word]

private theorem doubled (l : ℚ) (w : List Bool) :
    word l (w.flatMap fun b => [b,b]) = word (2*l) w := by
  have a : A l * A l = A (2*l) := by
    unfold A
    rw [two]
    simp [two_mul]
  have b : B l * B l = B (2*l) := by
    unfold B
    rw [two]
    simp [two_mul]
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x
    · simp [headWord, ← mul_assoc,b,ih]
    · simp [headWord, ← mul_assoc,a,ih]

private theorem double_inj : Function.Injective
    (fun w : List Bool => w.flatMap fun b => [b,b]) := by
  intro u
  induction u with
  | nil =>
    intro v e
    cases v <;> simp_all
  | cons x xs ih =>
    intro v e
    cases v with
    | nil => simp at e
    | cons y ys =>
      change x :: x :: (xs.flatMap fun b => [b,b]) =
        y :: y :: (ys.flatMap fun b => [b,b]) at e
      obtain ⟨h,e'⟩ := List.cons.inj e
      subst y
      exact congrArg (List.cons x) (ih (List.cons.inj e').2)

def H1 : Prop := ∀ l : ℚ, 1/2 < l → l ≤ 2/3 →
  ∃ u v : List Bool, u ≠ v ∧ word l u = word l v

def H2 : Prop := ∀ l : ℚ, 2/3 < l → l < 1 →
  ∃ u v : List Bool, u ≠ v ∧ word l u = word l v

theorem main : H1 → H2 → type_of% @OMA.S_shear_relation_all_rationals.main := by
  intro mid high l pos small
  obtain ⟨k,hk⟩ := exists_nat_gt (1/l)
  have enough := (div_lt_iff₀ pos).mp hk
  suffices aux : ∀ n : ℕ, ∀ t : ℚ, 0 < t → t < 1 → 1 ≤ ((n:ℚ)+1)*t →
      ∃ u v : List Bool, u ≠ v ∧ word t u = word t v from
    aux k l pos small (by linarith)
  intro n
  induction n with
  | zero =>
    intro t ht lt h
    norm_num at h
    linarith
  | succ n ih =>
    intro t ht lt h
    rcases lt_trichotomy t (1/2) with low | e | big
    · push_cast at h
      have next : 1 ≤ ((n:ℚ)+1)*(2*t) := by
        nlinarith [show 0 ≤ (n:ℚ)*t by positivity]
      obtain ⟨u,v,ne,eq⟩ := ih (2*t) (by positivity) (by linarith) next
      refine ⟨u.flatMap (fun b => [b,b]),v.flatMap (fun b => [b,b]),
        fun he => ne (double_inj he),?_⟩
      rw [doubled,doubled,eq]
    · subst t
      exact half
    · rcases le_or_gt t (2/3) with a | a
      · exact mid t big a
      · exact high t a lt

end OMA.R_shear_relation_all_rationals_R1
