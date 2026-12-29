import OMAReductions.R_Green14_W_3_16_R2_H3_R2

/-!
Split H3 by c 50 = true vs c 50 = false.
-/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H3_R1

def H1 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 6), c 50 = true → c (110+i.val) = true → c (127-i.val) = true →
    (∀ j < i.val, c (110+j) ≠ c (127-j)) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) →
    (∀ (b : Bool) (n o : Nat), n = 233 ∨ n = 238 → o+n ≤ 238 →
      ∃ a d : Fin 238, 0 < d.val ∧ 2*a.val+(if b then 2 else 15)*d.val < n ∧
        ∀ t ≤ (if b then 2 else 15),
          c (o+(a.val+t*d.val)) = b ∨ c (o+(n-1-(a.val+t*d.val))) = b) →
    False

def H2 : Prop :=
  ∀ (c : Nat → Bool) (i : Fin 6), c 50 = false → c (110+i.val) = true → c (127-i.val) = true →
    (∀ j < i.val, c (110+j) ≠ c (127-j)) →
    (∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val+(if b then 2 else 15)*d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val+t*d.val) = b) →
    (∀ (b : Bool) (n o : Nat), n = 233 ∨ n = 238 → o+n ≤ 238 →
      ∃ a d : Fin 238, 0 < d.val ∧ 2*a.val+(if b then 2 else 15)*d.val < n ∧
        ∀ t ≤ (if b then 2 else 15),
          c (o+(a.val+t*d.val)) = b ∨ c (o+(n-1-(a.val+t*d.val))) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R2.H3 := by
  intro h1 h2 c i
  by_cases h : c 50 = true
  · exact h1 c i h
  · exact h2 c i (Bool.eq_false_iff.mpr h)

end OMA.R_Green14_W_3_16_R2_H3_R2_H3_R1
