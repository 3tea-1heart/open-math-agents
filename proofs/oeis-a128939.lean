import OMAStatements.S_oeis_a128939
import Mathlib.Algebra.Order.Ring.Nat

/-! Remove blocks of four from the remaining sum, and blocks of twelve
from a part. This preserves the residue constraint and reduces the product
bound to finitely many small cases. -/

open OMA.S_oeis_a128939

lemma prediction_in_products (n : ℕ) : prediction n ∈ products n := by
  unfold products prediction
  by_cases h4 : n < 4
  · simp only [if_pos h4]
    refine ⟨List.replicate n 1, ?_, ?_, ?_⟩
    · intro p hp
      rw [List.mem_replicate] at hp
      simp [hp.2]
    · simp
    · simp
  · by_cases hmod : n % 4 = 3
    · simp only [if_neg h4, if_pos hmod]
      refine ⟨7 :: List.replicate (n / 4 - 1) 4, ?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.mem_replicate] at hp
        rcases hp with rfl | ⟨_, rfl⟩ <;> decide
      · simp
        omega
      · simp
    · simp only [if_neg h4, if_neg hmod]
      refine ⟨List.replicate (n / 4) 4 ++ List.replicate (n % 4) 1, ?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_append, List.mem_replicate] at hp
        rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
      · simp
        omega
      · simp

lemma shift (k : ℕ) (h : 4 ≤ k) : prediction (k+4) = 4 * prediction k := by
  unfold prediction
  rw [if_neg (by omega),if_neg (by omega : ¬ k < 4),show (k+4)%4=k%4 by omega,
    show (k+4)/4=k/4+1 by omega]
  split
  · rw [show k/4+1-1=k/4-1+1 by omega,pow_succ]
    grind
  · rw [pow_succ']

lemma boost (k : ℕ) : 4 * prediction k ≤ prediction (k+4) := by
  by_cases h : 4 ≤ k
  · rw [shift k h]
  exact (show ∀ i : Fin 4, 4 * prediction i ≤ prediction (i.val+4) by decide) ⟨k,by omega⟩

lemma step (p k : ℕ) (hp : p%3=1) : p * prediction k ≤ prediction (p+k) := by
  by_cases h : 13 ≤ p
  · obtain ⟨q,rfl⟩ : ∃ q, p=q+12 := ⟨p-12,by omega⟩
    have e := step q k (by omega)
    have f := Nat.mul_le_mul_right (prediction k) (show q+12 ≤ 64*q by omega)
    rw [Nat.mul_assoc] at f
    rw [show q+12+k=q+k+4+4+4 by omega]
    have := boost (q+k)
    have := boost (q+k+4)
    have := boost (q+k+4+4)
    omega
  by_cases a : 8 ≤ k
  · obtain ⟨j,rfl⟩ : ∃ j,k=j+4 := ⟨k-4,by omega⟩
    rw [shift j (by omega),← Nat.add_assoc,shift (p+j) (by omega),mul_left_comm]
    exact Nat.mul_le_mul_left 4 (step p j hp)
  exact (show ∀ i : Fin 13, ∀ j : Fin 8, i.val%3=1 →
    i.val * prediction j ≤ prediction (i.val+j.val) by decide +kernel)
    ⟨p,by omega⟩ ⟨k,by omega⟩ hp
termination_by p+k
decreasing_by all_goals omega

theorem OMA.solution : type_of% @OMA.S_oeis_a128939.main := by
  intro n hn
  clear hn
  refine ⟨prediction_in_products n, ?_⟩
  rintro v ⟨l, h, rfl, rfl⟩
  induction l with
  | nil => simp [prediction]
  | cons p l ih =>
    simp only [List.forall_mem_cons] at h
    exact (Nat.mul_le_mul_left p (ih h.2)).trans (step _ _ h.1)
