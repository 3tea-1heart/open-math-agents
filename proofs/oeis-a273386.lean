import OMAStatements.S_oeis_a273386
-- oeis-a273386: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

namespace OMA.S_oeis_a273386

lemma far (n : ℕ) (x y : ℤ) (h : x < -n ∨ n < x ∨ y < -n ∨ n < y) :
    state n (x,y) = decide (0 < n) := by
  induction n generalizing x y with
  | zero =>
    simp only [state,decide_eq_decide,Prod.mk.injEq]
    omega
  | succ n ih =>
    simp only [state,nbrs,ih x y (by omega),ih (x+1) y (by omega),ih (x-1) y (by omega),
      ih x (y+1) (by omega),ih x (y-1) (by omega),List.countP_cons,List.countP_nil]
    cases n <;> simp only [Nat.zero_lt_succ,decide_true] <;> rfl

lemma full (n : ℕ) (h : 3 ≤ n) : ∀ p, state n p = true := by
  induction n,h using Nat.le_induction with
  | base =>
    rintro ⟨x,y⟩
    by_cases b : x < -3 ∨ 3 < x ∨ y < -3 ∨ 3 < y
    · exact far 3 x y (by omega)
    push Not at b
    obtain ⟨l,u,m,v⟩ := b
    interval_cases x <;> interval_cases y <;> decide +kernel
  | succ n h ih =>
    intro p
    simp only [state,nbrs,List.countP_cons,List.countP_nil,ih]
    rfl

lemma v0 : a 0 = 1 := by decide +kernel
lemma v1 : a 1 = 6 := by decide +kernel
lemma v2 : a 2 = 23 := by decide +kernel

lemma closed0 (n : ℕ) (h : 2 ≤ n) :
    (a n : ℚ) = 11 * n / 3 + 4 * n ^ 2 + 4 * n ^ 3 / 3 - 11 := by
  induction n,h using Nat.le_induction with
  | base => norm_num [v2]
  | succ n h ih =>
    rw [a,Finset.sum_range_succ,← a]
    simp [full _ (show 3 ≤ n+1 by omega),ih]
    ring

lemma v3 : a 3 = 72 := by
  apply Nat.cast_injective (R := ℚ)
  rw [closed0 _ (by decide)]
  norm_num

lemma v4 : a 4 = 153 := by
  apply Nat.cast_injective (R := ℚ)
  rw [closed0 _ (by decide)]
  norm_num

lemma v5 : a 5 = 274 := by
  apply Nat.cast_injective (R := ℚ)
  rw [closed0 _ (by decide)]
  norm_num

end OMA.S_oeis_a273386

set_option maxHeartbeats 1000000 in
open PowerSeries OMA.S_oeis_a273386 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273386.main := by
  have recn (n : ℕ) (h : 6 ≤ n) : (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
    qify
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
    simp (disch := decide) only [Nat.add_sub_assoc,Nat.reduceSub]
    simp (disch := omega) only [closed0,Nat.cast_add,Nat.cast_ofNat]
    ring
  refine ⟨closed0, recn, ?_⟩
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).2
  ring_nf
  ext (_|_|_|_|_|_|m) <;>
    simp [A,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v0,v1,v2,v3,v4,v5] <;> try norm_num
  have h := recn (m+6) (by omega)
  qify at h
  simp at h
  linear_combination h
