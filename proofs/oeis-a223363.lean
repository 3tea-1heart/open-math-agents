import OMAStatements.S_oeis_a223363

namespace OMA.S_oeis_a223363

open PowerSeries Finset

abbrev R := Fin 21
abbrev Edge := adj
abbrev Walk {n : ℕ} (x : Fin (n+1) → R) : Prop := ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

-- Count walks with a weight at the first column.
def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x 0) else 0

def push (f : R → ℕ) (v : R) := ∑ u, if Edge u v then f u else 0

lemma count_succ (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (n+2) => R)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  unfold push
  change (∑ r : R, if Walk (Fin.cons r x : Fin (n+2) → R) then f r else 0) = _
  have e (r : R) : Walk (Fin.cons r x : Fin (n+2) → R) ↔ Edge r (x 0) ∧ Walk x := by
    simp only [Walk, Fin.forall_fin_succ (n := n), Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_succ]
  by_cases h : Walk x
  · simp only [e, iff_true_intro h, and_true, if_true]
  · simp only [e, h, and_false, if_false, sum_const_zero]

lemma start (n : ℕ) : a (n+1) = count n (fun _ => 1) := by
  rw [a,card_filter]
  refine sum_congr rfl (fun x _ => ?_)
  have eq : (∀ i j : Fin (n+1), j.val = i.val+1 → adj (x i) (x j)) ↔ Walk x := by
    constructor
    · exact fun h i => h i.castSucc i.succ rfl
    · intro h i j hj
      let u : Fin n := ⟨i.val,by omega⟩
      rw [show i = u.castSucc from rfl,show j = u.succ from Fin.ext hj]
      exact h u
  simp only [eq]

-- Weights after successively prepending columns.
def tab : ℕ → R → ℕ
  | 0 => fun _ => 1
  | i+1 => push (tab i)

lemma tally (i n : ℕ) : a (n+i+1) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih, count_succ, tab]

lemma small (i : ℕ) : a (i+1) = ∑ r, tab i r := by
  have h := tally i 0
  rw [Nat.zero_add] at h
  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply]
  rfl

lemma rel : ∀ r, tab 3 r + 4*tab 1 r + 8*tab 0 r = 6*tab 2 r := by decide +kernel

lemma a_rec (n : ℕ) : a (n+4) + 4*a (n+2) + 8*a (n+1) = 6*a (n+3) := by
  rw [tally 3, tally 1, start, tally 2]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma a_one : a 1 = 21 := (small 0).trans (by decide +kernel)
lemma a_two : a 2 = 90 := (small 1).trans (by decide +kernel)
lemma a_three : a 3 = 420 := (small 2).trans (by decide +kernel)

theorem closed_form : ∀ n : ℕ, 1 ≤ n → (a n : ℝ) =
    (3 / 2) * (2 ^ n - (2 - 2 * Real.sqrt 2) ^ n * (-1 + Real.sqrt 2) +
      (2 : ℝ) ^ ((1 : ℝ) / 2 + n) * (1 + Real.sqrt 2) ^ n + (2 * (1 + Real.sqrt 2)) ^ n) := by
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrp : ∀ n : ℕ, (2 : ℝ) ^ ((1 : ℝ) / 2 + n) * (1 + Real.sqrt 2) ^ n =
      Real.sqrt 2 * (2 * (1 + Real.sqrt 2)) ^ n := by
    intro n
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow, mul_pow]
    ring
  set s := Real.sqrt 2 with hs
  set F : ℕ → ℝ := fun n =>
    (3 / 2) * (2 ^ n - (2 - 2 * s) ^ n * (-1 + s) + s * (2 * (1 + s)) ^ n + (2 * (1 + s)) ^ n)
    with hF
  have F1 : F 1 = 21 := by
    simp only [hF]
    linear_combination 6 * s2
  have F2 : F 2 = 90 := by
    simp only [hF]
    linear_combination 36 * s2
  have F3 : F 3 = 420 := by
    simp only [hF]
    linear_combination (192 + 24 * s ^ 2) * s2
  have key (m : ℕ) : (a (m+1) : ℝ) = F (m+1) := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases m with _ | _ | _ | m
      · rw [a_one,F1]; norm_num
      · rw [a_two,F2]; norm_num
      · rw [a_three,F3]; norm_num
      have h := a_rec m
      rify at h
      rw [ih m (by omega), ih (m+1) (by omega), ih (m+2) (by omega)] at h
      simp only [hF,pow_succ] at h ⊢
      grind
  rintro (_|k) hn
  · omega
  rw [key, hrp]

end OMA.S_oeis_a223363

open PowerSeries OMA.S_oeis_a223363 in
theorem OMA.solution : type_of% @OMA.S_oeis_a223363.main := by
  refine ⟨?_, closed_form⟩
  ring_nf
  ext (_|_|_|_|m) <;>
    simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,a_one,a_two,a_three] <;> try norm_num
  have h := a_rec m
  qify at h
  linear_combination h
